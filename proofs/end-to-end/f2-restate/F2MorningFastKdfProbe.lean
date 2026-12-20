import F2MorningDecodedKdfProbe
import F2CountExtScan

/-! The raw extractor and the KDF-only probe consume the same decoded
traces. A returned witness forces the probe's key selection or a
collision computed on two of the queried candidate inputs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open R0P AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisWide.GSConcreteInitialRuntimeJointCandidates (jointCandidates jointCandidates_length_le_100)
open AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key HasNullifierCollision)
open AspisRRFastDec

attribute [local irreducible] jointCandidates Bank.run R0P.poseidonPermutation

def traceInput (A : Trace WideExact) : Option NoteInput :=
  (TraceValueDecode.decode A).map fun v =>
    let w := ComputableTraceWitness.fromTrace A v.1 v.2.1 v.2.2
    (w.sk, w.salt)

private theorem traceInput_of_return (pub : Public M31Exact) (A : Trace WideExact) (w : Wspend)
    (h : TraceWitnessExtract.extract pub A = some w) : traceInput A = some (w.sk,w.salt) := by
  unfold TraceWitnessExtract.extract at h
  unfold traceInput
  cases he : TraceValueDecode.decode A with
  | none => simp [he] at h
  | some v =>
    simp only [he, Option.map_some] at h ⊢
    split at h
    · cases h
      rfl
    · cases h

private theorem inputs_of_return (pub : Public M31Exact) (traces : List (Trace WideExact)) (w : Wspend)
    (h : ListWitnessExtract.extractList pub traces = some w) :
    (w.sk,w.salt) ∈ traces.filterMap traceInput := by
  induction traces with
  | nil => cases h
  | cons A rest ih =>
    unfold ListWitnessExtract.extractList at h
    cases he : TraceWitnessExtract.extract pub A with
    | none =>
      simp only [he] at h
      exact List.mem_filterMap.mpr (by
        obtain ⟨tr, ht, hf⟩ := List.mem_filterMap.mp (ih h)
        exact ⟨tr, List.mem_cons_of_mem A ht, hf⟩)
    | some w₀ =>
      simp only [he] at h
      cases h
      exact List.mem_filterMap.mpr ⟨A, List.mem_cons_self, traceInput_of_return pub A _ he⟩

variable {Publication : Type}
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

private def inputsFrom (parsed : Option (Public M31Exact)) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact)
    (bank : Option Bank.BankResults) : Option (Key × List NoteInput) :=
  parsed.bind fun decoded => bank.map fun out =>
    (decoded.nullifier, ((jointCandidates W (Bank.decodedLists W out)).map
      CandidateListWitnessExtract.rows).filterMap traceInput)

/-- Same public parse, word recovery, decoder bank and row permutation
as `extFast`, ending before the raw semantic check. -/
def inputs (t : List (Bytes × State)) (pub : Publication) : Option (Key × List NoteInput) :=
  let W := recoveredWords toIn D t pub
  inputsFrom (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (Bank.run interp hok W coins)

private def scanInputs : Option (Key × List NoteInput) → KQ (Option (Key × List Answer))
  | none => .ret none
  | some (target, xs) => (scan xs).map fun replies => some (target, replies)

def fastScan (t : List (Bytes × State)) (pub : Publication) : KQ (Option (Key × List Answer)) :=
  scanInputs (inputs toIn D interp hok coins t pub)

def resultKey (result : Option (Key × List Answer)) : Key :=
  result.elim 0 (fun r => select r.1 r.2)

def resultLearned (result : Option (Key × List Answer)) : Prop :=
  ∃ r, result = some r ∧ learned r.1 r.2

private theorem count_scanInputs (F : Key × Option Key → Key) (result : Option (Key × List NoteInput)) :
    (qs F (scanInputs result)).length = (result.map (fun r => r.2.length)).getD 0 := by
  cases result with
  | none => rfl
  | some r =>
    rcases r with ⟨target, xs⟩
    simp only [scanInputs, qs_map, qs_scan, List.length_map, Option.map_some, Option.getD_some]

private theorem count_inputsFrom (parsed : Option (Public M31Exact)) (W) (bank : Option Bank.BankResults) :
    ((inputsFrom parsed W bank).map (fun r => r.2.length)).getD 0 ≤ 100 := by
  cases parsed with
  | none => exact Nat.zero_le _
  | some parsed =>
    cases bank with
    | none => exact Nat.zero_le _
    | some out =>
      simp only [inputsFrom, Option.bind_some, Option.map_some, Option.getD_some]
      exact (List.length_filterMap_le _ _).trans (by
        rw [List.length_map]
        exact jointCandidates_length_le_100 _ _)

theorem fastScan_count (F : Key × Option Key → Key) (t : List (Bytes × State)) (pub : Publication) :
    (qs F (fastScan toIn D interp hok coins t pub)).length ≤ 100 := by
  rw [fastScan, count_scanInputs]
  exact count_inputsFrom _ _ _

theorem fastScan_hasCollision (t : List (Bytes × State)) (pub : Publication)
    (h : resultLearned (run realKDF (fastScan toIn D interp hok coins t pub))) : HasNullifierCollision := by
  unfold fastScan scanInputs at h
  split at h
  · obtain ⟨r, hr, _⟩ := h
    cases hr
  · rename_i target xs hin
    obtain ⟨r, hr, hl⟩ := h
    rw [run_map] at hr
    cases hr
    exact learned_hasCollision _ _ hl

theorem fastScan_covers_return (t : List (Bytes × State)) (pub : Publication) (w : Wspend)
    (h : extFast toIn D interp hok coins t pub = some w) :
    let answer := run realKDF (fastScan toIn D interp hok coins t pub)
    resultKey answer = w.sk ∨ resultLearned answer := by
  have hv := extFast_returned_valid toIn D interp hok coins t pub w h
  obtain ⟨d, hd, hv⟩ := hv
  let W := recoveredWords toIn D t pub
  unfold extFast at h
  dsimp only at h
  rw [hd, Option.bind_some] at h
  change (Bank.run interp hok W coins).bind _ = _ at h
  cases hb : Bank.run interp hok W coins with
  | none => simp [hb] at h
  | some bank =>
    rw [hb, Option.bind_some] at h
    let tr := (jointCandidates W (Bank.decodedLists W bank)).map CandidateListWitnessExtract.rows
    have hm := inputs_of_return d tr w h
    have hn : realKDF (point (w.sk,w.salt)) = d.nullifier := hv.2.1.nullifier.symm
    have hi : inputs toIn D interp hok coins t pub = some (d.nullifier, tr.filterMap traceInput) := by
      change inputsFrom (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
        (Bank.run interp hok W coins) = _
      rw [hd, hb]
      rfl
    dsimp only
    rw [fastScan, hi, scanInputs, run_map]
    rcases select_or_learned realKDF d.nullifier _ _ hm hn with hs | hl
    · exact Or.inl hs
    · exact Or.inr ⟨_, rfl, hl⟩

#print axioms fastScan_count
#print axioms fastScan_hasCollision
#print axioms fastScan_covers_return
end AspisE2E.F2Morning.Probe
