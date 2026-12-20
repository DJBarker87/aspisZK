import F2MorningFastKdfProbe
import E2EBoundedCollision
import F2CountWitness

/-!
# E2ETheoremB5Scan — Public `fastScan5`, Explicit Query Collector, and Bounded Collision Reduction

Isolated first layer of the Theorem B5 collision-reduction repair (no `ProverAspis` imports):
1. `nullifierPair`, `candidatesNoOwn5Step`, `HonestNoteWitnessWin5Step`.
2. Public `fastScan5` and `fastScan5Inputs` matching `extFast` (`≤ 100` nullifier inputs per
   accepted submission), proving `fastScan5_learned_in_inputs` directly from the KDF query log.
3. Explicit deterministic collector `theftCollisionQueries` with proved search charge
   `≤ theftCollisionAllowance NU nNotes kSub = NU + 2 * nNotes + 204 * kSub`.
4. `allAcceptedScan5` (`≤ 101 * kSub` KDF queries) and the explicit reduction theorem
   `theftPacketWin5_imp_keyRec_or_boundedWins`: every simulated theft win either recovers an
   honest key via `allAcceptedScan5` or produces an explicit `Bounded.wins` collision found by
   `Bounded.search` within budget.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open scoped BigOperators
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealAssemble
open AspisRREnv AspisRRFastDec
open AspisWide.GSConcreteInitialRuntimeJointCandidates (jointCandidates jointCandidates_length_le_100)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.F2Count
open AspisE2E.F2Morning.Probe
open AspisE2E.Bounded

attribute [local irreducible] R0P.poseidonPermutation R0P.ownerKey R0P.nullifierHash
  jointCandidates Bank.run extFast resultKey resultLearned

abbrev DepPacket5 (Req PubT Store SimStore : Type) :=
  (Journal AspisRR.Public Req PubT Bytes State Unit Store SimStore × List AspisRR.Public) ×
    List (Key × Option Key)

/-- Nullifier map on `(spendingKey, salt)` pairs (cost 2 permutations per call). -/
def nullifierPair (p : Key × Key) : Key := R0P.nullifierHash p.1 p.2

/-- All accepted-submission extracted candidates in a simulated journal `J`
(definitionally equal to `E2ETheoremB5TheftModel.candidatesNoOwn4`). -/
def candidatesNoOwn5Step {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample W' : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (J : List (HonestCall.Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    List (Public × W') :=
  (List.range (entries J).length).filterMap fun pos =>
    match (entries J)[pos]? with
    | some (HonestCall.Entry.event (HonestCall.Event.submitted _ pub true)) =>
      (extract (cTbl J (pos + 1)) pub).map fun w => (RP.base.publicationStatement pub, w)
    | _ => none

/-- Protected-note witness win (definitionally equal to `E2ETheoremB5TheftModel.HonestNoteWitnessWin4`). -/
def HonestNoteWitnessWin5Step (keys : List Key × List (Key × Key))
    (cands : List (AspisRR.Public × SpendRelation.Wspend)) : Prop :=
  ∃ (x : AspisRR.Public) (w : SpendRelation.Wspend) (s : AspisRREnv.RealStatementTy),
    (x, w) ∈ cands ∧
    AspisRREnv.realSourceParser.parse x = some s ∧
    AspisRR.RealKSBridge.RelS x w ∧
    (∃ k ∈ keys.1,
      (∃ salt : Key, (k, salt) ∈ keys.2 ∧ s.nullifier = R0P.nullifierHash k salt) ∨
      R0P.ownerKey w.sk = R0P.ownerKey k)

private theorem traceInput_of_return5 (pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (A : R0P.Trace WideExact) (w : Wspend)
    (h : TraceWitnessExtract.extract pub A = some w) : traceInput A = some (w.sk, w.salt) := by
  unfold TraceWitnessExtract.extract at h
  unfold traceInput
  cases he : TraceValueDecode.decode A with
  | none => simp [he] at h
  | some v =>
    simp only [he, Option.map_some] at h ⊢
    split at h
    · cases h; rfl
    · cases h

private theorem inputs_of_return5 (pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (traces : List (R0P.Trace WideExact)) (w : Wspend)
    (h : ListWitnessExtract.extractList pub traces = some w) :
    (w.sk, w.salt) ∈ traces.filterMap traceInput := by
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
      exact List.mem_filterMap.mpr ⟨A, List.mem_cons_self, traceInput_of_return5 pub A _ he⟩

def fastScan5InputsFrom (parsed : Option (R0P.Public AspisV8R15.ExactTowerBase.M31Exact))
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact)
    (bank : Option Bank.BankResults) : Option (Key × List NoteInput) :=
  parsed.bind fun decoded =>
    bank.map fun out =>
      (decoded.nullifier, ((jointCandidates W (Bank.decodedLists W out)).map
        CandidateListWitnessExtract.rows).filterMap traceInput)

def fastScan5InputsPair {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : Option (Key × List NoteInput) :=
  let W := recoveredWords toIn D t pub
  fastScan5InputsFrom (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (Bank.run interp hok W coins)

def fastScan5Inputs {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : List NoteInput :=
  ((fastScan5InputsPair toIn D interp hok coins t pub).map Prod.snd).getD []

def fastScan5 {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : KQ (Option (Key × List Answer)) :=
  match fastScan5InputsPair toIn D interp hok coins t pub with
  | none => .ret none
  | some (target, xs) => (AspisE2E.F2Morning.Probe.scan xs).map fun replies => some (target, replies)

private theorem count_fastScan5InputsFrom
    (parsed : Option (R0P.Public AspisV8R15.ExactTowerBase.M31Exact))
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact)
    (bank : Option Bank.BankResults) :
    (((fastScan5InputsFrom parsed W bank).map Prod.snd).getD []).length ≤ 100 := by
  cases parsed with
  | none => exact Nat.zero_le _
  | some decoded =>
    cases bank with
    | none => exact Nat.zero_le _
    | some out =>
      simp only [fastScan5InputsFrom, Option.bind_some, Option.map_some, Option.getD_some]
      exact (List.length_filterMap_le _ _).trans (by
        rw [List.length_map]
        exact jointCandidates_length_le_100 _ _)

theorem fastScan5Inputs_length_le {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    (fastScan5Inputs toIn D interp hok coins t pub).length ≤ 100 :=
  count_fastScan5InputsFrom _ _ _

theorem fastScan5_count {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (F : Key × Option Key → Key) (t : List (Bytes × State)) (pub : Publication) :
    (qs F (fastScan5 toIn D interp hok coins t pub)).length ≤ 100 := by
  unfold fastScan5
  have hLen := fastScan5Inputs_length_le toIn D interp hok coins t pub
  unfold fastScan5Inputs at hLen
  cases h : fastScan5InputsPair toIn D interp hok coins t pub with
  | none => exact Nat.zero_le _
  | some r =>
    rcases r with ⟨target, xs⟩
    rw [h] at hLen
    simp only [Option.map_some, Option.getD_some] at hLen
    simp only [qs_map, AspisE2E.F2Morning.Probe.qs_scan, List.length_map]
    exact hLen

theorem fastScan5_learned_in_inputs {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication)
    (h : resultLearned (run realKDF (fastScan5 toIn D interp hok coins t pub))) :
    ∃ a ∈ fastScan5Inputs toIn D interp hok coins t pub,
      ∃ b ∈ fastScan5Inputs toIn D interp hok coins t pub,
        a ≠ b ∧ nullifierPair a = nullifierPair b := by
  unfold resultLearned at h
  unfold fastScan5 at h
  unfold fastScan5Inputs
  cases hp : fastScan5InputsPair toIn D interp hok coins t pub with
  | none =>
    rw [hp] at h
    obtain ⟨r, hr, _⟩ := h
    cases hr
  | some pair =>
    rcases pair with ⟨target, xs⟩
    rw [hp] at h
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨r, hr, hl⟩ := h
    rw [run_map] at hr
    cases hr
    obtain ⟨a, ha, b, hb, hne⟩ := hl
    unfold matching at ha hb
    rw [List.mem_filter, F2Morning.Probe.run_scan] at ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha.1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb.1
    refine ⟨x, hx, y, hy, fun he => hne (congrArg Prod.fst he), ?_⟩
    have hxEq : realKDF (point x) = target := of_decide_eq_true ha.2
    have hyEq : realKDF (point y) = target := of_decide_eq_true hb.2
    exact hxEq.trans hyEq.symm

theorem fastScan5_covers_return {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) (w : Wspend)
    (h : extFast toIn D interp hok coins t pub = some w) :
    let answer := run realKDF (fastScan5 toIn D interp hok coins t pub)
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
    have hm := inputs_of_return5 d tr w h
    have hn : realKDF (point (w.sk, w.salt)) = d.nullifier := hv.2.1.nullifier.symm
    have hi : fastScan5InputsPair toIn D interp hok coins t pub =
        some (d.nullifier, tr.filterMap traceInput) := by
      change fastScan5InputsFrom (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
        (Bank.run interp hok W coins) = _
      rw [hd, hb]
      rfl
    dsimp only
    rw [fastScan5, hi, run_map]
    rcases select_or_learned realKDF d.nullifier _ _ hm hn with hs | hl
    · left
      unfold resultKey
      exact hs
    · right
      unfold resultLearned
      exact ⟨_, rfl, hl⟩

def theftCollisionAllowance (NU nNotes kSub : Nat) : Nat :=
  NU + 2 * nNotes + 204 * kSub

def poseidonBudgetTheft5 (Q_P_adv Q_P_hon NU nNotes kSub : Nat) : Nat :=
  (Q_P_adv + Q_P_hon + 8000 * kSub) + theftCollisionAllowance NU nNotes kSub

def acceptedPubOf5 {Public Request Publication Q A Ctx : Type} :
    Option (HonestCall.Entry Public Request Publication Q A Ctx) → Option Publication
  | some (.event (.submitted _ pub true)) => some pub
  | _ => none

theorem acceptedPubOf5_eq_some_iff {Public Request Publication Q A Ctx : Type}
    (o : Option (HonestCall.Entry Public Request Publication Q A Ctx)) (pub : Publication) :
    acceptedPubOf5 o = some pub ↔ ∃ j, o = some (.event (.submitted j pub true)) := by
  cases o with
  | none => simp [acceptedPubOf5]
  | some e =>
    cases e with
    | read _ _ _ => simp [acceptedPubOf5]
    | event ev =>
      cases ev with
      | submitted j p ok => cases ok <;> simp [acceptedPubOf5]
      | _ => simp [acceptedPubOf5]

def isAcceptedEntry5 {Public Request Publication Q A Ctx : Type} :
    HonestCall.Entry Public Request Publication Q A Ctx → Bool
  | .event (.submitted _ _ true) => true
  | _ => false

def countAcceptedPositions5 {Public Request Publication Q A Ctx : Type}
    (L : List (HonestCall.Entry Public Request Publication Q A Ctx)) : List Nat → Nat
  | [] => 0
  | pos :: rest =>
    (match acceptedPubOf5 L[pos]? with
     | some _ => 1
     | none => 0) + countAcceptedPositions5 L rest

def countAcceptedList5 {Public Request Publication Q A Ctx : Type}
    (L : List (HonestCall.Entry Public Request Publication Q A Ctx)) : Nat :=
  (L.filter isAcceptedEntry5).length

private theorem countAcceptedPositions5_range_aux {Public Request Publication Q A Ctx : Type}
    (L : List (HonestCall.Entry Public Request Publication Q A Ctx)) :
    ∀ (k : Nat), k ≤ L.length →
      countAcceptedPositions5 L (List.range k) = ((L.take k).filter isAcceptedEntry5).length := by
  intro k
  induction k with
  | zero => intro _; simp [countAcceptedPositions5]
  | succ k ih =>
    intro hk
    have hk' : k < L.length := Nat.lt_of_succ_le hk
    rw [List.range_succ, List.take_succ_eq_append_getElem hk']
    have hApp : ∀ (xs ys : List Nat),
        countAcceptedPositions5 L (xs ++ ys) = countAcceptedPositions5 L xs + countAcceptedPositions5 L ys := by
      intro xs ys
      induction xs with
      | nil => simp [countAcceptedPositions5]
      | cons x xs' ihx => simp [countAcceptedPositions5, ihx, Nat.add_assoc]
    rw [hApp, ih (Nat.le_of_lt hk'), List.filter_append, List.length_append]
    congr 1
    simp only [countAcceptedPositions5, List.getElem?_eq_getElem hk', List.filter_cons, List.filter_nil,
      Nat.add_zero]
    cases L[k] with
    | read _ _ _ => rfl
    | event ev =>
      cases ev with
      | submitted j pub ok => cases ok <;> rfl
      | _ => rfl

theorem countAcceptedPositions5_range {Public Request Publication Q A Ctx : Type}
    (L : List (HonestCall.Entry Public Request Publication Q A Ctx)) :
    countAcceptedPositions5 L (List.range L.length) = countAcceptedList5 L := by
  have h := countAcceptedPositions5_range_aux L L.length (le_refl _)
  simpa [countAcceptedList5, List.take_length] using h

def collectAcceptedQueriesAux {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    List Nat → Nat → Bounded.Queries (Key × Key)
  | [], _ => ⟨[], []⟩
  | pos :: rest, rem =>
    match acceptedPubOf5 L[pos]? with
    | some pub =>
      match rem with
      | 0 => ⟨[], []⟩
      | rem' + 1 =>
        let tblP := tbl (pos + 1)
        let extW := extFast toIn D interp hok coins tblP pub
        let rk := resultKey (run realKDF (fastScan5 toIn D interp hok coins tblP pub))
        let scanXs := fastScan5Inputs toIn D interp hok coins tblP pub
        let tail := collectAcceptedQueriesAux toIn D interp hok coins L tbl rest rem'
        { owners := extW.toList.map (fun w => w.sk) ++ rk :: tail.owners
          inputs := extW.toList.map (fun w => (w.sk, w.salt)) ++ scanXs ++ tail.inputs }
    | none => collectAcceptedQueriesAux toIn D interp hok coins L tbl rest rem

theorem collectAcceptedQueriesAux_lengths {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    ∀ (positions : List Nat) (rem : Nat),
      let q := collectAcceptedQueriesAux toIn D interp hok coins L tbl positions rem
      q.owners.length ≤ 2 * rem ∧ q.inputs.length ≤ 101 * rem
  | [], _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | pos :: rest, rem => by
    unfold collectAcceptedQueriesAux
    cases acceptedPubOf5 L[pos]? with
    | none => exact collectAcceptedQueriesAux_lengths toIn D interp hok coins L tbl rest rem
    | some pub =>
      cases rem with
      | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | succ rem' =>
        have hTail := collectAcceptedQueriesAux_lengths toIn D interp hok coins L tbl rest rem'
        have hOpt : (extFast toIn D interp hok coins (tbl (pos + 1)) pub).toList.length ≤ 1 := by
          cases extFast toIn D interp hok coins (tbl (pos + 1)) pub <;> simp
        have hScan := fastScan5Inputs_length_le toIn D interp hok coins (tbl (pos + 1)) pub
        dsimp only at hTail ⊢
        simp only [List.length_append, List.length_cons, List.length_map]
        constructor <;> omega

private theorem collectAcceptedQueriesAux_mem {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (pos j : Nat) (pub : Publication)
    (hAt : L[pos]? = some (.event (.submitted j pub true))) :
    ∀ (positions : List Nat) (rem : Nat),
      pos ∈ positions →
      countAcceptedPositions5 L positions ≤ rem →
      let q := collectAcceptedQueriesAux toIn D interp hok coins L tbl positions rem
      let tblP := tbl (pos + 1)
      (∀ w, extFast toIn D interp hok coins tblP pub = some w →
        w.sk ∈ q.owners ∧ (w.sk, w.salt) ∈ q.inputs) ∧
      resultKey (run realKDF (fastScan5 toIn D interp hok coins tblP pub)) ∈ q.owners ∧
      (∀ x ∈ fastScan5Inputs toIn D interp hok coins tblP pub, x ∈ q.inputs) := by
  intro positions
  induction positions with
  | nil => intro _ hMem _; cases hMem
  | cons p rest ih =>
    intro rem hMem hCap
    unfold collectAcceptedQueriesAux
    unfold countAcceptedPositions5 at hCap
    cases hAcc : acceptedPubOf5 L[p]? with
    | none =>
      rw [hAcc] at hCap
      have hNe : pos ≠ p := by
        intro hEq; subst hEq; rw [hAt] at hAcc; cases hAcc
      have hInRest : pos ∈ rest := (List.mem_cons.mp hMem).resolve_left hNe
      rw [Nat.zero_add] at hCap
      exact ih rem hInRest hCap
    | some pub' =>
      rw [hAcc] at hCap
      obtain ⟨j', hP⟩ := (acceptedPubOf5_eq_some_iff L[p]? pub').mp hAcc
      cases rem with
      | zero =>
        exfalso
        exact Nat.not_succ_le_zero (countAcceptedPositions5 L rest)
          (by rw [Nat.add_comm] at hCap; exact hCap)
      | succ rem' =>
        have hCapRest : countAcceptedPositions5 L rest ≤ rem' :=
          Nat.le_of_succ_le_succ (by rw [Nat.add_comm] at hCap; exact hCap)
        rcases List.mem_cons.mp hMem with rfl | hInRest
        · rw [hAt] at hP
          have hPubEq : pub' = pub := by cases hP; rfl
          subst hPubEq
          refine ⟨fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
          · apply List.mem_append_left; rw [hw]; simp
          · apply List.mem_append_left; apply List.mem_append_left; rw [hw]; simp
          · apply List.mem_append_right; exact List.mem_cons_self
          · intro x hx; apply List.mem_append_left; exact List.mem_append_right _ hx
        · obtain ⟨hExtR, hRkR, hScanR⟩ := ih rem' hInRest hCapRest
          refine ⟨fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hExtR w hw).1)
          · exact List.mem_append_right _ (hExtR w hw).2
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hRkR)
          · intro x hx; exact List.mem_append_right _ (hScanR x hx)

def theftCollisionQueries {Req PubT Store SimStore : Type}
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (keys : List Key × List (Key × Key))
    (p : DepPacket5 Req PubT Store SimStore) : Bounded.Queries (Key × Key) :=
  let L := entries p.1.1.journal
  let c := collectAcceptedQueriesAux toIn D interp hok coins L (cTbl p.1.1.journal) (List.range L.length) kSub
  { owners := keys.1 ++ c.owners
    inputs := keys.2 ++ c.inputs }

theorem theftCollisionQueries_charge_le {Req PubT Store SimStore : Type}
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (NU nNotes kSub : Nat) (keys : List Key × List (Key × Key))
    (hK1 : keys.1.length ≤ NU) (hK2 : keys.2.length ≤ nNotes)
    (p : DepPacket5 Req PubT Store SimStore) :
    Bounded.charge 2 (theftCollisionQueries toIn D interp hok coins kSub keys p) ≤
      theftCollisionAllowance NU nNotes kSub := by
  have hLen := collectAcceptedQueriesAux_lengths toIn D interp hok coins
    (entries p.1.1.journal) (cTbl p.1.1.journal) (List.range (entries p.1.1.journal).length) kSub
  dsimp only at hLen
  unfold Bounded.charge theftCollisionQueries theftCollisionAllowance
  simp only [List.length_append]
  omega

def allAcceptedScan5Aux {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (pk : Key) (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    List Nat → Nat → KQ (Option Key)
  | [], _ => .ret none
  | pos :: rest, rem =>
    match acceptedPubOf5 L[pos]? with
    | some pub =>
      match rem with
      | 0 => .ret none
      | rem' + 1 =>
        (fastScan5 toIn D interp hok coins (tbl (pos + 1)) pub).bind fun ans =>
          let cand := resultKey ans
          QProg.query (cand, none) fun candPk =>
            if candPk = pk then .ret (some cand)
            else allAcceptedScan5Aux toIn D interp hok coins pk L tbl rest rem'
    | none => allAcceptedScan5Aux toIn D interp hok coins pk L tbl rest rem

def allAcceptedScan5 {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (pk : Key)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) : KQ (Option Key) :=
  allAcceptedScan5Aux toIn D interp hok coins pk L tbl (List.range L.length) kSub

private theorem allAcceptedScan5Aux_count {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (pk : Key) (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (F : Key × Option Key → Key) :
    ∀ (positions : List Nat) (rem : Nat),
      (qs F (allAcceptedScan5Aux toIn D interp hok coins pk L tbl positions rem)).length ≤ 101 * rem
  | [], _ => Nat.zero_le _
  | pos :: rest, rem => by
    unfold allAcceptedScan5Aux
    cases acceptedPubOf5 L[pos]? with
    | none => exact allAcceptedScan5Aux_count toIn D interp hok coins pk L tbl F rest rem
    | some pub =>
      cases rem with
      | zero => exact Nat.zero_le _
      | succ rem' =>
        have hFast := fastScan5_count toIn D interp hok coins F (tbl (pos + 1)) pub
        have hCont : ∀ ans,
            (qs F (QProg.query (resultKey ans, none) fun candPk =>
              if candPk = pk then .ret (some (resultKey ans))
              else allAcceptedScan5Aux toIn D interp hok coins pk L tbl rest rem')).length ≤
            1 + 101 * rem' := by
          intro ans
          change ((resultKey ans, none) :: qs F (if F (resultKey ans, none) = pk then
              .ret (some (resultKey ans))
            else allAcceptedScan5Aux toIn D interp hok coins pk L tbl rest rem')).length ≤ 1 + 101 * rem'
          rw [List.length_cons]
          split
          · exact Nat.le_add_right 1 (101 * rem')
          · have hRec := allAcceptedScan5Aux_count toIn D interp hok coins pk L tbl F rest rem'
            rw [Nat.add_comm 1 (101 * rem')]
            exact Nat.succ_le_succ hRec
        have hBind := qs_length_bind_le F _ _ 100 (1 + 101 * rem') hFast hCont
        have hArith : 100 + (1 + 101 * rem') = 101 * (rem' + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (101 * rem') 101, ← Nat.add_assoc]
        exact hBind.trans (le_of_eq hArith)

theorem allAcceptedScan5_count {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (pk : Key)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (F : Key × Option Key → Key) :
    (qs F (allAcceptedScan5 toIn D interp hok coins kSub pk L tbl)).length ≤ 101 * kSub :=
  allAcceptedScan5Aux_count toIn D interp hok coins pk L tbl F (List.range L.length) kSub

private theorem run_query_ite5 {Q A R : Type}
    (F : Q → A) (q : Q) (target : A) (dec : ∀ a, Decidable (a = target)) (t f : QProg Q A R) :
    run F (QProg.query q fun a => @ite _ (a = target) (dec a) t f) =
      @ite _ (F q = target) (dec (F q)) (run F t) (run F f) := by
  change run F (@ite _ (F q = target) (dec (F q)) t f) = _
  cases dec (F q) <;> rfl

private theorem allAcceptedScan5Aux_covers {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (k : Key) (pos j : Nat) (pub : Publication) (w : Wspend)
    (hAt : L[pos]? = some (.event (.submitted j pub true)))
    (hExt : extFast toIn D interp hok coins (tbl (pos + 1)) pub = some w)
    (hSk : w.sk = k) :
    ∀ (positions : List Nat) (rem : Nat),
      pos ∈ positions →
      countAcceptedPositions5 L positions ≤ rem →
      (run realKDF (allAcceptedScan5Aux toIn D interp hok coins (R0P.ownerKey k) L tbl positions rem)).getD 0 = k ∨
      (∃ (pos' j' : Nat) (pub' : Publication), L[pos']? = some (.event (.submitted j' pub' true)) ∧
        resultLearned (run realKDF (fastScan5 toIn D interp hok coins (tbl (pos' + 1)) pub'))) ∨
      (∃ (pos' j' : Nat) (pub' : Publication), L[pos']? = some (.event (.submitted j' pub' true)) ∧
        let cand := resultKey (run realKDF (fastScan5 toIn D interp hok coins (tbl (pos' + 1)) pub'))
        cand ≠ k ∧ R0P.ownerKey cand = R0P.ownerKey k) := by
  intro positions
  induction positions with
  | nil => intro _ hMem _; cases hMem
  | cons p rest ih =>
    intro rem hMem hCap
    unfold allAcceptedScan5Aux
    unfold countAcceptedPositions5 at hCap
    cases hAcc : acceptedPubOf5 L[p]? with
    | none =>
      rw [hAcc] at hCap
      have hNe : pos ≠ p := by
        intro hEq; subst hEq; rw [hAt] at hAcc; cases hAcc
      have hInRest : pos ∈ rest := (List.mem_cons.mp hMem).resolve_left hNe
      rw [Nat.zero_add] at hCap
      exact ih rem hInRest hCap
    | some pub' =>
      rw [hAcc] at hCap
      obtain ⟨j', hP⟩ := (acceptedPubOf5_eq_some_iff L[p]? pub').mp hAcc
      cases rem with
      | zero =>
        exfalso
        exact Nat.not_succ_le_zero (countAcceptedPositions5 L rest)
          (by rw [Nat.add_comm] at hCap; exact hCap)
      | succ rem' =>
        have hCapRest : countAcceptedPositions5 L rest ≤ rem' :=
          Nat.le_of_succ_le_succ (by rw [Nat.add_comm] at hCap; exact hCap)
        rw [F2WitnessIdeal.run_bind, run_query_ite5]
        split
        · rename_i hPk
          have hPk' : R0P.ownerKey (resultKey (run realKDF (fastScan5 toIn D interp hok coins (tbl (p + 1)) pub'))) =
              R0P.ownerKey k := hPk
          by_cases hEqK : resultKey (run realKDF (fastScan5 toIn D interp hok coins (tbl (p + 1)) pub')) = k
          · exact Or.inl hEqK
          · exact Or.inr (Or.inr ⟨p, j', pub', hP, hEqK, hPk'⟩)
        · rename_i hPk
          have hPk' : R0P.ownerKey (resultKey (run realKDF (fastScan5 toIn D interp hok coins (tbl (p + 1)) pub'))) ≠
              R0P.ownerKey k := hPk
          rcases List.mem_cons.mp hMem with rfl | hInRest
          · rw [hAt] at hP
            have hPubEq : pub' = pub := by cases hP; rfl
            subst hPubEq
            rcases fastScan5_covers_return toIn D interp hok coins (tbl (pos + 1)) pub' w hExt with hKey | hLearn
            · exfalso
              exact hPk' (congrArg R0P.ownerKey (hKey.trans hSk))
            · exact Or.inr (Or.inl ⟨pos, j, pub', hAt, hLearn⟩)
          · exact ih rem' hInRest hCapRest

theorem allAcceptedScan5_covers_candidate {Public Request Publication Ctx : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (L : List (HonestCall.Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (hCap : countAcceptedList5 L ≤ kSub)
    (k : Key) (pos j : Nat) (pub : Publication) (w : Wspend)
    (hAt : L[pos]? = some (.event (.submitted j pub true)))
    (hExt : extFast toIn D interp hok coins (tbl (pos + 1)) pub = some w)
    (hSk : w.sk = k) :
    (run realKDF (allAcceptedScan5 toIn D interp hok coins kSub (R0P.ownerKey k) L tbl)).getD 0 = k ∨
    (∃ (pos' j' : Nat) (pub' : Publication), L[pos']? = some (.event (.submitted j' pub' true)) ∧
      resultLearned (run realKDF (fastScan5 toIn D interp hok coins (tbl (pos' + 1)) pub'))) ∨
    (∃ (pos' j' : Nat) (pub' : Publication), L[pos']? = some (.event (.submitted j' pub' true)) ∧
      let cand := resultKey (run realKDF (fastScan5 toIn D interp hok coins (tbl (pos' + 1)) pub'))
      cand ≠ k ∧ R0P.ownerKey cand = R0P.ownerKey k) := by
  apply allAcceptedScan5Aux_covers toIn D interp hok coins L tbl k pos j pub w hAt hExt hSk
    (List.range L.length) kSub
  · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hAt).1
  · rw [countAcceptedPositions5_range]
    exact hCap

def theftPacketCandidates5 {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (R : Provider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (p : DepPacket5 Req PubT Store SimStore) : List (AspisRR.Public × Wspend) :=
  (List.range (entries p.1.1.journal).length).filterMap fun pos =>
    match (entries p.1.1.journal)[pos]? with
    | some (HonestCall.Entry.event (HonestCall.Event.submitted _ pub true)) =>
      (extFast toIn D interp hok coins (cTbl p.1.1.journal (pos + 1)) pub).map fun w =>
        (R.publicationStatement pub, w)
    | _ => none

theorem mem_theftPacketCandidates5 {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (R : Provider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (p : DepPacket5 Req PubT Store SimStore) (x : AspisRR.Public) (w : Wspend) :
    (x, w) ∈ theftPacketCandidates5 R toIn D interp hok coins p ↔
      ∃ (pos j : Nat) (pub : PubT), (entries p.1.1.journal)[pos]? = some (.event (.submitted j pub true)) ∧
        extFast toIn D interp hok coins (cTbl p.1.1.journal (pos + 1)) pub = some w ∧
        x = R.publicationStatement pub := by
  unfold theftPacketCandidates5
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨pos, -, h⟩
    split at h
    · rename_i j pub hL
      cases hx : extFast toIn D interp hok coins (cTbl p.1.1.journal (pos + 1)) pub with
      | none => rw [hx] at h; cases h
      | some w' =>
        rw [hx] at h
        change some (R.publicationStatement pub, w') = some (x, w) at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨pos, j, pub, hL, hx, rfl⟩
    · cases h
  · rintro ⟨pos, j, pub, hL, hx, rfl⟩
    refine ⟨pos, (List.getElem?_eq_some_iff.mp hL).1, ?_⟩
    simp only [hL, hx]
    rfl

def theftPacketWin5 {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (R : Provider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (keys : List Key × List (Key × Key)) (p : DepPacket5 Req PubT Store SimStore) : Prop :=
  HonestNoteWitnessWin5Step keys (theftPacketCandidates5 R toIn D interp hok coins p)

theorem theftPacketWin5_imp_keyRec_or_boundedWins
    {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (R : Provider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (NU nNotes kSub : Nat) (keys : List Key × List (Key × Key))
    (hK1 : keys.1.length ≤ NU) (hK2 : keys.2.length ≤ nNotes)
    (p : DepPacket5 Req PubT Store SimStore)
    (hSubCap : countAcceptedList5 (entries p.1.1.journal) ≤ kSub)
    (hWin : theftPacketWin5 R toIn D interp hok coins keys p) :
    (∃ k ∈ keys.1,
      (run realKDF (allAcceptedScan5 toIn D interp hok coins kSub (R0P.ownerKey k)
        (entries p.1.1.journal) (cTbl p.1.1.journal))).getD 0 = k) ∨
    Bounded.wins nullifierPair 2 (theftCollisionAllowance NU nNotes kSub)
      (theftCollisionQueries toIn D interp hok coins kSub keys p) := by
  have hCharge := theftCollisionQueries_charge_le toIn D interp hok coins NU nNotes kSub keys hK1 hK2 p
  have hPosCap : countAcceptedPositions5 (entries p.1.1.journal)
      (List.range (entries p.1.1.journal).length) ≤ kSub := by
    rw [countAcceptedPositions5_range]; exact hSubCap
  obtain ⟨x, w, s, hCand, hParse, hRel, k, hkMem, hMatch⟩ := hWin
  obtain ⟨pos, j, pub, hAt, hExt, _⟩ :=
    (mem_theftPacketCandidates5 R toIn D interp hok coins p x w).mp hCand
  by_cases hEqSk : w.sk = k
  · rcases allAcceptedScan5_covers_candidate toIn D interp hok coins kSub
        (entries p.1.1.journal) (cTbl p.1.1.journal) hSubCap k pos j pub w hAt hExt hEqSk
      with hHit | ⟨pos', j', pub', hAt', hLearn⟩ | ⟨pos', j', pub', hAt', hNe', hPk'⟩
    · exact Or.inl ⟨k, hkMem, hHit⟩
    · right
      refine ⟨hCharge, Or.inr ?_⟩
      obtain ⟨a, ha, b, hb, hne, heq⟩ :=
        fastScan5_learned_in_inputs toIn D interp hok coins (cTbl p.1.1.journal (pos' + 1)) pub' hLearn
      have hMem := (collectAcceptedQueriesAux_mem toIn D interp hok coins
        (entries p.1.1.journal) (cTbl p.1.1.journal) pos' j' pub' hAt'
        (List.range (entries p.1.1.journal).length) kSub
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hAt').1) hPosCap).2.2
      exact Bounded.complete
        (List.mem_append_right _ (hMem a ha))
        (List.mem_append_right _ (hMem b hb)) hne heq
    · right
      refine ⟨hCharge, Or.inl ?_⟩
      have hRkMem := (collectAcceptedQueriesAux_mem toIn D interp hok coins
        (entries p.1.1.journal) (cTbl p.1.1.journal) pos' j' pub' hAt'
        (List.range (entries p.1.1.journal).length) kSub
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hAt').1) hPosCap).2.1
      exact Bounded.complete
        (List.mem_append_right _ hRkMem)
        (List.mem_append_left _ hkMem) hNe' hPk'
  · right
    have hExtMem := (collectAcceptedQueriesAux_mem toIn D interp hok coins
      (entries p.1.1.journal) (cTbl p.1.1.journal) pos j pub hAt
      (List.range (entries p.1.1.journal).length) kSub
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hAt).1) hPosCap).1 w hExt
    rcases hMatch with ⟨salt, hSaltMem, hNf⟩ | hPk
    · refine ⟨hCharge, Or.inr ?_⟩
      obtain ⟨dec, hDec, hR⟩ := hRel
      have hs : s = dec := Option.some.inj (hParse.symm.trans hDec)
      subst hs
      have hEqNf : nullifierPair (w.sk, w.salt) = nullifierPair (k, salt) := by
        unfold nullifierPair
        rw [← hR.2.1.nullifier, hNf]
      exact Bounded.complete
        (List.mem_append_right _ hExtMem.2)
        (List.mem_append_left _ hSaltMem)
        (fun hPair => hEqSk (Prod.mk.inj hPair).1)
        hEqNf
    · refine ⟨hCharge, Or.inl ?_⟩
      exact Bounded.complete
        (List.mem_append_right _ hExtMem.1)
        (List.mem_append_left _ hkMem)
        hEqSk hPk

#print axioms fastScan5_count
#print axioms fastScan5_learned_in_inputs
#print axioms fastScan5_covers_return
#print axioms theftCollisionQueries_charge_le
#print axioms allAcceptedScan5_count
#print axioms allAcceptedScan5_covers_candidate
#print axioms theftPacketWin5_imp_keyRec_or_boundedWins

end AspisE2E.TheoremB5
