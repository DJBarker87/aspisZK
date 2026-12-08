import AspisRRFastDecBank
import AspisWXDominates

set_option autoImplicit false
noncomputable section

namespace AspisRRFastDec

open CompPoly CompPoly.GuruswamiSudan
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealDeliveredB AspisRR.RealKSBridge
open AspisRR.RealAssemble AspisRR.BlitzBoundary
open AspisWideTower AspisV8R15.ExactTowerBase AspisPool.AlgorithmicCircleDecoderV7
open AspisR1
open AspisWX

attribute [local irreducible] AspisR1.InitialResponses.Close
  AspisR1.ConcreteBinding.candidates
  AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates

/-- Received initial-round words recovered from the oracle table and publication,
identical to `extPub` and `extOfListDecoder`. -/
def recoveredWords {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (t : List (Bytes × State)) (pub : Publication) :
    Fin 29 → InitialWord WideExact :=
  let inp := toIn pub
  let words := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
    (t, ((inp.statement, inp.proof), true))
  LiteralTypedWords.word ExactBaseProjection.embed
    (algebraMap QM31Exact WideExact) words.c1 words.c2

/-- Extractor built from an arbitrary valid interpolation backend `interp` and finite-word
coins `c'`: same word recovery, 29-lane fast decoder bank, same joint merge and scan. -/
def extFast {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (c' : Bank.Coins) :
    Extractor (Witness := SpendRelation.Wspend) (Publication := Publication)
      (Q := Bytes) (A := State) :=
  fun t pub =>
    let inp := toIn pub
    (SemanticPublicWire.parsePublic inp.statement.pubBytes).bind fun decoded =>
      let W := recoveredWords toIn D t pub
      (Bank.run interp hok W c').bind fun out =>
        LiteralComputedCandidateExtract.extract decoded W (Bank.decodedLists W out)

/-- Every witness returned by `extFast` satisfies `RelS`. -/
theorem extFast_returned_valid {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (c' : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) (w : SpendRelation.Wspend)
    (h : extFast toIn D interp hok c' t pub = some w) :
    RelS (toIn pub).statement w := by
  unfold extFast at h
  dsimp only at h
  cases hp : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none =>
    rw [hp, Option.bind_none] at h
    cases h
  | some decoded =>
    rw [hp, Option.bind_some] at h
    cases hrun : Bank.run interp hok (recoveredWords toIn D t pub) c' with
    | none =>
      rw [hrun, Option.bind_none] at h
      cases h
    | some out =>
      rw [hrun, Option.bind_some] at h
      exact ⟨decoded, hp, LiteralComputedCandidateExtract.returned_valid decoded _ _ w h⟩

/-- On any coin vector `c'` where the fast decoder bank does not fail, if the concrete
extractor `extPub toIn D c` returns a `RelS`-valid witness for some `c`, then
`extFast toIn D interp hok c'` also returns a `RelS`-valid witness. -/
theorem extFast_of_not_failed {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (c' : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication)
    (hdom : ∃ (c : Coins) (w : SpendRelation.Wspend),
      extPub toIn D c t pub = some w ∧ RelS (toIn pub).statement w)
    (hno : ¬ Bank.failed interp hok (recoveredWords toIn D t pub) c') :
    ∃ w' : SpendRelation.Wspend,
      extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w' := by
  rcases hdom with ⟨c, w, hw, _⟩
  unfold extPub extF AspisRR.RoundKS83.extractWords at hw
  unfold extFast
  dsimp only at hw ⊢
  cases hp : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none =>
    rw [hp, Option.bind_none] at hw
    cases hw
  | some decoded =>
    rw [hp, Option.bind_some] at hw
    rw [Option.bind_some]
    unfold GSByteJointSpendExtractor.extract at hw
    cases hrun0 : GSConcreteByteDecoderBank.run _ c with
    | none =>
      rw [hrun0, Option.bind_none] at hw
      cases hw
    | some out0 =>
      rw [hrun0, Option.bind_some] at hw
      set W := recoveredWords toIn D t pub
      obtain ⟨out1, hrun1, hcomp1⟩ := Bank.not_failed_complete interp hok W c' hno
      rw [hrun1, Option.bind_some]
      have hsub1 := AspisWX.jointCandidates_subset_bindingCandidates W
        (GSByteJointSpendExtractor.decodedLists W out0)
      have heq2 := AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates_to_bindingCandidates
        W (Bank.decodedLists W out1) hcomp1
      have hsubCand : ∀ u ∈ AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
          (GSByteJointSpendExtractor.decodedLists W out0),
          u ∈ AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
            (Bank.decodedLists W out1) := by
        intro u hu
        have hu1 : u ∈ ConcreteBinding.candidates W := hsub1 (List.mem_toFinset.mpr hu)
        have hu2 : u ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
            (Bank.decodedLists W out1)).toFinset := by
          rw [heq2]
          exact hu1
        exact List.mem_toFinset.mp hu2
      have hsubTrace : ∀ A ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
          (GSByteJointSpendExtractor.decodedLists W out0)).map CandidateListWitnessExtract.rows,
          A ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
            (Bank.decodedLists W out1)).map CandidateListWitnessExtract.rows := by
        intro A hA
        rcases List.mem_map.mp hA with ⟨u, hu, rfl⟩
        exact List.mem_map.mpr ⟨u, hsubCand u hu, rfl⟩
      obtain ⟨w', hw'⟩ := AspisWX.extractList_mono decoded _ _ hsubTrace w hw
      refine ⟨w', hw', decoded, hp, LiteralComputedCandidateExtract.returned_valid decoded W _ w' hw'⟩

private theorem indicator_le_of_imp {p q : Prop} (h : p → q) :
    indicator p ≤ indicator q := by
  classical
  unfold indicator
  split_ifs with hp hq
  · exact le_rfl
  · exact (hq (h hp)).elim
  · norm_num
  · exact le_rfl

private theorem mean_le_of_le {X : Type*} [Fintype X] (f g : X → ℚ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- Average dominance: if `extPub toIn D c` returns a `RelS`-valid witness on `(t, pub)` for
some `c`, then the mean over `c'` of the indicator that `extFast toIn D interp hok c'` fails
to return a `RelS`-valid witness on `(t, pub)` is at most `2^-126` (in fact strictly less). -/
theorem fastExt_avgDominates_lt {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (t : List (Bytes × State)) (pub : Publication)
    (hdom : ∃ (c : Coins) (w : SpendRelation.Wspend),
      extPub toIn D c t pub = some w ∧ RelS (toIn pub).statement w) :
    mean (fun c' : Bank.Coins =>
      indicator (¬ ∃ w' : SpendRelation.Wspend,
        extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w')) <
      (1 / 2 : ℚ) ^ 126 := by
  let W := recoveredWords toIn D t pub
  have hle : mean (fun c' : Bank.Coins =>
      indicator (¬ ∃ w' : SpendRelation.Wspend,
        extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w')) ≤
      mean (fun c' : Bank.Coins => indicator (Bank.failed interp hok W c')) := by
    apply mean_le_of_le
    intro c'
    apply indicator_le_of_imp
    intro hfail
    by_contra hno
    exact hfail (extFast_of_not_failed toIn D interp hok c' t pub hdom hno)
  exact lt_of_le_of_lt hle (Bank.failure_small interp hok W)

theorem fastExt_avgDominates {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (t : List (Bytes × State)) (pub : Publication)
    (hdom : ∃ (c : Coins) (w : SpendRelation.Wspend),
      extPub toIn D c t pub = some w ∧ RelS (toIn pub).statement w) :
    mean (fun c' : Bank.Coins =>
      indicator (¬ ∃ w' : SpendRelation.Wspend,
        extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w')) ≤
      (1 / 2 : ℚ) ^ 126 :=
  le_of_lt (fastExt_avgDominates_lt toIn D interp hok t pub hdom)

#check @extFast
#check @extFast_returned_valid
#check @extFast_of_not_failed
#check @fastExt_avgDominates_lt
#check @fastExt_avgDominates

#print axioms extFast
#print axioms extFast_returned_valid
#print axioms extFast_of_not_failed
#print axioms fastExt_avgDominates_lt
#print axioms fastExt_avgDominates

end AspisRRFastDec
end
