import AspisRRKS16Hit

/-! Chronological accounting for explicitly tagged adversary and routed reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC1
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
attribute [local instance] Classical.propDecidable

abbrev Tagged := Bool × (Bytes × State)

def askCount : List Tagged → Nat
  | [] => 0
  | (ask, _) :: xs => (if ask then 1 else 0) + askCount xs

def routeWeight : Table Bytes State → List Tagged → ℚ
  | _, [] => 0
  | T, (ask, (a, v)) :: xs =>
    (if ask = false ∧ (T a = none ∧ AspisRows40.FinalStarts.decFinal a T ≠ none)
      then charge40 a T else 0) + routeWeight (put T a v) xs

/-- Only tagged ask positions pay capMax; other reads retain their exact chronological weight. -/
theorem split_weight (T : Table Bytes State) (xs : List Tagged) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T (xs.map Prod.snd) ≤
      (askCount xs : ℚ) * capMax + routeWeight T xs := by
  induction xs generalizing T with
  | nil => simp [decoderFirstWeight, askCount, routeWeight]
  | cons x xs ih =>
    rcases x with ⟨ask, a, v⟩
    have h := ih (put T a v)
    have hc := charge40_le_capMax a T
    have hn := capMax_nonneg
    cases ask <;> by_cases hd : T a = none ∧ AspisRows40.FinalStarts.decFinal a T ≠ none <;>
      simp [decoderFirstWeight, askCount, routeWeight, hd] at * <;> linarith


#print axioms split_weight
end AspisRR.RoundKSC1
end
