import F2NightStoredPoint
import F2NightFieldSupport

/-! The one-per-symbol meter counts exact distance and support requests. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open scoped BigOperators

/-- Value and coordinate work for one request. The numerator and the
subsequent WideExact arithmetic retain their separate accounting. -/
def pointEncoderSymbol (m : InitialMessage WideExact) (i : Fin 1048576) :
    WideExact × PointWork :=
  let coord := meteredRuntimePoint i
  ((fieldEncoderAt coord.1 (encodeInitialC m).val).1, coord.2)

theorem pointEncoderSymbol_spec (m : InitialMessage WideExact) (i : Fin 1048576) :
    pointEncoderSymbol m i = (initialRuntimeEncoder m i, ⟨209, 105, 1, 1⟩) := by
  simp only [pointEncoderSymbol, meteredRuntimePoint_spec]
  exact congrArg (fun value : WideExact => (value, (⟨209, 105, 1, 1⟩ : PointWork)))
    (fieldInitialEncoder_value m i)

theorem pointEncoderSymbol_unit (m : InitialMessage WideExact) (i : Fin 1048576) :
    ((pointEncoderSymbol m i).1, (pointEncoderSymbol m i).2.inversions) =
      fieldSymbol .inversions m i := by
  rw [pointEncoderSymbol_spec]
  exact Prod.ext (fieldSymbol_value .inversions m i).symm rfl

private theorem fieldSymbol_unit_count (m : InitialMessage WideExact) (i : Fin 1048576) :
    (fieldSymbol .inversions m i).2 = 1 := rfl

attribute [local irreducible] filterCandidates rootLane countClose countAgreement fieldSymbol

private theorem agreementRequests {K : Type} [DecidableEq K] {n : Nat}
    (received : Fin n → K) (f : Fin n → K × Nat) (h : ∀ i, (f i).2 = 1) :
    (countAgreement received f).2 = Fintype.card (Fin n) := by
  unfold countAgreement
  show (∑ i : Fin n, (f i).2) = _
  calc
    (∑ i : Fin n, (f i).2) = ∑ _ : Fin n, (1 : Nat) :=
      Finset.sum_congr rfl (fun i _ => h i)
    _ = Fintype.card (Fin n) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_one]
      rfl

private theorem filterRequests {I : Type} (test : I → Bool × Nat) (s : Nat)
    (h : ∀ i, (test i).2 = s) (xs : List I) :
    (filterWithWork test xs).2 = xs.length * s := by
  induction xs with
  | nil => simp only [filterWithWork, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
    simp only [filterWithWork, h, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

theorem fieldCloseLane_requests (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (fieldCloseLane .inversions received raw).2 = (countClose received raw).2.2 := by
  have h :
      (fieldCloseLane .inversions received raw).2 =
        (filterCandidates raw).length * Fintype.card (Fin 1048576) :=
    filterRequests (fun m : InitialMessage WideExact =>
      let score := countAgreement received (fieldSymbol .inversions m)
      (decide (38230 ≤ score.1), score.2)) _
      (fun m => agreementRequests received (fieldSymbol .inversions m) (fieldSymbol_unit_count m)) _
  rw [h, countClose]

theorem packFieldCloseBank_requests (W : Fin 29 → InitialWord WideExact) (out : RootBank) :
    (packFieldCloseBank .inversions W out).2 =
      (closeBankTotals (some (materializeCloseBank W out))).2 := by
  simp only [packFieldCloseBank, closeBankTotals, closeLane_eq, fieldCloseLane_requests]

private theorem countLaneEval_unit {I : Type} (test : I → Bool) (lanes : List I) :
    countLaneEval (fun i => (test i, 1)) lanes = countLaneTests test lanes := by
  induction lanes with
  | nil => rfl
  | cons i rest ih =>
    cases h : test i <;> simp only [countLaneEval, countLaneTests, h, ih,
      Bool.false_eq_true, ↓reduceIte, Nat.add_comm 1]

attribute [local irreducible] filterWithWork countLaneEval countLaneTests checkSupportThreshold

theorem fieldKeep_requests (W : Fin 29 → InitialWord WideExact) :
    fieldKeep .inversions W = supportTest W := by
  funext S t
  let unit := fun (i : Fin 1048576) lane =>
    (decide (W lane i = (fieldSymbol .inversions (t lane) i).1),
      (fieldSymbol .inversions (t lane) i).2)
  let test := fun (i : Fin 1048576) lane => decide (W lane i = initialRuntimeEncoder (t lane) i)
  have hunit : unit = fun i lane => (test i lane, 1) := by
    funext i lane
    exact Prod.ext (by simp only [unit, test, fieldSymbol_value])
      (fieldSymbol_unit_count (t lane) i)
  have hpred : (fun i => countLaneEval (unit i) (selectedLanes S)) =
      (fun i => countLaneTests (test i) (selectedLanes S)) := by
    funext i
    rw [hunit, countLaneEval_unit]
  change checkSupportThreshold 38230 (filterWithWork _ _) =
    checkSupportThreshold 38230 (filterWithWork _ _)
  exact congrArg (fun f : Fin 1048576 → Bool × Nat =>
    checkSupportThreshold 38230 (filterWithWork f (List.finRange 1048576))) hpred

theorem fieldJoint_requests (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    fieldJoint .inversions W decoded = meterJoint W decoded := by
  unfold fieldJoint meterJoint
  rw [fieldKeep_requests]

#print axioms pointEncoderSymbol_spec
#print axioms pointEncoderSymbol_unit
#print axioms fieldCloseLane_requests
#print axioms packFieldCloseBank_requests
#print axioms fieldKeep_requests
#print axioms fieldJoint_requests

end AspisE2E.F2Night
