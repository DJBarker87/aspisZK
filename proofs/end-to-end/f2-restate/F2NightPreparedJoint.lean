import F2NightPreparedKeep

/-! Specialize the ordered merge to the prepared support test. -/
set_option autoImplicit false
set_option maxHeartbeats 45000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open scoped BigOperators

def preparedJoint (build : NumeratorBuilder) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat × Nat :=
  preparedMerge (preparedKeep build charge W) decoded ∅ [0] (List.finRange 29)

attribute [local irreducible] preparedMerge meterMerge fieldKeep preparedKeep preparedKeepReference

theorem preparedJoint_projections (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (decoded : Fin 29 → List (InitialMessage WideExact)) :
    ((preparedJoint build charge W decoded).1, (preparedJoint build charge W decoded).2.1) =
      meterMerge (preparedKeepReference build charge W) decoded ∅ [0] (List.finRange 29) ∧
    ((preparedJoint build charge W decoded).1, (preparedJoint build charge W decoded).2.2) =
      fieldJoint charge W decoded := by
  obtain ⟨hp, he⟩ := preparedMerge_projections (preparedKeep build charge W)
    decoded ∅ [0] (List.finRange 29)
  have hp' : (fun S t => ((preparedKeep build charge W S t).1, (preparedKeep build charge W S t).2.1)) =
      preparedKeepReference build charge W :=
    funext fun S => funext fun t => (preparedKeep_projections build hv charge W S t).1
  have he' : (fun S t => ((preparedKeep build charge W S t).1, (preparedKeep build charge W S t).2.2)) =
      fieldKeep charge W :=
    funext fun S => funext fun t => (preparedKeep_projections build hv charge W S t).2
  rw [hp'] at hp
  rw [he'] at he
  exact ⟨hp, he⟩

private theorem sum_prepared_le (build : NumeratorBuilder) (cap : Nat)
    (hc : ∀ m, (build m).2 ≤ cap) (t : InitialTuple) (lanes : List (Fin 29)) :
    (lanes.map fun lane => (build (t lane)).2).sum ≤ lanes.length * cap := by
  induction lanes with
  | nil => exact Nat.zero_le _
  | cons lane rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (hc _) ih).trans_eq (Nat.add_comm _ _)

theorem preparedJoint_preparation_le (build : NumeratorBuilder) (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (preparedJoint build charge W decoded).2.1 ≤ (countJoint W decoded).2 * (29 * cap) := by
  let test := preparedKeepReference build charge W
  have hcap (S : Finset (Fin 29)) (t : InitialTuple) : (test S t).2 ≤ 29 * cap := by
    unfold test preparedKeepReference
    have hlen := (selectedLanes_length S).trans_le (S.card_le_univ.trans_eq (Fintype.card_fin 29))
    exact (sum_prepared_le build cap hc t (selectedLanes S)).trans (Nat.mul_le_mul_right cap hlen)
  have hdecision : (fun S t => (test S t).1) = releasedKeep W := by
    funext S t
    unfold test preparedKeepReference
    exact (fieldKeep_scale charge W S t).1.trans
      (countSupportKeep_result AspisWide.GSRuntimeInitialDistanceEncoderBridge.initialRuntimeEncoder W S t)
  have h := meterMerge_work test (29 * cap) hcap decoded ∅ [0] (List.finRange 29)
  rw [hdecision] at h
  exact (congrArg Prod.snd (preparedJoint_projections build hv charge W decoded).1).le.trans h

#print axioms preparedJoint_projections
#print axioms preparedJoint_preparation_le

end AspisE2E.F2Night
