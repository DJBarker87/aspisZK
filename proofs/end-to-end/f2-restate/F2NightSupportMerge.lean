import F2NightSupportCost
import F2NightJointCost

/-! Charge the work of each individual keep test in the ordered merge. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimeEncoder)

abbrev KeepMeter := Finset (Fin 29) → InitialTuple → Bool × Nat

def meterAdvance (test : KeepMeter) (S : Finset (Fin 29)) (lane : Fin 29)
    (family : List InitialTuple) (decoded : List (InitialMessage WideExact)) :
    List InitialTuple × Nat :=
  let expanded := family.flatMap fun t => decoded.map (Function.update t lane)
  let filtered := filterWithWork (test (insert lane S)) expanded
  (filtered.1.dedup, filtered.2)

private theorem meterAdvance_result (test : KeepMeter) (S : Finset (Fin 29)) (lane : Fin 29)
    (family : List InitialTuple) (decoded : List (InitialMessage WideExact)) :
    (meterAdvance test S lane family decoded).1 =
      (countAdvance (fun T t => (test T t).1) S lane family decoded).1 := by
  simp only [meterAdvance, countAdvance, filterWithWork_result]

private theorem meterAdvance_work (test : KeepMeter) (cap : Nat)
    (hcap : ∀ S t, (test S t).2 ≤ cap) (S : Finset (Fin 29)) (lane : Fin 29)
    (family : List InitialTuple) (decoded : List (InitialMessage WideExact)) :
    (meterAdvance test S lane family decoded).2 ≤
      (countAdvance (fun T t => (test T t).1) S lane family decoded).2 * cap :=
  filterWithWork_le _ cap (hcap _) _

attribute [local irreducible] meterAdvance countAdvance

def meterMerge (test : KeepMeter) (decoded : Fin 29 → List (InitialMessage WideExact))
    (S : Finset (Fin 29)) (family : List InitialTuple) : List (Fin 29) → List InitialTuple × Nat
  | [] => (family, 0)
  | lane :: rest =>
    let row := meterAdvance test S lane family (decoded lane)
    let next := meterMerge test decoded (insert lane S) row.1 rest
    (next.1, row.2 + next.2)

theorem meterMerge_result (test : KeepMeter)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (S : Finset (Fin 29))
    (family : List InitialTuple) (lanes : List (Fin 29)) :
    (meterMerge test decoded S family lanes).1 =
      (countMerge (fun T t => (test T t).1) decoded S family lanes).1 := by
  induction lanes generalizing S family with
  | nil => rfl
  | cons lane rest ih => simp only [meterMerge, countMerge, ih, meterAdvance_result]

theorem meterMerge_work (test : KeepMeter) (cap : Nat)
    (hcap : ∀ S t, (test S t).2 ≤ cap) (decoded : Fin 29 → List (InitialMessage WideExact))
    (S : Finset (Fin 29)) (family : List InitialTuple) (lanes : List (Fin 29)) :
    (meterMerge test decoded S family lanes).2 ≤
      (countMerge (fun T t => (test T t).1) decoded S family lanes).2 * cap := by
  induction lanes generalizing S family with
  | nil => simp only [meterMerge, countMerge, Nat.zero_mul, Nat.le_refl]
  | cons lane rest ih =>
    simp only [meterMerge, countMerge, Nat.add_mul]
    refine Nat.add_le_add (meterAdvance_work test cap hcap S lane family _) ?_
    rw [← meterAdvance_result]
    exact ih _ _

abbrev supportTest (W : Fin 29 → InitialWord WideExact) : KeepMeter :=
  countSupportKeep initialRuntimeEncoder W

private theorem supportTest_result (W : Fin 29 → InitialWord WideExact) :
    (fun S t => (supportTest W S t).1) = releasedKeep W := by
  funext S t
  exact countSupportKeep_result _ W S t

def meterJoint (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  meterMerge (supportTest W) decoded ∅ [0] (List.finRange 29)

attribute [local irreducible] countSupportKeep meterMerge countMerge

theorem meterJoint_result (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (meterJoint W decoded).1 = (countJoint W decoded).1 := by
  simp only [meterJoint, countJoint, meterMerge_result, supportTest_result]

theorem meterJoint_work (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (meterJoint W decoded).2 ≤ (countJoint W decoded).2 * (1048576 * 29) := by
  have h := meterMerge_work (supportTest W) (1048576 * 29)
    (countSupportKeep_work initialRuntimeEncoder W) decoded ∅ [0] (List.finRange 29)
  simpa only [supportTest_result, countJoint, meterJoint] using h

#print axioms meterMerge_result
#print axioms meterMerge_work
#print axioms meterJoint_result
#print axioms meterJoint_work

end AspisE2E.F2Night
