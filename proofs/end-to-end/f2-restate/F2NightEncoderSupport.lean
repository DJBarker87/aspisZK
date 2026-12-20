import F2NightEncoderEval
import F2NightSupportMerge

/-! Charge each coefficient actually visited by each attempted lane comparison. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimeEncoder)

def countLaneEval {I : Type} (testLane : I → Bool × Nat) : List I → Bool × Nat
  | [] => (true, 0)
  | lane :: rest =>
    let found := testLane lane
    if found.1 then
      let next := countLaneEval testLane rest
      (next.1, found.2 + next.2)
    else (false, found.2)

private theorem countLaneEval_result {I : Type} (testLane : I → Bool × Nat)
    (lanes : List I) :
    (countLaneEval testLane lanes).1 = (countLaneTests (fun i => (testLane i).1) lanes).1 := by
  induction lanes with
  | nil => rfl
  | cons lane rest ih => cases h : (testLane lane).1 <;> simp [countLaneEval, countLaneTests, h, ih]

private theorem countLaneEval_le {I : Type} (testLane : I → Bool × Nat)
    (cap : Nat) (hcap : ∀ i, (testLane i).2 ≤ cap) (lanes : List I) :
    (countLaneEval testLane lanes).2 ≤ lanes.length * cap := by
  induction lanes with
  | nil => simp [countLaneEval]
  | cons lane rest ih =>
    cases h : (testLane lane).1 <;>
      simp only [countLaneEval, h, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, Nat.add_mul, Nat.one_mul]
    · exact (hcap lane).trans (Nat.le_add_left _ _)
    · exact (Nat.add_le_add (hcap lane) ih).trans_eq (Nat.add_comm _ _)

theorem countLaneEval_skips_suffix :
    countLaneEval (fun b : Bool => (b, if b then 9 else 2)) [false, true] = (false, 2) := rfl

private def compareWithWork {A : Type} [DecidableEq A] (actual : A) (result : A × Nat) :
    Bool × Nat :=
  (decide (actual = result.1), result.2)

private theorem compareWithWork_le {A : Type} [DecidableEq A] (actual : A)
    (result : A × Nat) (cap : Nat) (h : result.2 ≤ cap) :
    (compareWithWork actual result).2 ≤ cap := h

def encoderCompare (W : Fin 29 → InitialWord WideExact)
    (t : InitialTuple) (i : Fin 1048576) (lane : Fin 29) : Bool × Nat :=
  compareWithWork (W lane i) (initialEncoderEvalSteps (t lane) i)

private def countEvalCoordinates {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool × Nat) : List (Fin n) × Nat :=
  filterWithWork (fun x => countLaneEval (agree x) (selectedLanes S)) (List.finRange n)

private theorem countEvalCoordinates_result {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool × Nat) :
    (countEvalCoordinates S agree).1 =
      (countCoordinates S (fun x lane => (agree x lane).1)).1 := by
  simp only [countEvalCoordinates, countCoordinates, filterWithWork_result, countLaneEval_result]

private theorem countEvalCoordinates_le {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool × Nat) (cap : Nat)
    (h : ∀ x lane, (agree x lane).2 ≤ cap) :
    (countEvalCoordinates S agree).2 ≤ n * (29 * cap) := by
  have hs : (selectedLanes S).length ≤ 29 :=
    (selectedLanes_length S).trans_le (S.card_le_univ.trans_eq (Fintype.card_fin 29))
  have hx (x : Fin n) : (countLaneEval (agree x) (selectedLanes S)).2 ≤ 29 * cap :=
    (countLaneEval_le (agree x) cap (h x) (selectedLanes S)).trans (Nat.mul_le_mul_right cap hs)
  simpa only [countEvalCoordinates, List.length_finRange] using
    filterWithWork_le _ (29 * cap) hx (List.finRange n)

attribute [local irreducible] countEvalCoordinates countCoordinates encoderCompare

def encoderSupport (W : Fin 29 → InitialWord WideExact)
    (S : Finset (Fin 29)) (t : InitialTuple) : Bool × Nat :=
  checkSupportThreshold 38230 (countEvalCoordinates S (encoderCompare W t))

private theorem encoderThreshold_result {n threshold : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool × Nat) (test : Fin n → Fin 29 → Bool)
    (h : (fun i lane => (agree i lane).1) = test) :
    (checkSupportThreshold threshold (countEvalCoordinates S agree)).1 =
      (checkSupportThreshold threshold (countCoordinates S test)).1 := by
  have hs := countEvalCoordinates_result S agree
  rw [h] at hs
  exact congrArg (fun xs : List (Fin n) => decide (threshold ≤ xs.length)) hs

attribute [local irreducible] countSupportKeep

theorem encoderSupport_result (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : InitialTuple) :
    (encoderSupport W S t).1 = releasedKeep W S t := by
  let test := fun i lane => decide (W lane i = initialRuntimeEncoder (t lane) i)
  have h : (fun i lane => (encoderCompare W t i lane).1) = test := by
    funext i lane
    simp only [encoderCompare, compareWithWork, initialEncoderEvalSteps_exact, test]
  have hs := encoderThreshold_result (threshold := 38230) S (encoderCompare W t) test h
  exact (show (encoderSupport W S t).1 = (countSupportKeep initialRuntimeEncoder W S t).1 by
    unfold encoderSupport countSupportKeep countSelectedSupport
    exact hs).trans (countSupportKeep_result initialRuntimeEncoder W S t)

private theorem encoderCompare_le (W : Fin 29 → InitialWord WideExact) (t : InitialTuple)
    (x : Fin 1048576) (lane : Fin 29) : (encoderCompare W t x lane).2 ≤ 1025 := by
  unfold encoderCompare
  exact compareWithWork_le (W lane x) (initialEncoderEvalSteps (t lane) x) 1025
    (initialEncoderEvalSteps_le (t lane) x)

private theorem countEvalThreshold_le {n : Nat} (threshold : Nat) (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool × Nat) (cap : Nat)
    (h : ∀ x lane, (agree x lane).2 ≤ cap) :
    (checkSupportThreshold threshold (countEvalCoordinates S agree)).2 ≤ n * (29 * cap) :=
  countEvalCoordinates_le S agree cap h

theorem encoderSupport_le (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : InitialTuple) :
    (encoderSupport W S t).2 ≤ 1048576 * (29 * 1025) :=
  countEvalThreshold_le 38230 S (encoderCompare W t) 1025 (encoderCompare_le W t)

def meterEncoderJoint (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  meterMerge (encoderSupport W) decoded ∅ [0] (List.finRange 29)

private theorem encoderSupport_keep (W : Fin 29 → InitialWord WideExact) :
    (fun S t => (encoderSupport W S t).1) = releasedKeep W := by
  funext S t
  exact encoderSupport_result W S t

theorem meterEncoderJoint_result (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (meterEncoderJoint W decoded).1 = (countJoint W decoded).1 := by
  simp only [meterEncoderJoint, countJoint, meterMerge_result, encoderSupport_keep]

theorem meterEncoderJoint_le (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (meterEncoderJoint W decoded).2 ≤ (countJoint W decoded).2 * (1048576 * (29 * 1025)) := by
  have h := meterMerge_work (encoderSupport W) (1048576 * (29 * 1025))
    (encoderSupport_le W) decoded ∅ [0] (List.finRange 29)
  simpa only [encoderSupport_keep, countJoint, meterEncoderJoint] using h

#print axioms countLaneEval_skips_suffix
#print axioms encoderSupport_result
#print axioms encoderSupport_le
#print axioms meterEncoderJoint_result
#print axioms meterEncoderJoint_le

end AspisE2E.F2Night
