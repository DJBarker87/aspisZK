import F2NightFieldDistance
import F2NightEncoderSupport

/-! Scale field-operation charges by the support comparisons actually attempted. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimeEncoder)

private theorem countLaneEval_scale {I : Type} (meter : I → Bool × Nat)
    (test : I → Bool) (cap : Nat) (h : ∀ i, (meter i).1 = test i)
    (hc : ∀ i, (meter i).2 ≤ cap) (xs : List I) :
    (countLaneEval meter xs).1 = (countLaneTests test xs).1 ∧
      (countLaneEval meter xs).2 ≤ (countLaneTests test xs).2 * cap := by
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    cases hx : test x <;> simp only [countLaneEval, countLaneTests, h x, hx,
      Bool.false_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    · exact ⟨True.intro, hc x⟩
    · exact ⟨ih.1, (Nat.add_le_add (hc x) ih.2).trans_eq (Nat.add_comm _ _)⟩

theorem filterWithWork_scale {I : Type} (a b : I → Bool × Nat) (cap : Nat)
    (h : ∀ x, (a x).1 = (b x).1 ∧ (a x).2 ≤ (b x).2 * cap) (xs : List I) :
    (filterWithWork a xs).1 = (filterWithWork b xs).1 ∧
      (filterWithWork a xs).2 ≤ (filterWithWork b xs).2 * cap := by
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    simp only [filterWithWork, (h x).1, ih.1, Nat.add_mul]
    exact ⟨True.intro, Nat.add_le_add (h x).2 ih.2⟩

private theorem meterMerge_scale (a b : KeepMeter) (cap : Nat)
    (h : ∀ S t, (a S t).1 = (b S t).1 ∧ (a S t).2 ≤ (b S t).2 * cap)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (S : Finset (Fin 29))
    (family : List InitialTuple) (lanes : List (Fin 29)) :
    (meterMerge a decoded S family lanes).1 = (meterMerge b decoded S family lanes).1 ∧
      (meterMerge a decoded S family lanes).2 ≤ (meterMerge b decoded S family lanes).2 * cap := by
  induction lanes generalizing S family with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons lane rest ih =>
    have ha := filterWithWork_scale (a (insert lane S)) (b (insert lane S)) cap (h _)
      (family.flatMap fun t => (decoded lane).map (Function.update t lane))
    have hr : (meterAdvance a S lane family (decoded lane)).1 =
        (meterAdvance b S lane family (decoded lane)).1 :=
      congrArg List.dedup ha.1
    have hc : (meterAdvance a S lane family (decoded lane)).2 ≤
        (meterAdvance b S lane family (decoded lane)).2 * cap := ha.2
    simp only [meterMerge, hr, Nat.add_mul]
    exact ⟨(ih _ _).1, Nat.add_le_add hc (ih _ _).2⟩

def fieldKeep (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact) :
    KeepMeter := fun S t =>
  let cmp := fun (i : Fin 1048576) lane =>
    let v := fieldSymbol charge (t lane) i
    (decide (W lane i = v.1), v.2)
  checkSupportThreshold 38230
    (filterWithWork (fun i => countLaneEval (cmp i) (selectedLanes S)) (List.finRange 1048576))

private theorem threshold_scale {n threshold cap : Nat} (a b : List (Fin n) × Nat)
    (h : a.1 = b.1 ∧ a.2 ≤ b.2 * cap) :
    (checkSupportThreshold threshold a).1 = (checkSupportThreshold threshold b).1 ∧
      (checkSupportThreshold threshold a).2 ≤ (checkSupportThreshold threshold b).2 * cap :=
  ⟨congrArg (fun xs : List (Fin n) => decide (threshold ≤ xs.length)) h.1, h.2⟩

attribute [local irreducible] fieldSymbol filterWithWork countLaneEval countLaneTests checkSupportThreshold

theorem fieldKeep_scale (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (S : Finset (Fin 29)) (t : InitialTuple) :
    (fieldKeep charge W S t).1 = (supportTest W S t).1 ∧
      (fieldKeep charge W S t).2 ≤ (supportTest W S t).2 * charge.cap := by
  let a := fun (i : Fin 1048576) lane =>
    (decide (W lane i = (fieldSymbol charge (t lane) i).1), (fieldSymbol charge (t lane) i).2)
  let b := fun (i : Fin 1048576) lane => decide (W lane i = initialRuntimeEncoder (t lane) i)
  have hc i := countLaneEval_scale (a i) (b i) charge.cap
    (fun lane => by simp only [a, b, fieldSymbol_value])
    (fun lane => fieldSymbol_le charge (t lane) i) (selectedLanes S)
  have hs := filterWithWork_scale _ _ charge.cap hc (List.finRange 1048576)
  simpa only [fieldKeep, countSupportKeep, countSelectedSupport, countCoordinates, a, b]
    using threshold_scale (threshold := 38230) _ _ hs

def fieldJoint (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  meterMerge (fieldKeep charge W) decoded ∅ [0] (List.finRange 29)

theorem fieldJoint_scale (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (fieldJoint charge W decoded).1 = (meterJoint W decoded).1 ∧
      (fieldJoint charge W decoded).2 ≤ (meterJoint W decoded).2 * charge.cap :=
  meterMerge_scale (fieldKeep charge W) (supportTest W) charge.cap (fieldKeep_scale charge W)
    decoded ∅ [0] (List.finRange 29)

theorem fieldComparison_first_mismatch :
    countLaneEval (fun b : Bool => (b, if b then 19 else 3)) [false, true] = (false, 3) := by
  simp only [countLaneEval, Bool.false_eq_true, ↓reduceIte]

#print axioms filterWithWork_scale
#print axioms fieldKeep_scale
#print axioms fieldJoint_scale
#print axioms fieldComparison_first_mismatch

end AspisE2E.F2Night
