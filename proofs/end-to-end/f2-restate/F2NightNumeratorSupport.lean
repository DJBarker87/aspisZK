import F2NightNumeratorDistance
import F2NightSupportMerge

/-! Prepare each selected lane once per support test and retain short circuiting. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSRuntimeInitialDistanceEncoderBridge

attribute [local irreducible] preparedNumerator preparedSymbol countLaneTests filterWithWork
  checkSupportThreshold countJoint meterMerge

private theorem countLaneTests_map {I J : Type} (f : I → J) (test : J → Bool) (xs : List I) :
    countLaneTests test (xs.map f) = countLaneTests (fun i => test (f i)) xs := by
  induction xs with
  | nil => simp only [List.map_nil, countLaneTests]
  | cons x xs ih =>
    rw [List.map_cons, countLaneTests, countLaneTests, ih]

def numeratorSupport (table : Array (CPolynomial WideExact)) (charge : BasisCharge)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29)) (t : InitialTuple) :
    (Bool × Nat) × Nat :=
  let prepared := (selectedLanes S).map (fun lane => (lane, preparedNumerator table (t lane)))
  let visit := fun i : Fin 1048576 =>
    countLaneTests (fun row => decide (W row.1 i = preparedSymbol row.2.1 i)) prepared
  let cost := prepared.map fun row => match charge with
    | .products => row.2.2.1
    | .additions => row.2.2.2
  (checkSupportThreshold 38230 (filterWithWork visit (List.finRange 1048576)), cost.sum)

theorem numeratorSupport_visits (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (S : Finset (Fin 29)) (t : InitialTuple) :
    (numeratorSupport initialBasisTable charge W S t).1 = supportTest W S t := by
  have hv (i : Fin 1048576) :
      countLaneTests (fun row : Fin 29 × (CPolynomial WideExact × Nat × Nat) =>
        decide (W row.1 i = preparedSymbol row.2.1 i))
        ((selectedLanes S).map fun lane => (lane, preparedNumerator initialBasisTable (t lane))) =
      countLaneTests (fun lane => decide (W lane i = initialRuntimeEncoder (t lane) i))
        (selectedLanes S) := by
    simp only [countLaneTests_map, preparedSymbol_value]
  simp only [numeratorSupport, countSupportKeep, countSelectedSupport, countCoordinates, hv]

private theorem sum_map_bound {I : Type} (xs : List I) (f : I → Nat) (cap : Nat)
    (h : ∀ i, f i ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h x) ih).trans_eq (Nat.add_comm _ _)

theorem numeratorSupport_le (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (S : Finset (Fin 29)) (t : InitialTuple) :
    (numeratorSupport initialBasisTable charge W S t).2 ≤ S.card * charge.cap := by
  simp only [numeratorSupport, List.map_map, Function.comp_def, ← selectedLanes_length S]
  apply sum_map_bound
  intro lane
  cases charge
  · exact (preparedNumerator_spec (t lane)).2.1
  · exact (preparedNumerator_spec (t lane)).2.2

def numeratorJoint (table : Array (CPolynomial WideExact)) (charge : BasisCharge)
    (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  meterMerge (fun S t =>
    let out := numeratorSupport table charge W S t
    (out.1.1, out.2)) decoded ∅ [0] (List.finRange 29)

private theorem numeratorKeep_eq (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact) :
    (fun S t => (numeratorSupport initialBasisTable charge W S t).1.1) = releasedKeep W := by
  funext S t
  rw [numeratorSupport_visits]
  exact countSupportKeep_result _ W S t

theorem numeratorJoint_result (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (numeratorJoint initialBasisTable charge W decoded).1 = (meterJoint W decoded).1 := by
  rw [meterJoint_result, numeratorJoint, meterMerge_result]
  simp only [numeratorKeep_eq, countJoint]

theorem numeratorJoint_le (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (numeratorJoint initialBasisTable charge W decoded).2 ≤
      (countJoint W decoded).2 * (29 * charge.cap) := by
  have h (S : Finset (Fin 29)) (t : InitialTuple) :
      (numeratorSupport initialBasisTable charge W S t).2 ≤ 29 * charge.cap :=
    (numeratorSupport_le charge W S t).trans
      (Nat.mul_le_mul_right _ (S.card_le_univ.trans_eq (Fintype.card_fin 29)))
  have hb := meterMerge_work (fun S t =>
    let out := numeratorSupport initialBasisTable charge W S t
    (out.1.1, out.2)) (29 * charge.cap) h decoded ∅ [0] (List.finRange 29)
  simpa only [numeratorJoint, numeratorKeep_eq, countJoint] using hb

#print axioms numeratorSupport_visits
#print axioms numeratorSupport_le
#print axioms numeratorJoint_result
#print axioms numeratorJoint_le

end AspisE2E.F2Night
