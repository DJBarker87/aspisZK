import F2NightPreparedMerge
import F2NightPreparedSupport
import F2NightFieldSupport

/-! Meter both charges in the same ordered bank and merge traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 30000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open scoped BigOperators

private def packKeep (out : (Bool × Nat) × Nat) : Bool × Nat × Nat :=
  (out.1.1, out.2, out.1.2)

def preparedKeep (build : NumeratorBuilder) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) : DualKeepMeter := fun S t =>
  packKeep (preparedSupportWith build charge W t (selectedLanes S) (List.finRange 1048576))

attribute [local irreducible] preparedSupportWith filterWithWork countLaneEval
  checkSupportThreshold fieldSymbol countLaneTests

private theorem fieldKeep_comparison (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (S : Finset (Fin 29)) (t : InitialTuple) :
    checkSupportThreshold 38230
      (filterWithWork (fun i => countLaneEval (fieldCompare charge W t i) (selectedLanes S))
        (List.finRange 1048576)) = fieldKeep charge W S t := by
  unfold fieldKeep
  have h : (fun (i : Fin 1048576) lane => fieldCompare charge W t i lane) =
    (fun (i : Fin 1048576) lane =>
      let v := fieldSymbol charge (t lane) i
      (decide (W lane i = v.1), v.2)) := by
    rfl
  exact congrArg (fun cmp : Fin 1048576 → Fin 29 → Bool × Nat =>
    checkSupportThreshold 38230
      (filterWithWork (fun i => countLaneEval (cmp i) (selectedLanes S)) (List.finRange 1048576))) h

attribute [local irreducible] fieldKeep fullNumeratorSupport List.finRange

theorem preparedSupportAt_field (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29)) (t : InitialTuple) :
    preparedSupportWith build charge W t (selectedLanes S) (List.finRange 1048576) =
      (fieldKeep charge W S t, ((selectedLanes S).map fun lane => (build (t lane)).2).sum) := by
  refine (preparedSupportWith_spec build hv charge W t (selectedLanes S) (List.finRange 1048576)).trans ?_
  exact congrArg
    (fun v : Bool × Nat => (v, ((selectedLanes S).map fun lane => (build (t lane)).2).sum))
    (fieldKeep_comparison charge W S t)

def preparedKeepReference (build : NumeratorBuilder) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) : KeepMeter := fun S t =>
  ((fieldKeep charge W S t).1, ((selectedLanes S).map fun lane => (build (t lane)).2).sum)

def KeepProjections (row : Bool × Nat × Nat) (prep field : Bool × Nat) : Prop :=
  (row.1, row.2.1) = prep ∧ (row.1, row.2.2) = field

private theorem packKeep_projections (x : (Bool × Nat) × Nat) (y : Bool × Nat) (n : Nat)
    (h : x = (y, n)) : KeepProjections (packKeep x) (y.1, n) y := by
  subst x
  exact ⟨rfl, Prod.eta y⟩

theorem preparedKeep_projections (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29)) (t : InitialTuple) :
    KeepProjections (preparedKeep build charge W S t)
      (preparedKeepReference build charge W S t) (fieldKeep charge W S t) :=
  packKeep_projections
    (preparedSupportWith build charge W t (selectedLanes S) (List.finRange 1048576))
    (fieldKeep charge W S t) (((selectedLanes S).map fun lane => (build (t lane)).2).sum)
    (preparedSupportAt_field build hv charge W S t)

#print axioms preparedSupportAt_field
#print axioms preparedKeep_projections

end AspisE2E.F2Night
