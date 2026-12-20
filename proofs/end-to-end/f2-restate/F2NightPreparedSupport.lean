import F2NightPreparedEval

/-! Reuse prepared numerators in the original short-circuit lane order. -/
set_option autoImplicit false
set_option maxHeartbeats 100000

noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9

private theorem countLaneEval_map {A B : Type} (f : A → B) (test : B → Bool × Nat) (xs : List A) :
    countLaneEval test (xs.map f) = countLaneEval (fun a => test (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, countLaneEval, ih]

def preparedCompare (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (i : Fin 1048576) (row : Fin 29 × (CPolynomial WideExact × Nat)) : Bool × Nat :=
  let v := preparedEvalSymbol charge row.2.1 i
  (decide (W row.1 i = v.1), v.2)

def fieldCompare (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (t : InitialTuple) (i : Fin 1048576) (lane : Fin 29) : Bool × Nat :=
  let v := fieldSymbol charge (t lane) i
  (decide (W lane i = v.1), v.2)

private theorem preparedCompare_eq (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (t : InitialTuple)
    (i : Fin 1048576) (lane : Fin 29) :
    preparedCompare charge W i (lane, build (t lane)) = fieldCompare charge W t i lane :=
  congrArg (fun v : WideExact × Nat => (decide (W lane i = v.1), v.2))
    (preparedEvalSymbol_eq build hv charge (t lane) i)

attribute [local irreducible] preparedCompare fieldCompare countLaneEval

/-- Return the same result and symbol charge at every coordinate after placing
one shared numerator behind each lane occurrence. This also applies to lists
with repeated lanes. -/
theorem preparedChecks (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (t : InitialTuple) (lanes : List (Fin 29)) :
    (fun i => countLaneEval (preparedCompare charge W i)
      (lanes.map fun lane => (lane, build (t lane)))) =
    (fun i => countLaneEval (fieldCompare charge W t i) lanes) := by
  funext i
  rw [countLaneEval_map]
  exact congrArg (fun f => countLaneEval f lanes) (funext (preparedCompare_eq build hv charge W t i))

/-- Return the decision and symbol charge, and separately the cost of
preparing each selected lane. The ordered coordinate list is traversed once. -/
def preparedSupportWith (build : NumeratorBuilder) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (t : InitialTuple) (lanes : List (Fin 29))
    (coords : List (Fin 1048576)) : (Bool × Nat) × Nat :=
  let rows := lanes.map (fun lane => (lane, build (t lane)))
  let checks := fun i => countLaneEval (preparedCompare charge W i) rows
  (checkSupportThreshold 38230 (filterWithWork checks coords), (rows.map fun r => r.2.2).sum)

theorem preparedSupportWith_spec (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (t : InitialTuple) (lanes : List (Fin 29))
    (coords : List (Fin 1048576)) :
    preparedSupportWith build charge W t lanes coords =
      (checkSupportThreshold 38230
        (filterWithWork (fun i => countLaneEval (fieldCompare charge W t i) lanes) coords),
       (lanes.map fun lane => (build (t lane)).2).sum) := by
  refine Prod.ext ?_ ?_
  · exact congrArg
      (fun f : Fin 1048576 → Bool × Nat => checkSupportThreshold 38230 (filterWithWork f coords))
      (preparedChecks build hv charge W t lanes)
  · simp only [preparedSupportWith, List.map_map, Function.comp_def]

#print axioms preparedChecks
#print axioms preparedSupportWith_spec

end AspisE2E.F2Night
