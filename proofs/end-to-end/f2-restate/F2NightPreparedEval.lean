import F2NightFullNumeratorPasses
import F2NightPointRequests

/-! Evaluate the same prepared numerator in the distance and support passes.
Keep preparation and symbol arithmetic in separate counters. -/
set_option autoImplicit false
set_option maxHeartbeats 125000

noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter

/-- One symbol request. The coordinate is computed once, and the selected
WideExact operation count is projected from the resulting evaluation. -/
def preparedEvalSymbol (charge : EncoderCharge) (p : CPolynomial WideExact)
    (i : Fin 1048576) : WideExact × Nat :=
  let point := meteredRuntimePoint i
  let out := fieldEncoderAt point.1 p.val
  (out.1, match charge with
    | .products => out.2.1
    | .additions => out.2.2
    | .inversions => 1)

theorem preparedEvalSymbol_eq (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m)
    (charge : EncoderCharge) (m : InitialMessage WideExact) (i : Fin 1048576) :
    preparedEvalSymbol charge (build m).1 i = fieldSymbol charge m i := by
  have hpoint : (meteredRuntimePoint i).1 = initialRuntimePoint i :=
    congrArg Prod.fst (meteredRuntimePoint_spec i)
  have hv' : (build m).1.val = (encodeInitialC m).val := congrArg Subtype.val (hv m)
  have h : fieldEncoderAt (meteredRuntimePoint i).1 (build m).1.val =
      fieldEncoderAt (initialRuntimePoint i) (encodeInitialC m).val :=
    congrArg₂ fieldEncoderAt hpoint hv'
  exact congrArg (fun out : WideExact × (Nat × Nat) =>
    (out.1, match charge with
      | .products => out.2.1
      | .additions => out.2.2
      | .inversions => 1)) h

#print axioms preparedEvalSymbol_eq

end AspisE2E.F2Night
