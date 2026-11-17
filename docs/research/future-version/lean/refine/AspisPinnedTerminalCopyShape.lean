import AspisPinnedTerminalParts

/-! Preserve the copy-residual function boundary while its concrete row is
large. Only this symbolic lemma unfolds the residual's four-slot vector. -/
set_option autoImplicit false
namespace AspisRefine.PinnedArithmetic

theorem terminal_copy_residual_shape {K : Type} [Field K]
    (row : R0P.CopyRowExtension K) (helper chi : K) :
    R0P.copyResidual row helper chi =
      ((chi - row.producerValues 0) * (chi - row.producerValues 1)) *
        (helper * ((chi - row.consumerValues 0) * (chi - row.consumerValues 1)) +
          (row.consumerWeights 0 * (chi - row.consumerValues 1) +
            row.consumerWeights 1 * (chi - row.consumerValues 0))) -
      ((chi - row.consumerValues 0) * (chi - row.consumerValues 1)) *
        (row.producerWeights 0 * (chi - row.producerValues 1) +
          row.producerWeights 1 * (chi - row.producerValues 0)) := by
  rfl
/-- Name the unchanged model's copy accumulator before projecting fields. -/
def terminal_copy_row_of {K : Type} [Field K] (openings : Fin 16 → K)
    (selectors : R0P.CopySelectors K) (lambda : K) (appendIndex : Nat)
    (variant : R0P.Variant) : R0P.CopyRowExtension K :=
  let patterns := R0P.copyPatternValuesLiteral openings lambda
  let initial : R0P.CopyRowExtension K := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  R0P.copyLinks.foldl (fun row link =>
    let weight := R0P.copyLinkWeight link appendIndex variant
    let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
      link.producer link.tag weight patterns selectors
    let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
      link.consumer link.tag weight patterns selectors
    ⟨producer.1,producer.2,consumer.1,consumer.2⟩) initial

theorem terminal_copy_evaluate_shape {K : Type} [Field K]
    (openings : Fin 16 → K) (helper : K) (selectors : R0P.CopySelectors K)
    (lambda chi : K) (appendIndex : Nat) (variant : R0P.Variant) :
    (R0P.copyEvaluateWithSelectors openings helper selectors lambda chi appendIndex variant).1 =
      R0P.copyActiveLiteral selectors *
        R0P.copyResidual (terminal_copy_row_of openings selectors lambda appendIndex variant) helper chi := by
  rfl
#print axioms terminal_copy_evaluate_shape
#print axioms terminal_copy_residual_shape
end AspisRefine.PinnedArithmetic
