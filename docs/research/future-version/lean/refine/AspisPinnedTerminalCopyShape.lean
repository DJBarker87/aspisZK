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
#print axioms terminal_copy_residual_shape
end AspisRefine.PinnedArithmetic
