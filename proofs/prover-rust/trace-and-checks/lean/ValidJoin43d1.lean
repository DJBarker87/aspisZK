import TraceValidityP
import ValidJoin43c
noncomputable section
namespace I3
open Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Weight-sensitive residual identity for the model's helper row. -/
theorem model_helper_row_residual43 {F : Type} [Field F]
    (row : R0P.CopyRowExtension F) (chi : F)
    (hp : ∀ k, row.producerWeights k ≠ 0 → chi ≠ row.producerValues k)
    (hc : ∀ k, row.consumerWeights k ≠ 0 → chi ≠ row.consumerValues k) :
    I3Pole35.residual chi (row.producerValues 0) (row.producerValues 1)
      (row.consumerValues 0) (row.consumerValues 1)
      (row.producerWeights 0) (row.producerWeights 1)
      (row.consumerWeights 0) (row.consumerWeights 1)
      (PTOP.TraceValidityP.helperRowR row chi) = 0 := by
  have h := residual_zero_clear43 chi (row.producerValues 0) (row.producerValues 1)
      (row.consumerValues 0) (row.consumerValues 1)
      (row.producerWeights 0) (row.producerWeights 1)
      (row.consumerWeights 0) (row.consumerWeights 1) (hp 0) (hp 1) (hc 0) (hc 1)
  simpa only [PTOP.TraceValidityP.helperRowR, PTOP.TraceValidityP.helperTermR,
    helperTerm43, zero_add] using h

#print axioms model_helper_row_residual43
end I3
