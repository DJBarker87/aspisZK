import SourceMultilinearFold

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Top-level source evaluator to its sparse inner product. This is a V1
prerequisite, not an assertion that generated sparse weights are raw weights. -/
theorem multilinear_evaluate_sparse_inner_product {Q : Type} [Semiring Q]
    (word64 : PlatformWord64) (valid : K → Prop) (D : K → Q)
    (addRef : QM31AddRefinement valid D) (mulRef : QM31MulRefinement valid D)
    (column : Slice K) (point : Array K 10#usize)
    (weights : alloc.vec.Vec (Usize × K))
    (hsize : Slice.len column = 1024#usize)
    (hgenerate : aspis_statement.constraints_v4.sparse_eq_weights point = ok weights)
    (hzero : valid aspis_core.field.QM31.ZERO)
    (dzero : D aspis_core.field.QM31.ZERO = 0)
    (hcol : ∀ r, r < column.length → valid column.val[r]!)
    (hweights : ∀ i, i < weights.length →
      weights.val[i]!.1.val < column.length ∧ valid weights.val[i]!.2)
    (hlen : (alloc.vec.Vec.len weights).val = weights.length)
    (hbound : weights.length < 2^64) :
    ∃ out, aspis_statement.constraints_v4.multilinear_evaluate_qm31 column point =
      ok (some out) ∧ valid out ∧
      D out = ∑ i ∈ Finset.range weights.length,
        D weights.val[i]!.2 * D column.val[weights.val[i]!.1.val]! := by
  obtain ⟨out,he,hvalid,hout⟩ := multilinear_loop_inner_product word64 valid D
    addRef mulRef column weights aspis_core.field.QM31.ZERO hzero hcol hweights hlen hbound
  have hrows : aspis_statement.trace_v4.TRACE_ROWS = ok 1024#usize := by
    unfold aspis_statement.trace_v4.TRACE_ROWS
    change UScalar.shiftLeft_IScalar (1#usize) (10#i32) = ok 1024#usize
    simp [UScalar.shiftLeft_IScalar,UScalar.shiftLeft,UScalarTy.numBits,word64]
    apply UScalar.eq_of_val_eq
    simp [UScalar.val,BitVec.toNat_shiftLeft,word64]
  refine ⟨out,?_,hvalid,?_⟩
  · simp [aspis_statement.constraints_v4.multilinear_evaluate_qm31,hrows,hsize,hgenerate,he]
  · simpa only [dzero,zero_add] using hout

#print axioms multilinear_evaluate_sparse_inner_product
end PVSim.SourceGuard
