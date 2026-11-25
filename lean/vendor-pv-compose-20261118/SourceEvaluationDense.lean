import SourceSparseDense
import SourceMultilinearEvaluation
import SourceStatementValidity

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem value_zero_canonical : ValueCanonical aspis_core.field.QM31.ZERO := by
  simp [ValueCanonical,PVSourcePort.Extension.canonicalQ,PVSourcePort.Extension.canonicalC,
    PVSourcePort.M31.Canonical,PVSourcePort.M31.P,aspis_core.field.QM31.ZERO]

/-- Actual multilinear evaluation as the dense row polynomial, with sparse
support, omitted zeros, bounds and generated coefficient validity discharged. -/
theorem multilinear_evaluate_dense {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (column : Slice K) (point : Array K 10#usize)
    (hsize : Slice.len column = 1024#usize)
    (hcol : ∀ i, i < column.length → ValueCanonical column.val[i]!)
    (hp : ValuePointCanonical point)
    (hZero : D aspis_core.field.QM31.ZERO = 0)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ out, aspis_statement.constraints_v4.multilinear_evaluate_qm31 column point = ok (some out) ∧
      ValueCanonical out ∧ D out = ∑ r ∈ Finset.range 1024,
        D column.val[r]! * binaryEvaluationWeight 10 (nativeBinaryFactor D point) r := by
  have hlength : column.length = 1024 := by
    have h := congrArg UScalar.val hsize
    simpa using h
  obtain ⟨weights,hgen,hbound,hweights,hinner⟩ := sparse_eq_weights_dense_inner_product
    word64 D mulRef point (fun r => D column.val[r]!) hp hZero hOne
  obtain ⟨out,he,hvalid,hD⟩ := multilinear_evaluate_sparse_inner_product word64
    ValueCanonical D addRef mulRef column point weights hsize hgen value_zero_canonical hZero hcol
    (by intro i hi; simpa only [hlength] using hweights i hi) (by simp) (by omega)
  exact ⟨out,he,hvalid,hD.trans hinner⟩

#print axioms value_zero_canonical
#print axioms multilinear_evaluate_dense
end PVSim.SourceGuard
