import SourceRow
import R2LCompileShape

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The existing five-digit loop supplier uses exactly the same mathematical
permutation as the static coefficient chart. The index remains symbolic. -/
theorem row_permutation_model (n : Nat) :
    PVSim.SourceGuard.rowPerm n = PTOP.TraceLinkP.s2Row n := by
  unfold PTOP.TraceLinkP.s2Row PVSim.SourceGuard.rowPerm
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,pow_zero,pow_one,
    Nat.reducePow,Nat.reduceAdd,Nat.div_one,Nat.mul_one,Fin.sum_univ_zero,Nat.add_zero]
  omega

/-- The exact emitted S2 source row at EVERY machine index. Only the target
platform row is retained by SourceRow.source_row; its loop invariant, range
steps, shift/cast bounds and five-entry table attachment are already compiled. -/
theorem coefficient_s2_spec (platform : I1.PlatformWord64) (j : Usize) :
    ∃ r, transport.Variant.row transport.Variant.S2 j = ok r ∧
      r.val = PTOP.TraceLinkP.s2Row j.val := by
  obtain ⟨r,hr,hv⟩ := PVSim.SourceGuard.source_row platform j
  exact ⟨r,hr,hv.trans (row_permutation_model j.val)⟩

/-- Pointwise binding of the selected source coefficient order to the
candidate publicTemplate order, without evaluating a 1024-entry array. -/
theorem coefficient_s2_binding (platform : I1.PlatformWord64) (j : Usize)
    (hj : j.val < 1024) :
    ∃ r, transport.Variant.row transport.Variant.S2 j = ok r ∧
      r.val = (PTOP.TracePhysP.physEquiv.symm
        (PTOP.TracePhysP.coefficientChart ⟨j.val,hj⟩)).val := by
  obtain ⟨r,hr,hv⟩ := coefficient_s2_spec platform j
  refine ⟨r,hr,?_⟩
  rw [PTOP.TracePhysP.coefficient_chart]
  exact hv

#print axioms row_permutation_model
#print axioms coefficient_s2_spec
#print axioms coefficient_s2_binding
end PTOP.R2L.Compile
