import AspisQM31MulRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- One exact factor of the model's eqValue product. -/
theorem equality_factor_refines (a b : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b) :
    ∃ z, equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call () (a,b) =
        .ok z ∧ CanonQM31 z ∧
      absQM31 z = 1 - absQM31 a - absQM31 b + absQM31 a * absQM31 b +
        absQM31 a * absQM31 b := by
  obtain ⟨ab, hab, cab, eab⟩ := qm31_mul_refines a b ha hb
  obtain ⟨q, hq, cq, eq⟩ := qm31_sub_refines aspis_core.field.QM31.ONE a qm31_one_canon ha
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_sub_refines q b cq hb
  obtain ⟨q2, hq2, cq2, eq2⟩ := qm31_add_refines q1 ab cq1 cab
  obtain ⟨z, hz, cz, ez⟩ := qm31_add_refines q2 ab cq2 cab
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call,
      hab, hq, hq1, hq2, hz, bind_ok, Aeneas.Std.uncurry]
  · rw [ez, eq2, eq1, eq, eab, absQM31_one]

#print axioms equality_factor_refines
end AspisRefine.Semantic
