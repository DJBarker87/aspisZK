import poolhash3cert.Data3

/-! A performance probe for one bounded straight-line arithmetic cell.
No permutation or tree loop is unfolded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.PoolHash3.Cert

set_option maxRecDepth 4000 in
theorem internal_kernel_probe3 :
    aspis_statement.poseidon2.internal_linear_lazy mixed_00_04 = .ok state_00_05 := by
  unfold aspis_statement.poseidon2.internal_linear_lazy aspis_statement.poseidon2.INTERNAL_SHIFTS aspis_core.field.P
  with_unfolding_all rfl

#print axioms internal_kernel_probe3
end AspisRefine.PoolHash3
end
