import AspisPoolHashMat4_1

/-! Symbolic external linear layer, composed from bounded reads, scalar
reducers and canonical writes. -/
set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

@[step] theorem external_linear_spec (state : Array U32 16#usize)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.external_linear_lazy state ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.external_linear_lazy
  step*
  assumption

#print axioms external_linear_spec
end AspisRefine.PoolHash1
end
