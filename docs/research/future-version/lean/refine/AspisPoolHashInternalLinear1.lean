import AspisPoolHashField1

/-! Symbolic internal linear layer; each reduction is abstracted before the
next array write. -/
set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

@[step] theorem internal_linear_spec (state : Array U32 16#usize)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.internal_linear_lazy state ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.internal_linear_lazy
  step*

#print axioms internal_linear_spec
end AspisRefine.PoolHash1
end
