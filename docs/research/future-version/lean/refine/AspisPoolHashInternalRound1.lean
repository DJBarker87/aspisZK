import AspisPoolHashInternalLinear1
import AspisPoolHashConstants1

/-! One internal round over arbitrary canonical state and constant. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

theorem internal_round (c : U32) (state : Array U32 16#usize)
    (cc : Canon c) (hc : CanonicalWords11 state) :
    (do
      let x ← Array.index_usize state 0#usize
      let y ← aspis_core.field.M31.add x c
      let z ← aspis_statement.poseidon2.pow5 y
      let s ← Array.update state 0#usize z
      aspis_statement.poseidon2.internal_linear_lazy s) ⦃ CanonicalWords11 ⦄ := by
  step*

#print axioms internal_round
#print axioms widen_byte_spec
end AspisRefine.PoolHash1
end
