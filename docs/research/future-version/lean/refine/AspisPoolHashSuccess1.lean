import AspisPoolHashPermutation1
import AspisPoolHashWideMat41
import AspisPoolHashWideExternal1
import AspisPoolHashWideInternal1

/-! Explicit successful Result interfaces for consumers. The implementation
lemmas use total-correctness triples, converted here to success equations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

theorem add_success (x y : U32) (hx : Canon x) (hy : Canon y) :
    ∃ out, aspis_core.field.M31.add x y = .ok out ∧ Canon out :=
  spec_result (add_spec x y hx hy)

theorem mul_success (x y : U32) (hx : Canon x) (hy : Canon y) :
    ∃ out, aspis_core.field.M31.mul x y = .ok out ∧ Canon out :=
  spec_result (mul_spec x y hx hy)

/-- The Rust helper's named input bound is explicit; totality of the emitted
reducer was proved on the larger full-U64 domain. -/
theorem reduce_u62_success (x : U64) (_hx : x.val < 2^62) :
    ∃ out, aspis_core.field.M31.reduce_u62 x = .ok out ∧ Canon out :=
  spec_result (reduce_spec x)

theorem pow5_success (x : U32) (hx : Canon x) :
    ∃ out, aspis_statement.poseidon2.pow5 x = .ok out ∧ Canon out :=
  spec_result (pow5_spec x hx)

theorem external_round_success (constants state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state) :
    ∃ out, (do
      let s ← aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        { start := 0#usize, «end» := 16#usize } state constants
      aspis_statement.poseidon2.external_linear_lazy s) = .ok out ∧
      CanonicalWords11 out :=
  spec_result (external_round constants state cc hc)

theorem internal_round_success (c : U32) (state : State)
    (cc : Canon c) (hc : CanonicalWords11 state) :
    ∃ out, (do
      let x ← Array.index_usize state 0#usize
      let y ← aspis_core.field.M31.add x c
      let z ← aspis_statement.poseidon2.pow5 y
      let s ← Array.update state 0#usize z
      aspis_statement.poseidon2.internal_linear_lazy s) = .ok out ∧
      CanonicalWords11 out :=
  spec_result (internal_round c state cc hc)

#print axioms add_success
#print axioms mul_success
#print axioms reduce_u62_success
#print axioms pow5_success
#print axioms external_round_success
#print axioms internal_round_success
#print axioms permutation_success
#print axioms zero_state_success
#print axioms Wide.mat4_no_wrap
#print axioms Wide.external_no_wrap
#print axioms Wide.internal_no_wrap
end AspisRefine.PoolHash1
end
