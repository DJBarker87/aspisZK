import AspisPoolHashMatExact3

/-! Exact scalar returns for the two S-box operations; no permutation or
codec is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1

theorem mod_word_canonical3 (n : Nat) : Canon (modWord3 n) := by
  simp only [Canon,modWord3,UScalar.ofNatCore_val_eq]
  exact Nat.mod_lt _ (by decide)

theorem add_returns3 (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.add x y = .ok (modWord3 (x.val+y.val)) := by
  obtain ⟨z,he,_,hv⟩ := spec_result (add_exact3 x y hx hy)
  have ze : z = modWord3 (x.val+y.val) := by
    apply UScalar.eq_of_val_eq
    simpa only [modWord3,UScalar.ofNatCore_val_eq] using hv
  simpa only [ze] using he

def pow5Word3 (x : U32) : U32 :=
  modWord3 ((((x.val*x.val)%2147483647 * ((x.val*x.val)%2147483647))%2147483647)*x.val)

theorem pow5_returns3 (x : U32) (hx : Canon x) :
    aspis_statement.poseidon2.pow5 x = .ok (pow5Word3 x) := by
  obtain ⟨z,he,_,hv⟩ := spec_result (pow5_exact3 x hx)
  have ze : z = pow5Word3 x := by
    apply UScalar.eq_of_val_eq
    simpa only [pow5Word3,modWord3,UScalar.ofNatCore_val_eq] using hv
  simpa only [ze] using he

#print axioms mod_word_canonical3
#print axioms add_returns3
#print axioms pow5_returns3
end AspisRefine.PoolHash3
end
