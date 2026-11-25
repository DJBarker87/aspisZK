import ReturnTools
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Reduction by P, independent of the provenance of the full-width input. -/
theorem rem_p_bound (x p y : U64) (hp : p.val = 2147483647)
    (h : x % p = ok y) : y.val < 2147483647 := by
  have hs := UScalar.rem_spec x (y := p) (by omega)
  rw [h] at hs
  have he := (spec_ok _).mp hs
  change y.val = x.val % p.val at he
  rw [he, hp]
  exact Nat.mod_lt _ (by omega)

theorem narrow_canonical (x : U64) (hx : x.val < 2147483647) :
    CanonM (UScalar.cast .U32 x) := by
  unfold CanonM
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by change x.val < 4294967296; omega)]
  exact hx

theorem poseidon_add_canonical (a b z : U32)
    (h : aspis_r0_poseidon_copy.m31_add a b = ok z) : CanonM z := by
  simp only [aspis_r0_poseidon_copy.m31_add, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  have hb := rem_p_bound _ _ r (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]) hr
  have he := Result.ok_injective h
  rw [← he]
  exact narrow_canonical r hb

theorem poseidon_mul_canonical (a b z : U32)
    (h : aspis_r0_poseidon_copy.m31_mul a b = ok z) : CanonM z := by
  simp only [aspis_r0_poseidon_copy.m31_mul, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  have hb := rem_p_bound _ _ r (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]) hr
  have he := Result.ok_injective h
  rw [← he]
  exact narrow_canonical r hb

theorem pow5_canonical (x z : U32)
    (h : aspis_r0_poseidon_copy.pow5 x = ok z) : CanonM z := by
  unfold aspis_r0_poseidon_copy.pow5 at h
  obtain ⟨a, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  exact poseidon_mul_canonical b x z h

/-- A raw U32 constructor does not reduce; retain the exact input bound. -/
theorem constructor_canonical (x z : U32) (hx : CanonM x)
    (h : aspis_core.field.M31.constructor x = ok z) : CanonM z := by
  have he := Result.ok_injective h
  rw [← he]
  exact hx

theorem bool_word_canonical (b : Bool) : CanonM (if b then 1#u32 else 0#u32) := by
  cases b <;> simp [CanonM]

#print axioms rem_p_bound
#print axioms narrow_canonical
#print axioms poseidon_add_canonical
#print axioms poseidon_mul_canonical
#print axioms pow5_canonical
#print axioms constructor_canonical
#print axioms bool_word_canonical
end I1
