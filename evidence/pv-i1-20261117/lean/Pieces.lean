import ArrayBounds
import FieldBounds
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem rem_p_spec (x p : U64) (hp : p.val = 2147483647) :
    x % p ⦃ y => CanonM (UScalar.cast .U32 y) ⦄ := by
  apply spec_mono (UScalar.rem_spec x (y := p) (by omega))
  intro y hy
  apply narrow_canonical
  change y.val = x.val % p.val at hy
  rw [hy, hp]
  exact Nat.mod_lt _ (by omega)

theorem poseidon_add_spec (a b : U32) :
    aspis_r0_poseidon_copy.m31_add a b ⦃ CanonM ⦄ := by
  simp only [aspis_r0_poseidon_copy.m31_add, lift, bind_ok]
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro z hz
  exact (spec_ok _).mpr hz

theorem poseidon_mul_spec (a b : U32) :
    aspis_r0_poseidon_copy.m31_mul a b ⦃ CanonM ⦄ := by
  simp only [aspis_r0_poseidon_copy.m31_mul, lift, bind_ok]
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro z hz
  exact (spec_ok _).mpr hz

theorem pow5_spec (x : U32) : aspis_r0_poseidon_copy.pow5 x ⦃ CanonM ⦄ := by
  unfold aspis_r0_poseidon_copy.pow5
  apply spec_bind (poseidon_mul_spec x x)
  intro a _
  apply spec_bind (poseidon_mul_spec a a)
  intro b _
  exact poseidon_mul_spec b x

theorem bool_conversion_bound (b : Bool) :
    (core.convert.num.FromU32Bool.from b).val ≤ 1 := by
  cases b <;> simp [core.convert.num.FromU32Bool.from]

theorem masked32_bound (x : U32) : (x &&& 1#u32).val ≤ 1 := by
  rw [UScalar.val_and]
  exact Nat.and_le_right

theorem masked64_canonical (x : U64) : CanonM (UScalar.cast .U32 (x &&& 1#u64)) := by
  apply narrow_canonical
  have h : (x &&& 1#u64).val ≤ 1 := by
    rw [UScalar.val_and]
    exact Nat.and_le_right
  omega

theorem mat4_spec (a b c d : U32) :
    aspis_r0_poseidon_copy.mat4 a b c d ⦃ CanonArray ⦄ := by
  simp only [aspis_r0_poseidon_copy.mat4, lift, bind_ok]
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro x hx
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro y hy
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro z hz
  apply spec_bind (rem_p_spec _ _ (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]))
  intro t ht
  simp only [lift, bind_ok, spec_ok, CanonArray, Array.make_val, List.mem_cons,
    List.not_mem_nil, or_false]
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

#print axioms poseidon_add_spec
#print axioms poseidon_mul_spec
#print axioms pow5_spec
#print axioms bool_conversion_bound
#print axioms masked32_bound
#print axioms masked64_canonical
#print axioms mat4_spec
end I1
