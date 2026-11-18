import AspisPoolHashArithmetic3

/-! A bounded scalar-matrix certificate used in the empty-chain proof.
Only a four-word straight-line helper is checked here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
attribute [local step] reduce_exact3

theorem mat4_zero3 :
    aspis_statement.poseidon2.mat4_lazy_values (0#u32) (0#u32) (0#u32) (0#u32) = .ok (Array.make 4#usize [0#u32,0#u32,0#u32,0#u32]) := by
  have hs : aspis_statement.poseidon2.mat4_lazy_values (0#u32) (0#u32) (0#u32) (0#u32)
      ⦃ fun out => out = Array.make 4#usize [0#u32,0#u32,0#u32,0#u32] ⦄ := by
    unfold aspis_statement.poseidon2.mat4_lazy_values
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.make_val]
    all_goals simp only [List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms mat4_zero3
theorem mat4_first3 :
    aspis_statement.poseidon2.mat4_lazy_values (0#u32) (0#u32) (0#u32) (1095962629#u32) = .ok (Array.make 4#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32]) := by
  have hs : aspis_statement.poseidon2.mat4_lazy_values (0#u32) (0#u32) (0#u32) (1095962629#u32)
      ⦃ fun out => out = Array.make 4#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32] ⦄ := by
    unfold aspis_statement.poseidon2.mat4_lazy_values
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.make_val]
    all_goals simp only [List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms mat4_first3
end AspisRefine.PoolHash3
end
