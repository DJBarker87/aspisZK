import AspisPoolHashArithmeticCells3
/-! One bounded straight-line linear helper certificate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
attribute [local step] reduce_exact3 Array.update_spec Array.index_usize_spec
@[local step] theorem linear_put_exact3 (state : Array U32 16#usize) (i : Usize) (x : U32)
    (bound : i.val < 16) : Array.update state i x ⦃ fun out => out = Aeneas.Std.Array.set state i x ⦄ :=
  Array.update_spec state i x (by simpa using bound)
set_option maxRecDepth 4000 in
 theorem linear_first3 : aspis_statement.poseidon2.external_linear_lazy
  (Array.make 16#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1095962629#u32]) = .ok (Array.make 16#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,44441611#u32,44441611#u32,133324833#u32,88883222#u32]) := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    (Array.make 16#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1095962629#u32]) ⦃ fun out => out = (Array.make 16#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,44441611#u32,44441611#u32,133324833#u32,88883222#u32]) ⦄ := by
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,mat4_zero3,mat4_first3,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms linear_first3
end AspisRefine.PoolHash3
end
