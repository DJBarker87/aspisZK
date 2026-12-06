import poolhash3cert.Data3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3
set_option maxRecDepth 4000 in
theorem internal_11_04_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_04 = .ok state_11_05 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_04 ⦃ fun out => out = state_11_05 ⦄ := by
    dsimp only [mixed_11_04,state_11_05]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_04_3
set_option maxRecDepth 4000 in
theorem internal_11_05_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_05 = .ok state_11_06 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_05 ⦃ fun out => out = state_11_06 ⦄ := by
    dsimp only [mixed_11_05,state_11_06]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_05_3
set_option maxRecDepth 4000 in
theorem internal_11_06_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_06 = .ok state_11_07 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_06 ⦃ fun out => out = state_11_07 ⦄ := by
    dsimp only [mixed_11_06,state_11_07]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_06_3
set_option maxRecDepth 4000 in
theorem internal_11_07_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_07 = .ok state_11_08 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_07 ⦃ fun out => out = state_11_08 ⦄ := by
    dsimp only [mixed_11_07,state_11_08]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_07_3
set_option maxRecDepth 4000 in
theorem internal_11_08_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_08 = .ok state_11_09 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_08 ⦃ fun out => out = state_11_09 ⦄ := by
    dsimp only [mixed_11_08,state_11_09]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_08_3
set_option maxRecDepth 4000 in
theorem internal_11_09_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_09 = .ok state_11_10 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_09 ⦃ fun out => out = state_11_10 ⦄ := by
    dsimp only [mixed_11_09,state_11_10]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_09_3
set_option maxRecDepth 4000 in
theorem internal_11_10_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_11_10 = .ok state_11_11 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_11_10 ⦃ fun out => out = state_11_11 ⦄ := by
    dsimp only [mixed_11_10,state_11_11]
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,modWord3,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms internal_11_10_3
end AspisRefine.PoolHash3.Cert
end
