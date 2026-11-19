import poolhash3cert.Data3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3
set_option maxRecDepth 4000 in
theorem internal_02_11_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_11 = .ok state_02_12 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_11 ⦃ fun out => out = state_02_12 ⦄ := by
    dsimp only [mixed_02_11,state_02_12]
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
#print axioms internal_02_11_3
set_option maxRecDepth 4000 in
theorem internal_02_12_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_12 = .ok state_02_13 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_12 ⦃ fun out => out = state_02_13 ⦄ := by
    dsimp only [mixed_02_12,state_02_13]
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
#print axioms internal_02_12_3
set_option maxRecDepth 4000 in
theorem internal_02_13_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_13 = .ok state_02_14 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_13 ⦃ fun out => out = state_02_14 ⦄ := by
    dsimp only [mixed_02_13,state_02_14]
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
#print axioms internal_02_13_3
set_option maxRecDepth 4000 in
theorem internal_02_14_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_14 = .ok state_02_15 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_14 ⦃ fun out => out = state_02_15 ⦄ := by
    dsimp only [mixed_02_14,state_02_15]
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
#print axioms internal_02_14_3
set_option maxRecDepth 4000 in
theorem internal_02_15_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_15 = .ok state_02_16 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_15 ⦃ fun out => out = state_02_16 ⦄ := by
    dsimp only [mixed_02_15,state_02_16]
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
#print axioms internal_02_15_3
set_option maxRecDepth 4000 in
theorem internal_02_16_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_16 = .ok state_02_17 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_16 ⦃ fun out => out = state_02_17 ⦄ := by
    dsimp only [mixed_02_16,state_02_17]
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
#print axioms internal_02_16_3
set_option maxRecDepth 4000 in
theorem internal_02_17_3 : aspis_statement.poseidon2.internal_linear_lazy mixed_02_17 = .ok state_02_18 := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    mixed_02_17 ⦃ fun out => out = state_02_18 ⦄ := by
    dsimp only [mixed_02_17,state_02_18]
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
#print axioms internal_02_17_3
end AspisRefine.PoolHash3.Cert
end
