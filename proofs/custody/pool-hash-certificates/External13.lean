import poolhash3cert.Mat13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3
set_option maxRecDepth 4000 in
theorem external_13_lead_3 : aspis_statement.poseidon2.external_linear_lazy input_13 = .ok state_13_00 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    input_13 ⦃ fun out => out = state_13_00 ⦄ := by
    dsimp only [input_13,state_13_00]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_lead_0_3,mat_13_lead_1_3,mat_13_lead_2_3,mat_13_lead_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_lead_3
set_option maxRecDepth 4000 in
theorem external_13_r00_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_00 = .ok state_13_01 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_00 ⦃ fun out => out = state_13_01 ⦄ := by
    dsimp only [mixed_13_00,state_13_01]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r00_0_3,mat_13_r00_1_3,mat_13_r00_2_3,mat_13_r00_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r00_3
set_option maxRecDepth 4000 in
theorem external_13_r01_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_01 = .ok state_13_02 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_01 ⦃ fun out => out = state_13_02 ⦄ := by
    dsimp only [mixed_13_01,state_13_02]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r01_0_3,mat_13_r01_1_3,mat_13_r01_2_3,mat_13_r01_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r01_3
set_option maxRecDepth 4000 in
theorem external_13_r02_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_02 = .ok state_13_03 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_02 ⦃ fun out => out = state_13_03 ⦄ := by
    dsimp only [mixed_13_02,state_13_03]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r02_0_3,mat_13_r02_1_3,mat_13_r02_2_3,mat_13_r02_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r02_3
set_option maxRecDepth 4000 in
theorem external_13_r03_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_03 = .ok state_13_04 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_03 ⦃ fun out => out = state_13_04 ⦄ := by
    dsimp only [mixed_13_03,state_13_04]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r03_0_3,mat_13_r03_1_3,mat_13_r03_2_3,mat_13_r03_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r03_3
set_option maxRecDepth 4000 in
theorem external_13_r18_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_18 = .ok state_13_19 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_18 ⦃ fun out => out = state_13_19 ⦄ := by
    dsimp only [mixed_13_18,state_13_19]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r18_0_3,mat_13_r18_1_3,mat_13_r18_2_3,mat_13_r18_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r18_3
set_option maxRecDepth 4000 in
theorem external_13_r19_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_19 = .ok state_13_20 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_19 ⦃ fun out => out = state_13_20 ⦄ := by
    dsimp only [mixed_13_19,state_13_20]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r19_0_3,mat_13_r19_1_3,mat_13_r19_2_3,mat_13_r19_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r19_3
set_option maxRecDepth 4000 in
theorem external_13_r20_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_20 = .ok state_13_21 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_20 ⦃ fun out => out = state_13_21 ⦄ := by
    dsimp only [mixed_13_20,state_13_21]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r20_0_3,mat_13_r20_1_3,mat_13_r20_2_3,mat_13_r20_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r20_3
set_option maxRecDepth 4000 in
theorem external_13_r21_3 : aspis_statement.poseidon2.external_linear_lazy mixed_13_21 = .ok state_13_22 := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    mixed_13_21 ⦃ fun out => out = state_13_22 ⦄ := by
    dsimp only [mixed_13_21,state_13_22]
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift,bind_ok,mat_13_r21_0_3,mat_13_r21_1_3,mat_13_r21_2_3,mat_13_r21_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.from_val,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms external_13_r21_3
end AspisRefine.PoolHash3.Cert
end
