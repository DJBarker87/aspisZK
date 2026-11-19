import poolhash3cert.Data3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
abbrev progress_07_00_00 := progress3 state_07_00 mixed_07_00 0
abbrev progress_07_00_01 := progress3 state_07_00 mixed_07_00 1
abbrev progress_07_00_02 := progress3 state_07_00 mixed_07_00 2
abbrev progress_07_00_03 := progress3 state_07_00 mixed_07_00 3
abbrev progress_07_00_04 := progress3 state_07_00 mixed_07_00 4
abbrev progress_07_00_05 := progress3 state_07_00 mixed_07_00 5
abbrev progress_07_00_06 := progress3 state_07_00 mixed_07_00 6
abbrev progress_07_00_07 := progress3 state_07_00 mixed_07_00 7
abbrev progress_07_00_08 := progress3 state_07_00 mixed_07_00 8
abbrev progress_07_00_09 := progress3 state_07_00 mixed_07_00 9
abbrev progress_07_00_10 := progress3 state_07_00 mixed_07_00 10
abbrev progress_07_00_11 := progress3 state_07_00 mixed_07_00 11
abbrev progress_07_00_12 := progress3 state_07_00 mixed_07_00 12
abbrev progress_07_00_13 := progress3 state_07_00 mixed_07_00 13
abbrev progress_07_00_14 := progress3 state_07_00 mixed_07_00 14
abbrev progress_07_00_15 := progress3 state_07_00 mixed_07_00 15
abbrev progress_07_00_16 := progress3 state_07_00 mixed_07_00 16
theorem sbox_body_07_00_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_00_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_00_01)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_00_3
theorem sbox_body_07_00_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_00_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_00_02)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_01_3
theorem sbox_body_07_00_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_00_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_00_03)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_02_3
theorem sbox_body_07_00_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_00_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_00_04)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_03_3
theorem sbox_body_07_00_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_00_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_00_05)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_04_3
theorem sbox_body_07_00_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_00_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_00_06)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_05_3
theorem sbox_body_07_00_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_00_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_00_07)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_06_3
theorem sbox_body_07_00_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_00_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_00_08)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_07_3
theorem sbox_body_07_00_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_00_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_00_09)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_08_3
theorem sbox_body_07_00_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_00_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_00_10)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_09_3
theorem sbox_body_07_00_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_00_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_00_11)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_10_3
theorem sbox_body_07_00_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_00_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_00_12)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_11_3
theorem sbox_body_07_00_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_00_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_00_13)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_12_3
theorem sbox_body_07_00_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_00_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_00_14)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_13_3
theorem sbox_body_07_00_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_00_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_00_15)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_14_3
theorem sbox_body_07_00_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_00 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_00_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_00_16)) := by
  convert sbox_body3 initial_constant_00 progress_07_00_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_00_15_3
theorem sbox_loop_07_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_00 initial_constant_00 = .ok mixed_07_00 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_00_00 initial_constant_00 = .ok progress_07_00_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_00_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_00_3
abbrev progress_07_01_00 := progress3 state_07_01 mixed_07_01 0
abbrev progress_07_01_01 := progress3 state_07_01 mixed_07_01 1
abbrev progress_07_01_02 := progress3 state_07_01 mixed_07_01 2
abbrev progress_07_01_03 := progress3 state_07_01 mixed_07_01 3
abbrev progress_07_01_04 := progress3 state_07_01 mixed_07_01 4
abbrev progress_07_01_05 := progress3 state_07_01 mixed_07_01 5
abbrev progress_07_01_06 := progress3 state_07_01 mixed_07_01 6
abbrev progress_07_01_07 := progress3 state_07_01 mixed_07_01 7
abbrev progress_07_01_08 := progress3 state_07_01 mixed_07_01 8
abbrev progress_07_01_09 := progress3 state_07_01 mixed_07_01 9
abbrev progress_07_01_10 := progress3 state_07_01 mixed_07_01 10
abbrev progress_07_01_11 := progress3 state_07_01 mixed_07_01 11
abbrev progress_07_01_12 := progress3 state_07_01 mixed_07_01 12
abbrev progress_07_01_13 := progress3 state_07_01 mixed_07_01 13
abbrev progress_07_01_14 := progress3 state_07_01 mixed_07_01 14
abbrev progress_07_01_15 := progress3 state_07_01 mixed_07_01 15
abbrev progress_07_01_16 := progress3 state_07_01 mixed_07_01 16
theorem sbox_body_07_01_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_01_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_01_01)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_00_3
theorem sbox_body_07_01_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_01_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_01_02)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_01_3
theorem sbox_body_07_01_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_01_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_01_03)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_02_3
theorem sbox_body_07_01_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_01_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_01_04)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_03_3
theorem sbox_body_07_01_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_01_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_01_05)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_04_3
theorem sbox_body_07_01_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_01_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_01_06)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_05_3
theorem sbox_body_07_01_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_01_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_01_07)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_06_3
theorem sbox_body_07_01_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_01_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_01_08)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_07_3
theorem sbox_body_07_01_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_01_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_01_09)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_08_3
theorem sbox_body_07_01_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_01_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_01_10)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_09_3
theorem sbox_body_07_01_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_01_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_01_11)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_10_3
theorem sbox_body_07_01_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_01_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_01_12)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_11_3
theorem sbox_body_07_01_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_01_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_01_13)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_12_3
theorem sbox_body_07_01_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_01_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_01_14)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_13_3
theorem sbox_body_07_01_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_01_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_01_15)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_14_3
theorem sbox_body_07_01_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_01 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_01_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_01_16)) := by
  convert sbox_body3 initial_constant_01 progress_07_01_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_01_15_3
theorem sbox_loop_07_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_01 initial_constant_01 = .ok mixed_07_01 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_01_00 initial_constant_01 = .ok progress_07_01_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_01_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_01_3
abbrev progress_07_02_00 := progress3 state_07_02 mixed_07_02 0
abbrev progress_07_02_01 := progress3 state_07_02 mixed_07_02 1
abbrev progress_07_02_02 := progress3 state_07_02 mixed_07_02 2
abbrev progress_07_02_03 := progress3 state_07_02 mixed_07_02 3
abbrev progress_07_02_04 := progress3 state_07_02 mixed_07_02 4
abbrev progress_07_02_05 := progress3 state_07_02 mixed_07_02 5
abbrev progress_07_02_06 := progress3 state_07_02 mixed_07_02 6
abbrev progress_07_02_07 := progress3 state_07_02 mixed_07_02 7
abbrev progress_07_02_08 := progress3 state_07_02 mixed_07_02 8
abbrev progress_07_02_09 := progress3 state_07_02 mixed_07_02 9
abbrev progress_07_02_10 := progress3 state_07_02 mixed_07_02 10
abbrev progress_07_02_11 := progress3 state_07_02 mixed_07_02 11
abbrev progress_07_02_12 := progress3 state_07_02 mixed_07_02 12
abbrev progress_07_02_13 := progress3 state_07_02 mixed_07_02 13
abbrev progress_07_02_14 := progress3 state_07_02 mixed_07_02 14
abbrev progress_07_02_15 := progress3 state_07_02 mixed_07_02 15
abbrev progress_07_02_16 := progress3 state_07_02 mixed_07_02 16
theorem sbox_body_07_02_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_02_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_02_01)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_00_3
theorem sbox_body_07_02_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_02_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_02_02)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_01_3
theorem sbox_body_07_02_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_02_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_02_03)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_02_3
theorem sbox_body_07_02_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_02_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_02_04)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_03_3
theorem sbox_body_07_02_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_02_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_02_05)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_04_3
theorem sbox_body_07_02_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_02_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_02_06)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_05_3
theorem sbox_body_07_02_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_02_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_02_07)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_06_3
theorem sbox_body_07_02_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_02_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_02_08)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_07_3
theorem sbox_body_07_02_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_02_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_02_09)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_08_3
theorem sbox_body_07_02_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_02_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_02_10)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_09_3
theorem sbox_body_07_02_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_02_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_02_11)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_10_3
theorem sbox_body_07_02_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_02_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_02_12)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_11_3
theorem sbox_body_07_02_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_02_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_02_13)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_12_3
theorem sbox_body_07_02_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_02_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_02_14)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_13_3
theorem sbox_body_07_02_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_02_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_02_15)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_14_3
theorem sbox_body_07_02_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_02 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_02_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_02_16)) := by
  convert sbox_body3 initial_constant_02 progress_07_02_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_02_15_3
theorem sbox_loop_07_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_02 initial_constant_02 = .ok mixed_07_02 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_02_00 initial_constant_02 = .ok progress_07_02_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_02_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_02_3
abbrev progress_07_03_00 := progress3 state_07_03 mixed_07_03 0
abbrev progress_07_03_01 := progress3 state_07_03 mixed_07_03 1
abbrev progress_07_03_02 := progress3 state_07_03 mixed_07_03 2
abbrev progress_07_03_03 := progress3 state_07_03 mixed_07_03 3
abbrev progress_07_03_04 := progress3 state_07_03 mixed_07_03 4
abbrev progress_07_03_05 := progress3 state_07_03 mixed_07_03 5
abbrev progress_07_03_06 := progress3 state_07_03 mixed_07_03 6
abbrev progress_07_03_07 := progress3 state_07_03 mixed_07_03 7
abbrev progress_07_03_08 := progress3 state_07_03 mixed_07_03 8
abbrev progress_07_03_09 := progress3 state_07_03 mixed_07_03 9
abbrev progress_07_03_10 := progress3 state_07_03 mixed_07_03 10
abbrev progress_07_03_11 := progress3 state_07_03 mixed_07_03 11
abbrev progress_07_03_12 := progress3 state_07_03 mixed_07_03 12
abbrev progress_07_03_13 := progress3 state_07_03 mixed_07_03 13
abbrev progress_07_03_14 := progress3 state_07_03 mixed_07_03 14
abbrev progress_07_03_15 := progress3 state_07_03 mixed_07_03 15
abbrev progress_07_03_16 := progress3 state_07_03 mixed_07_03 16
theorem sbox_body_07_03_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_03_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_03_01)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_00_3
theorem sbox_body_07_03_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_03_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_03_02)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_01_3
theorem sbox_body_07_03_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_03_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_03_03)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_02_3
theorem sbox_body_07_03_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_03_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_03_04)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_03_3
theorem sbox_body_07_03_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_03_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_03_05)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_04_3
theorem sbox_body_07_03_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_03_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_03_06)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_05_3
theorem sbox_body_07_03_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_03_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_03_07)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_06_3
theorem sbox_body_07_03_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_03_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_03_08)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_07_3
theorem sbox_body_07_03_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_03_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_03_09)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_08_3
theorem sbox_body_07_03_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_03_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_03_10)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_09_3
theorem sbox_body_07_03_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_03_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_03_11)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_10_3
theorem sbox_body_07_03_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_03_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_03_12)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_11_3
theorem sbox_body_07_03_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_03_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_03_13)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_12_3
theorem sbox_body_07_03_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_03_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_03_14)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_13_3
theorem sbox_body_07_03_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_03_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_03_15)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_14_3
theorem sbox_body_07_03_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body initial_constant_03 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_03_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_03_16)) := by
  convert sbox_body3 initial_constant_03 progress_07_03_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_03_15_3
theorem sbox_loop_07_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_03 initial_constant_03 = .ok mixed_07_03 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_03_00 initial_constant_03 = .ok progress_07_03_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_03_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_03_3
abbrev progress_07_18_00 := progress3 state_07_18 mixed_07_18 0
abbrev progress_07_18_01 := progress3 state_07_18 mixed_07_18 1
abbrev progress_07_18_02 := progress3 state_07_18 mixed_07_18 2
abbrev progress_07_18_03 := progress3 state_07_18 mixed_07_18 3
abbrev progress_07_18_04 := progress3 state_07_18 mixed_07_18 4
abbrev progress_07_18_05 := progress3 state_07_18 mixed_07_18 5
abbrev progress_07_18_06 := progress3 state_07_18 mixed_07_18 6
abbrev progress_07_18_07 := progress3 state_07_18 mixed_07_18 7
abbrev progress_07_18_08 := progress3 state_07_18 mixed_07_18 8
abbrev progress_07_18_09 := progress3 state_07_18 mixed_07_18 9
abbrev progress_07_18_10 := progress3 state_07_18 mixed_07_18 10
abbrev progress_07_18_11 := progress3 state_07_18 mixed_07_18 11
abbrev progress_07_18_12 := progress3 state_07_18 mixed_07_18 12
abbrev progress_07_18_13 := progress3 state_07_18 mixed_07_18 13
abbrev progress_07_18_14 := progress3 state_07_18 mixed_07_18 14
abbrev progress_07_18_15 := progress3 state_07_18 mixed_07_18 15
abbrev progress_07_18_16 := progress3 state_07_18 mixed_07_18 16
theorem sbox_body_07_18_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_18_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_18_01)) := by
  convert sbox_body3 final_constant_00 progress_07_18_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_00_3
theorem sbox_body_07_18_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_18_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_18_02)) := by
  convert sbox_body3 final_constant_00 progress_07_18_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_01_3
theorem sbox_body_07_18_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_18_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_18_03)) := by
  convert sbox_body3 final_constant_00 progress_07_18_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_02_3
theorem sbox_body_07_18_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_18_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_18_04)) := by
  convert sbox_body3 final_constant_00 progress_07_18_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_03_3
theorem sbox_body_07_18_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_18_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_18_05)) := by
  convert sbox_body3 final_constant_00 progress_07_18_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_04_3
theorem sbox_body_07_18_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_18_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_18_06)) := by
  convert sbox_body3 final_constant_00 progress_07_18_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_05_3
theorem sbox_body_07_18_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_18_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_18_07)) := by
  convert sbox_body3 final_constant_00 progress_07_18_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_06_3
theorem sbox_body_07_18_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_18_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_18_08)) := by
  convert sbox_body3 final_constant_00 progress_07_18_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_07_3
theorem sbox_body_07_18_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_18_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_18_09)) := by
  convert sbox_body3 final_constant_00 progress_07_18_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_08_3
theorem sbox_body_07_18_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_18_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_18_10)) := by
  convert sbox_body3 final_constant_00 progress_07_18_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_09_3
theorem sbox_body_07_18_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_18_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_18_11)) := by
  convert sbox_body3 final_constant_00 progress_07_18_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_10_3
theorem sbox_body_07_18_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_18_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_18_12)) := by
  convert sbox_body3 final_constant_00 progress_07_18_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_11_3
theorem sbox_body_07_18_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_18_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_18_13)) := by
  convert sbox_body3 final_constant_00 progress_07_18_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_12_3
theorem sbox_body_07_18_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_18_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_18_14)) := by
  convert sbox_body3 final_constant_00 progress_07_18_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_13_3
theorem sbox_body_07_18_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_18_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_18_15)) := by
  convert sbox_body3 final_constant_00 progress_07_18_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_14_3
theorem sbox_body_07_18_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_00 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_18_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_18_16)) := by
  convert sbox_body3 final_constant_00 progress_07_18_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_18_15_3
theorem sbox_loop_07_18_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_18 final_constant_00 = .ok mixed_07_18 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_18_00 final_constant_00 = .ok progress_07_18_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_18_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_18_3
abbrev progress_07_19_00 := progress3 state_07_19 mixed_07_19 0
abbrev progress_07_19_01 := progress3 state_07_19 mixed_07_19 1
abbrev progress_07_19_02 := progress3 state_07_19 mixed_07_19 2
abbrev progress_07_19_03 := progress3 state_07_19 mixed_07_19 3
abbrev progress_07_19_04 := progress3 state_07_19 mixed_07_19 4
abbrev progress_07_19_05 := progress3 state_07_19 mixed_07_19 5
abbrev progress_07_19_06 := progress3 state_07_19 mixed_07_19 6
abbrev progress_07_19_07 := progress3 state_07_19 mixed_07_19 7
abbrev progress_07_19_08 := progress3 state_07_19 mixed_07_19 8
abbrev progress_07_19_09 := progress3 state_07_19 mixed_07_19 9
abbrev progress_07_19_10 := progress3 state_07_19 mixed_07_19 10
abbrev progress_07_19_11 := progress3 state_07_19 mixed_07_19 11
abbrev progress_07_19_12 := progress3 state_07_19 mixed_07_19 12
abbrev progress_07_19_13 := progress3 state_07_19 mixed_07_19 13
abbrev progress_07_19_14 := progress3 state_07_19 mixed_07_19 14
abbrev progress_07_19_15 := progress3 state_07_19 mixed_07_19 15
abbrev progress_07_19_16 := progress3 state_07_19 mixed_07_19 16
theorem sbox_body_07_19_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_19_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_19_01)) := by
  convert sbox_body3 final_constant_01 progress_07_19_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_00_3
theorem sbox_body_07_19_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_19_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_19_02)) := by
  convert sbox_body3 final_constant_01 progress_07_19_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_01_3
theorem sbox_body_07_19_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_19_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_19_03)) := by
  convert sbox_body3 final_constant_01 progress_07_19_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_02_3
theorem sbox_body_07_19_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_19_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_19_04)) := by
  convert sbox_body3 final_constant_01 progress_07_19_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_03_3
theorem sbox_body_07_19_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_19_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_19_05)) := by
  convert sbox_body3 final_constant_01 progress_07_19_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_04_3
theorem sbox_body_07_19_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_19_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_19_06)) := by
  convert sbox_body3 final_constant_01 progress_07_19_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_05_3
theorem sbox_body_07_19_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_19_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_19_07)) := by
  convert sbox_body3 final_constant_01 progress_07_19_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_06_3
theorem sbox_body_07_19_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_19_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_19_08)) := by
  convert sbox_body3 final_constant_01 progress_07_19_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_07_3
theorem sbox_body_07_19_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_19_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_19_09)) := by
  convert sbox_body3 final_constant_01 progress_07_19_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_08_3
theorem sbox_body_07_19_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_19_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_19_10)) := by
  convert sbox_body3 final_constant_01 progress_07_19_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_09_3
theorem sbox_body_07_19_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_19_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_19_11)) := by
  convert sbox_body3 final_constant_01 progress_07_19_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_10_3
theorem sbox_body_07_19_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_19_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_19_12)) := by
  convert sbox_body3 final_constant_01 progress_07_19_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_11_3
theorem sbox_body_07_19_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_19_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_19_13)) := by
  convert sbox_body3 final_constant_01 progress_07_19_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_12_3
theorem sbox_body_07_19_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_19_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_19_14)) := by
  convert sbox_body3 final_constant_01 progress_07_19_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_13_3
theorem sbox_body_07_19_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_19_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_19_15)) := by
  convert sbox_body3 final_constant_01 progress_07_19_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_14_3
theorem sbox_body_07_19_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_01 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_19_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_19_16)) := by
  convert sbox_body3 final_constant_01 progress_07_19_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_19_15_3
theorem sbox_loop_07_19_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_19 final_constant_01 = .ok mixed_07_19 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_19_00 final_constant_01 = .ok progress_07_19_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_19_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_19_3
abbrev progress_07_20_00 := progress3 state_07_20 mixed_07_20 0
abbrev progress_07_20_01 := progress3 state_07_20 mixed_07_20 1
abbrev progress_07_20_02 := progress3 state_07_20 mixed_07_20 2
abbrev progress_07_20_03 := progress3 state_07_20 mixed_07_20 3
abbrev progress_07_20_04 := progress3 state_07_20 mixed_07_20 4
abbrev progress_07_20_05 := progress3 state_07_20 mixed_07_20 5
abbrev progress_07_20_06 := progress3 state_07_20 mixed_07_20 6
abbrev progress_07_20_07 := progress3 state_07_20 mixed_07_20 7
abbrev progress_07_20_08 := progress3 state_07_20 mixed_07_20 8
abbrev progress_07_20_09 := progress3 state_07_20 mixed_07_20 9
abbrev progress_07_20_10 := progress3 state_07_20 mixed_07_20 10
abbrev progress_07_20_11 := progress3 state_07_20 mixed_07_20 11
abbrev progress_07_20_12 := progress3 state_07_20 mixed_07_20 12
abbrev progress_07_20_13 := progress3 state_07_20 mixed_07_20 13
abbrev progress_07_20_14 := progress3 state_07_20 mixed_07_20 14
abbrev progress_07_20_15 := progress3 state_07_20 mixed_07_20 15
abbrev progress_07_20_16 := progress3 state_07_20 mixed_07_20 16
theorem sbox_body_07_20_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_20_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_20_01)) := by
  convert sbox_body3 final_constant_02 progress_07_20_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_00_3
theorem sbox_body_07_20_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_20_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_20_02)) := by
  convert sbox_body3 final_constant_02 progress_07_20_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_01_3
theorem sbox_body_07_20_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_20_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_20_03)) := by
  convert sbox_body3 final_constant_02 progress_07_20_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_02_3
theorem sbox_body_07_20_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_20_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_20_04)) := by
  convert sbox_body3 final_constant_02 progress_07_20_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_03_3
theorem sbox_body_07_20_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_20_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_20_05)) := by
  convert sbox_body3 final_constant_02 progress_07_20_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_04_3
theorem sbox_body_07_20_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_20_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_20_06)) := by
  convert sbox_body3 final_constant_02 progress_07_20_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_05_3
theorem sbox_body_07_20_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_20_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_20_07)) := by
  convert sbox_body3 final_constant_02 progress_07_20_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_06_3
theorem sbox_body_07_20_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_20_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_20_08)) := by
  convert sbox_body3 final_constant_02 progress_07_20_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_07_3
theorem sbox_body_07_20_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_20_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_20_09)) := by
  convert sbox_body3 final_constant_02 progress_07_20_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_08_3
theorem sbox_body_07_20_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_20_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_20_10)) := by
  convert sbox_body3 final_constant_02 progress_07_20_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_09_3
theorem sbox_body_07_20_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_20_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_20_11)) := by
  convert sbox_body3 final_constant_02 progress_07_20_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_10_3
theorem sbox_body_07_20_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_20_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_20_12)) := by
  convert sbox_body3 final_constant_02 progress_07_20_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_11_3
theorem sbox_body_07_20_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_20_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_20_13)) := by
  convert sbox_body3 final_constant_02 progress_07_20_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_12_3
theorem sbox_body_07_20_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_20_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_20_14)) := by
  convert sbox_body3 final_constant_02 progress_07_20_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_13_3
theorem sbox_body_07_20_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_20_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_20_15)) := by
  convert sbox_body3 final_constant_02 progress_07_20_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_14_3
theorem sbox_body_07_20_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_02 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_20_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_20_16)) := by
  convert sbox_body3 final_constant_02 progress_07_20_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_20_15_3
theorem sbox_loop_07_20_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_20 final_constant_02 = .ok mixed_07_20 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_20_00 final_constant_02 = .ok progress_07_20_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_20_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_20_3
abbrev progress_07_21_00 := progress3 state_07_21 mixed_07_21 0
abbrev progress_07_21_01 := progress3 state_07_21 mixed_07_21 1
abbrev progress_07_21_02 := progress3 state_07_21 mixed_07_21 2
abbrev progress_07_21_03 := progress3 state_07_21 mixed_07_21 3
abbrev progress_07_21_04 := progress3 state_07_21 mixed_07_21 4
abbrev progress_07_21_05 := progress3 state_07_21 mixed_07_21 5
abbrev progress_07_21_06 := progress3 state_07_21 mixed_07_21 6
abbrev progress_07_21_07 := progress3 state_07_21 mixed_07_21 7
abbrev progress_07_21_08 := progress3 state_07_21 mixed_07_21 8
abbrev progress_07_21_09 := progress3 state_07_21 mixed_07_21 9
abbrev progress_07_21_10 := progress3 state_07_21 mixed_07_21 10
abbrev progress_07_21_11 := progress3 state_07_21 mixed_07_21 11
abbrev progress_07_21_12 := progress3 state_07_21 mixed_07_21 12
abbrev progress_07_21_13 := progress3 state_07_21 mixed_07_21 13
abbrev progress_07_21_14 := progress3 state_07_21 mixed_07_21 14
abbrev progress_07_21_15 := progress3 state_07_21 mixed_07_21 15
abbrev progress_07_21_16 := progress3 state_07_21 mixed_07_21 16
theorem sbox_body_07_21_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_21_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,progress_07_21_01)) := by
  convert sbox_body3 final_constant_03 progress_07_21_00 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_00_3
theorem sbox_body_07_21_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ progress_07_21_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,progress_07_21_02)) := by
  convert sbox_body3 final_constant_03 progress_07_21_01 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_01_3
theorem sbox_body_07_21_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ progress_07_21_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,progress_07_21_03)) := by
  convert sbox_body3 final_constant_03 progress_07_21_02 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_02_3
theorem sbox_body_07_21_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ progress_07_21_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,progress_07_21_04)) := by
  convert sbox_body3 final_constant_03 progress_07_21_03 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_03_3
theorem sbox_body_07_21_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ progress_07_21_04 = .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,progress_07_21_05)) := by
  convert sbox_body3 final_constant_03 progress_07_21_04 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_04_3
theorem sbox_body_07_21_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ progress_07_21_05 = .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,progress_07_21_06)) := by
  convert sbox_body3 final_constant_03 progress_07_21_05 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_05_3
theorem sbox_body_07_21_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ progress_07_21_06 = .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,progress_07_21_07)) := by
  convert sbox_body3 final_constant_03 progress_07_21_06 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_06_3
theorem sbox_body_07_21_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ progress_07_21_07 = .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,progress_07_21_08)) := by
  convert sbox_body3 final_constant_03 progress_07_21_07 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_07_3
theorem sbox_body_07_21_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ progress_07_21_08 = .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,progress_07_21_09)) := by
  convert sbox_body3 final_constant_03 progress_07_21_08 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_08_3
theorem sbox_body_07_21_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ progress_07_21_09 = .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,progress_07_21_10)) := by
  convert sbox_body3 final_constant_03 progress_07_21_09 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_09_3
theorem sbox_body_07_21_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ progress_07_21_10 = .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,progress_07_21_11)) := by
  convert sbox_body3 final_constant_03 progress_07_21_10 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_10_3
theorem sbox_body_07_21_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ progress_07_21_11 = .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,progress_07_21_12)) := by
  convert sbox_body3 final_constant_03 progress_07_21_11 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_11_3
theorem sbox_body_07_21_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ progress_07_21_12 = .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,progress_07_21_13)) := by
  convert sbox_body3 final_constant_03 progress_07_21_12 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_12_3
theorem sbox_body_07_21_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ progress_07_21_13 = .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,progress_07_21_14)) := by
  convert sbox_body3 final_constant_03 progress_07_21_13 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_13_3
theorem sbox_body_07_21_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ progress_07_21_14 = .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,progress_07_21_15)) := by
  convert sbox_body3 final_constant_03 progress_07_21_14 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_14_3
theorem sbox_body_07_21_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body final_constant_03 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ progress_07_21_15 = .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,progress_07_21_16)) := by
  convert sbox_body3 final_constant_03 progress_07_21_15 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_body_07_21_15_3
theorem sbox_loop_07_21_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ state_07_21 final_constant_03 = .ok mixed_07_21 := by
  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ progress_07_21_00 final_constant_03 = .ok progress_07_21_16
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_00_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_01_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_02_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_03_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_04_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_05_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_06_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_07_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_08_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_09_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_body_07_21_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_07_21_3
end AspisRefine.PoolHash3.Cert
end
