import poolhash3cert.Constants3
import poolhash3cert.External05
import poolhash3cert.Internal05A
import poolhash3cert.Internal05B
import poolhash3cert.Sboxes05

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem round_body_05_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_05_01)) := by
  convert initial_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_00 mixed_05_00 state_05_01 initial_constant_00 (by decide) (by decide) lookup_initial_00_3 sbox_loop_05_00_3 external_05_r00_3 using 1 <;> congr 1
#print axioms round_body_05_00_3
theorem round_body_05_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_05_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_05_02)) := by
  convert initial_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_05_01 mixed_05_01 state_05_02 initial_constant_01 (by decide) (by decide) lookup_initial_01_3 sbox_loop_05_01_3 external_05_r01_3 using 1 <;> congr 1
#print axioms round_body_05_01_3
theorem round_body_05_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_05_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_05_03)) := by
  convert initial_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_05_02 mixed_05_02 state_05_03 initial_constant_02 (by decide) (by decide) lookup_initial_02_3 sbox_loop_05_02_3 external_05_r02_3 using 1 <;> congr 1
#print axioms round_body_05_02_3
theorem round_body_05_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_05_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_05_04)) := by
  convert initial_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_05_03 mixed_05_03 state_05_04 initial_constant_03 (by decide) (by decide) lookup_initial_03_3 sbox_loop_05_03_3 external_05_r03_3 using 1 <;> congr 1
#print axioms round_body_05_03_3
theorem round_body_05_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_05_04 = .ok (.cont (⟨(index3 1 (by decide)),(index3 14 (by decide))⟩,state_05_05)) := by
  have image : firstSboxImage3 state_05_04 internal_constant_00 = mixed_05_04 := by congr 1
  convert internal_body_cell3 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_05_04 mixed_05_04 state_05_05 internal_constant_00 (by decide) (by decide) lookup_internal_00_3 (by decide) (by decide) image internal_05_04_3 using 1 <;> congr 1
#print axioms round_body_05_04_3
theorem round_body_05_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_05_05 = .ok (.cont (⟨(index3 2 (by decide)),(index3 14 (by decide))⟩,state_05_06)) := by
  have image : firstSboxImage3 state_05_05 internal_constant_01 = mixed_05_05 := by congr 1
  convert internal_body_cell3 ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_05_05 mixed_05_05 state_05_06 internal_constant_01 (by decide) (by decide) lookup_internal_01_3 (by decide) (by decide) image internal_05_05_3 using 1 <;> congr 1
#print axioms round_body_05_05_3
theorem round_body_05_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_05_06 = .ok (.cont (⟨(index3 3 (by decide)),(index3 14 (by decide))⟩,state_05_07)) := by
  have image : firstSboxImage3 state_05_06 internal_constant_02 = mixed_05_06 := by congr 1
  convert internal_body_cell3 ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_05_06 mixed_05_06 state_05_07 internal_constant_02 (by decide) (by decide) lookup_internal_02_3 (by decide) (by decide) image internal_05_06_3 using 1 <;> congr 1
#print axioms round_body_05_06_3
theorem round_body_05_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_05_07 = .ok (.cont (⟨(index3 4 (by decide)),(index3 14 (by decide))⟩,state_05_08)) := by
  have image : firstSboxImage3 state_05_07 internal_constant_03 = mixed_05_07 := by congr 1
  convert internal_body_cell3 ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_05_07 mixed_05_07 state_05_08 internal_constant_03 (by decide) (by decide) lookup_internal_03_3 (by decide) (by decide) image internal_05_07_3 using 1 <;> congr 1
#print axioms round_body_05_07_3
theorem round_body_05_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_05_08 = .ok (.cont (⟨(index3 5 (by decide)),(index3 14 (by decide))⟩,state_05_09)) := by
  have image : firstSboxImage3 state_05_08 internal_constant_04 = mixed_05_08 := by congr 1
  convert internal_body_cell3 ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_05_08 mixed_05_08 state_05_09 internal_constant_04 (by decide) (by decide) lookup_internal_04_3 (by decide) (by decide) image internal_05_08_3 using 1 <;> congr 1
#print axioms round_body_05_08_3
theorem round_body_05_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_05_09 = .ok (.cont (⟨(index3 6 (by decide)),(index3 14 (by decide))⟩,state_05_10)) := by
  have image : firstSboxImage3 state_05_09 internal_constant_05 = mixed_05_09 := by congr 1
  convert internal_body_cell3 ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_05_09 mixed_05_09 state_05_10 internal_constant_05 (by decide) (by decide) lookup_internal_05_3 (by decide) (by decide) image internal_05_09_3 using 1 <;> congr 1
#print axioms round_body_05_09_3
theorem round_body_05_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_05_10 = .ok (.cont (⟨(index3 7 (by decide)),(index3 14 (by decide))⟩,state_05_11)) := by
  have image : firstSboxImage3 state_05_10 internal_constant_06 = mixed_05_10 := by congr 1
  convert internal_body_cell3 ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_05_10 mixed_05_10 state_05_11 internal_constant_06 (by decide) (by decide) lookup_internal_06_3 (by decide) (by decide) image internal_05_10_3 using 1 <;> congr 1
#print axioms round_body_05_10_3
theorem round_body_05_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_05_11 = .ok (.cont (⟨(index3 8 (by decide)),(index3 14 (by decide))⟩,state_05_12)) := by
  have image : firstSboxImage3 state_05_11 internal_constant_07 = mixed_05_11 := by congr 1
  convert internal_body_cell3 ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_05_11 mixed_05_11 state_05_12 internal_constant_07 (by decide) (by decide) lookup_internal_07_3 (by decide) (by decide) image internal_05_11_3 using 1 <;> congr 1
#print axioms round_body_05_11_3
theorem round_body_05_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_05_12 = .ok (.cont (⟨(index3 9 (by decide)),(index3 14 (by decide))⟩,state_05_13)) := by
  have image : firstSboxImage3 state_05_12 internal_constant_08 = mixed_05_12 := by congr 1
  convert internal_body_cell3 ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_05_12 mixed_05_12 state_05_13 internal_constant_08 (by decide) (by decide) lookup_internal_08_3 (by decide) (by decide) image internal_05_12_3 using 1 <;> congr 1
#print axioms round_body_05_12_3
theorem round_body_05_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_05_13 = .ok (.cont (⟨(index3 10 (by decide)),(index3 14 (by decide))⟩,state_05_14)) := by
  have image : firstSboxImage3 state_05_13 internal_constant_09 = mixed_05_13 := by congr 1
  convert internal_body_cell3 ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_05_13 mixed_05_13 state_05_14 internal_constant_09 (by decide) (by decide) lookup_internal_09_3 (by decide) (by decide) image internal_05_13_3 using 1 <;> congr 1
#print axioms round_body_05_13_3
theorem round_body_05_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_05_14 = .ok (.cont (⟨(index3 11 (by decide)),(index3 14 (by decide))⟩,state_05_15)) := by
  have image : firstSboxImage3 state_05_14 internal_constant_10 = mixed_05_14 := by congr 1
  convert internal_body_cell3 ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_05_14 mixed_05_14 state_05_15 internal_constant_10 (by decide) (by decide) lookup_internal_10_3 (by decide) (by decide) image internal_05_14_3 using 1 <;> congr 1
#print axioms round_body_05_14_3
theorem round_body_05_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_05_15 = .ok (.cont (⟨(index3 12 (by decide)),(index3 14 (by decide))⟩,state_05_16)) := by
  have image : firstSboxImage3 state_05_15 internal_constant_11 = mixed_05_15 := by congr 1
  convert internal_body_cell3 ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_05_15 mixed_05_15 state_05_16 internal_constant_11 (by decide) (by decide) lookup_internal_11_3 (by decide) (by decide) image internal_05_15_3 using 1 <;> congr 1
#print axioms round_body_05_15_3
theorem round_body_05_16_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_05_16 = .ok (.cont (⟨(index3 13 (by decide)),(index3 14 (by decide))⟩,state_05_17)) := by
  have image : firstSboxImage3 state_05_16 internal_constant_12 = mixed_05_16 := by congr 1
  convert internal_body_cell3 ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_05_16 mixed_05_16 state_05_17 internal_constant_12 (by decide) (by decide) lookup_internal_12_3 (by decide) (by decide) image internal_05_16_3 using 1 <;> congr 1
#print axioms round_body_05_16_3
theorem round_body_05_17_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_05_17 = .ok (.cont (⟨(index3 14 (by decide)),(index3 14 (by decide))⟩,state_05_18)) := by
  have image : firstSboxImage3 state_05_17 internal_constant_13 = mixed_05_17 := by congr 1
  convert internal_body_cell3 ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_05_17 mixed_05_17 state_05_18 internal_constant_13 (by decide) (by decide) lookup_internal_13_3 (by decide) (by decide) image internal_05_17_3 using 1 <;> congr 1
#print axioms round_body_05_17_3
theorem round_body_05_18_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_18 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_05_19)) := by
  convert final_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_18 mixed_05_18 state_05_19 final_constant_00 (by decide) (by decide) lookup_final_00_3 sbox_loop_05_18_3 external_05_r18_3 using 1 <;> congr 1
#print axioms round_body_05_18_3
theorem round_body_05_19_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_05_19 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_05_20)) := by
  convert final_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_05_19 mixed_05_19 state_05_20 final_constant_01 (by decide) (by decide) lookup_final_01_3 sbox_loop_05_19_3 external_05_r19_3 using 1 <;> congr 1
#print axioms round_body_05_19_3
theorem round_body_05_20_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_05_20 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_05_21)) := by
  convert final_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_05_20 mixed_05_20 state_05_21 final_constant_02 (by decide) (by decide) lookup_final_02_3 sbox_loop_05_20_3 external_05_r20_3 using 1 <;> congr 1
#print axioms round_body_05_20_3
theorem round_body_05_21_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_05_21 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_05_22)) := by
  convert final_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_05_21 mixed_05_21 state_05_22 final_constant_03 (by decide) (by decide) lookup_final_03_3 sbox_loop_05_21_3 external_05_r21_3 using 1 <;> congr 1
#print axioms round_body_05_21_3
theorem phase_05_initial_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_00 = .ok state_05_04 := by
  rw [initial_continue3 _ _ _ _ round_body_05_00_3]
  rw [initial_continue3 _ _ _ _ round_body_05_01_3]
  rw [initial_continue3 _ _ _ _ round_body_05_02_3]
  rw [initial_continue3 _ _ _ _ round_body_05_03_3]
  exact initial_finished3 _ _ (by decide)
#print axioms phase_05_initial_3
theorem phase_05_internal_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_05_04 = .ok state_05_18 := by
  rw [internal_continue3 _ _ _ _ round_body_05_04_3]
  rw [internal_continue3 _ _ _ _ round_body_05_05_3]
  rw [internal_continue3 _ _ _ _ round_body_05_06_3]
  rw [internal_continue3 _ _ _ _ round_body_05_07_3]
  rw [internal_continue3 _ _ _ _ round_body_05_08_3]
  rw [internal_continue3 _ _ _ _ round_body_05_09_3]
  rw [internal_continue3 _ _ _ _ round_body_05_10_3]
  rw [internal_continue3 _ _ _ _ round_body_05_11_3]
  rw [internal_continue3 _ _ _ _ round_body_05_12_3]
  rw [internal_continue3 _ _ _ _ round_body_05_13_3]
  rw [internal_continue3 _ _ _ _ round_body_05_14_3]
  rw [internal_continue3 _ _ _ _ round_body_05_15_3]
  rw [internal_continue3 _ _ _ _ round_body_05_16_3]
  rw [internal_continue3 _ _ _ _ round_body_05_17_3]
  exact internal_finished3 _ _ (by decide)
#print axioms phase_05_internal_3
theorem phase_05_final_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_18 = .ok state_05_22 := by
  rw [final_continue3 _ _ _ _ round_body_05_18_3]
  rw [final_continue3 _ _ _ _ round_body_05_19_3]
  rw [final_continue3 _ _ _ _ round_body_05_20_3]
  rw [final_continue3 _ _ _ _ round_body_05_21_3]
  exact final_finished3 _ _ (by decide)
#print axioms phase_05_final_3
theorem permutation_05_cell3 : aspis_statement.poseidon2.permute_optimized_untraced input_05 = .ok state_05_22 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  simp only [external_05_lead_3,lift,bind_ok,length_initial_3,length_internal_3,length_final_3]
  change (do
    let x ← aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_05_00
    let y ← aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ x
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ y) = _
  simp only [bind_tc_eq,phase_05_initial_3,phase_05_internal_3,phase_05_final_3,bind_ok]
#print axioms permutation_05_cell3
theorem parent_05_cell3 : aspis_statement.pool_v1.format.pool_v1_tree_parent chain_05 chain_05 = .ok chain_06 := by
  have inputEq : compressionInput3 chain_05 chain_05 = input_05 := by
    unfold compressionInput3 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    congr 1
  have cell := permutation_05_cell3
  rw [←inputEq] at cell
  convert compression_from_cell3 chain_05 chain_05 state_05_22 canonical_chain_05 canonical_chain_05 cell using 1 <;> congr 1
#print axioms parent_05_cell3
end AspisRefine.PoolHash3.Cert
end
