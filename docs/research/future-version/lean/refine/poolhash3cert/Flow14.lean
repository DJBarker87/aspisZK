import poolhash3cert.Constants3
import poolhash3cert.External14
import poolhash3cert.Internal14A
import poolhash3cert.Internal14B
import poolhash3cert.Sboxes14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem round_body_14_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_14_01)) := by
  convert initial_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_00 mixed_14_00 state_14_01 initial_constant_00 (by decide) (by decide) lookup_initial_00_3 sbox_loop_14_00_3 external_14_r00_3 using 1 <;> congr 1
#print axioms round_body_14_00_3
theorem round_body_14_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_14_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_14_02)) := by
  convert initial_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_14_01 mixed_14_01 state_14_02 initial_constant_01 (by decide) (by decide) lookup_initial_01_3 sbox_loop_14_01_3 external_14_r01_3 using 1 <;> congr 1
#print axioms round_body_14_01_3
theorem round_body_14_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_14_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_14_03)) := by
  convert initial_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_14_02 mixed_14_02 state_14_03 initial_constant_02 (by decide) (by decide) lookup_initial_02_3 sbox_loop_14_02_3 external_14_r02_3 using 1 <;> congr 1
#print axioms round_body_14_02_3
theorem round_body_14_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_14_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_14_04)) := by
  convert initial_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_14_03 mixed_14_03 state_14_04 initial_constant_03 (by decide) (by decide) lookup_initial_03_3 sbox_loop_14_03_3 external_14_r03_3 using 1 <;> congr 1
#print axioms round_body_14_03_3
theorem round_body_14_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_14_04 = .ok (.cont (⟨(index3 1 (by decide)),(index3 14 (by decide))⟩,state_14_05)) := by
  have image : firstSboxImage3 state_14_04 internal_constant_00 = mixed_14_04 := by congr 1
  convert internal_body_cell3 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_14_04 mixed_14_04 state_14_05 internal_constant_00 (by decide) (by decide) lookup_internal_00_3 (by decide) (by decide) image internal_14_04_3 using 1 <;> congr 1
#print axioms round_body_14_04_3
theorem round_body_14_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_14_05 = .ok (.cont (⟨(index3 2 (by decide)),(index3 14 (by decide))⟩,state_14_06)) := by
  have image : firstSboxImage3 state_14_05 internal_constant_01 = mixed_14_05 := by congr 1
  convert internal_body_cell3 ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_14_05 mixed_14_05 state_14_06 internal_constant_01 (by decide) (by decide) lookup_internal_01_3 (by decide) (by decide) image internal_14_05_3 using 1 <;> congr 1
#print axioms round_body_14_05_3
theorem round_body_14_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_14_06 = .ok (.cont (⟨(index3 3 (by decide)),(index3 14 (by decide))⟩,state_14_07)) := by
  have image : firstSboxImage3 state_14_06 internal_constant_02 = mixed_14_06 := by congr 1
  convert internal_body_cell3 ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_14_06 mixed_14_06 state_14_07 internal_constant_02 (by decide) (by decide) lookup_internal_02_3 (by decide) (by decide) image internal_14_06_3 using 1 <;> congr 1
#print axioms round_body_14_06_3
theorem round_body_14_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_14_07 = .ok (.cont (⟨(index3 4 (by decide)),(index3 14 (by decide))⟩,state_14_08)) := by
  have image : firstSboxImage3 state_14_07 internal_constant_03 = mixed_14_07 := by congr 1
  convert internal_body_cell3 ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_14_07 mixed_14_07 state_14_08 internal_constant_03 (by decide) (by decide) lookup_internal_03_3 (by decide) (by decide) image internal_14_07_3 using 1 <;> congr 1
#print axioms round_body_14_07_3
theorem round_body_14_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_14_08 = .ok (.cont (⟨(index3 5 (by decide)),(index3 14 (by decide))⟩,state_14_09)) := by
  have image : firstSboxImage3 state_14_08 internal_constant_04 = mixed_14_08 := by congr 1
  convert internal_body_cell3 ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_14_08 mixed_14_08 state_14_09 internal_constant_04 (by decide) (by decide) lookup_internal_04_3 (by decide) (by decide) image internal_14_08_3 using 1 <;> congr 1
#print axioms round_body_14_08_3
theorem round_body_14_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_14_09 = .ok (.cont (⟨(index3 6 (by decide)),(index3 14 (by decide))⟩,state_14_10)) := by
  have image : firstSboxImage3 state_14_09 internal_constant_05 = mixed_14_09 := by congr 1
  convert internal_body_cell3 ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_14_09 mixed_14_09 state_14_10 internal_constant_05 (by decide) (by decide) lookup_internal_05_3 (by decide) (by decide) image internal_14_09_3 using 1 <;> congr 1
#print axioms round_body_14_09_3
theorem round_body_14_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_14_10 = .ok (.cont (⟨(index3 7 (by decide)),(index3 14 (by decide))⟩,state_14_11)) := by
  have image : firstSboxImage3 state_14_10 internal_constant_06 = mixed_14_10 := by congr 1
  convert internal_body_cell3 ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_14_10 mixed_14_10 state_14_11 internal_constant_06 (by decide) (by decide) lookup_internal_06_3 (by decide) (by decide) image internal_14_10_3 using 1 <;> congr 1
#print axioms round_body_14_10_3
theorem round_body_14_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_14_11 = .ok (.cont (⟨(index3 8 (by decide)),(index3 14 (by decide))⟩,state_14_12)) := by
  have image : firstSboxImage3 state_14_11 internal_constant_07 = mixed_14_11 := by congr 1
  convert internal_body_cell3 ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_14_11 mixed_14_11 state_14_12 internal_constant_07 (by decide) (by decide) lookup_internal_07_3 (by decide) (by decide) image internal_14_11_3 using 1 <;> congr 1
#print axioms round_body_14_11_3
theorem round_body_14_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_14_12 = .ok (.cont (⟨(index3 9 (by decide)),(index3 14 (by decide))⟩,state_14_13)) := by
  have image : firstSboxImage3 state_14_12 internal_constant_08 = mixed_14_12 := by congr 1
  convert internal_body_cell3 ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_14_12 mixed_14_12 state_14_13 internal_constant_08 (by decide) (by decide) lookup_internal_08_3 (by decide) (by decide) image internal_14_12_3 using 1 <;> congr 1
#print axioms round_body_14_12_3
theorem round_body_14_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_14_13 = .ok (.cont (⟨(index3 10 (by decide)),(index3 14 (by decide))⟩,state_14_14)) := by
  have image : firstSboxImage3 state_14_13 internal_constant_09 = mixed_14_13 := by congr 1
  convert internal_body_cell3 ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_14_13 mixed_14_13 state_14_14 internal_constant_09 (by decide) (by decide) lookup_internal_09_3 (by decide) (by decide) image internal_14_13_3 using 1 <;> congr 1
#print axioms round_body_14_13_3
theorem round_body_14_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_14_14 = .ok (.cont (⟨(index3 11 (by decide)),(index3 14 (by decide))⟩,state_14_15)) := by
  have image : firstSboxImage3 state_14_14 internal_constant_10 = mixed_14_14 := by congr 1
  convert internal_body_cell3 ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_14_14 mixed_14_14 state_14_15 internal_constant_10 (by decide) (by decide) lookup_internal_10_3 (by decide) (by decide) image internal_14_14_3 using 1 <;> congr 1
#print axioms round_body_14_14_3
theorem round_body_14_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_14_15 = .ok (.cont (⟨(index3 12 (by decide)),(index3 14 (by decide))⟩,state_14_16)) := by
  have image : firstSboxImage3 state_14_15 internal_constant_11 = mixed_14_15 := by congr 1
  convert internal_body_cell3 ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_14_15 mixed_14_15 state_14_16 internal_constant_11 (by decide) (by decide) lookup_internal_11_3 (by decide) (by decide) image internal_14_15_3 using 1 <;> congr 1
#print axioms round_body_14_15_3
theorem round_body_14_16_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_14_16 = .ok (.cont (⟨(index3 13 (by decide)),(index3 14 (by decide))⟩,state_14_17)) := by
  have image : firstSboxImage3 state_14_16 internal_constant_12 = mixed_14_16 := by congr 1
  convert internal_body_cell3 ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_14_16 mixed_14_16 state_14_17 internal_constant_12 (by decide) (by decide) lookup_internal_12_3 (by decide) (by decide) image internal_14_16_3 using 1 <;> congr 1
#print axioms round_body_14_16_3
theorem round_body_14_17_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_14_17 = .ok (.cont (⟨(index3 14 (by decide)),(index3 14 (by decide))⟩,state_14_18)) := by
  have image : firstSboxImage3 state_14_17 internal_constant_13 = mixed_14_17 := by congr 1
  convert internal_body_cell3 ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_14_17 mixed_14_17 state_14_18 internal_constant_13 (by decide) (by decide) lookup_internal_13_3 (by decide) (by decide) image internal_14_17_3 using 1 <;> congr 1
#print axioms round_body_14_17_3
theorem round_body_14_18_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_18 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_14_19)) := by
  convert final_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_18 mixed_14_18 state_14_19 final_constant_00 (by decide) (by decide) lookup_final_00_3 sbox_loop_14_18_3 external_14_r18_3 using 1 <;> congr 1
#print axioms round_body_14_18_3
theorem round_body_14_19_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_14_19 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_14_20)) := by
  convert final_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_14_19 mixed_14_19 state_14_20 final_constant_01 (by decide) (by decide) lookup_final_01_3 sbox_loop_14_19_3 external_14_r19_3 using 1 <;> congr 1
#print axioms round_body_14_19_3
theorem round_body_14_20_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_14_20 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_14_21)) := by
  convert final_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_14_20 mixed_14_20 state_14_21 final_constant_02 (by decide) (by decide) lookup_final_02_3 sbox_loop_14_20_3 external_14_r20_3 using 1 <;> congr 1
#print axioms round_body_14_20_3
theorem round_body_14_21_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_14_21 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_14_22)) := by
  convert final_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_14_21 mixed_14_21 state_14_22 final_constant_03 (by decide) (by decide) lookup_final_03_3 sbox_loop_14_21_3 external_14_r21_3 using 1 <;> congr 1
#print axioms round_body_14_21_3
theorem phase_14_initial_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_00 = .ok state_14_04 := by
  rw [initial_continue3 _ _ _ _ round_body_14_00_3]
  rw [initial_continue3 _ _ _ _ round_body_14_01_3]
  rw [initial_continue3 _ _ _ _ round_body_14_02_3]
  rw [initial_continue3 _ _ _ _ round_body_14_03_3]
  exact initial_finished3 _ _ (by decide)
#print axioms phase_14_initial_3
theorem phase_14_internal_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_14_04 = .ok state_14_18 := by
  rw [internal_continue3 _ _ _ _ round_body_14_04_3]
  rw [internal_continue3 _ _ _ _ round_body_14_05_3]
  rw [internal_continue3 _ _ _ _ round_body_14_06_3]
  rw [internal_continue3 _ _ _ _ round_body_14_07_3]
  rw [internal_continue3 _ _ _ _ round_body_14_08_3]
  rw [internal_continue3 _ _ _ _ round_body_14_09_3]
  rw [internal_continue3 _ _ _ _ round_body_14_10_3]
  rw [internal_continue3 _ _ _ _ round_body_14_11_3]
  rw [internal_continue3 _ _ _ _ round_body_14_12_3]
  rw [internal_continue3 _ _ _ _ round_body_14_13_3]
  rw [internal_continue3 _ _ _ _ round_body_14_14_3]
  rw [internal_continue3 _ _ _ _ round_body_14_15_3]
  rw [internal_continue3 _ _ _ _ round_body_14_16_3]
  rw [internal_continue3 _ _ _ _ round_body_14_17_3]
  exact internal_finished3 _ _ (by decide)
#print axioms phase_14_internal_3
theorem phase_14_final_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_18 = .ok state_14_22 := by
  rw [final_continue3 _ _ _ _ round_body_14_18_3]
  rw [final_continue3 _ _ _ _ round_body_14_19_3]
  rw [final_continue3 _ _ _ _ round_body_14_20_3]
  rw [final_continue3 _ _ _ _ round_body_14_21_3]
  exact final_finished3 _ _ (by decide)
#print axioms phase_14_final_3
theorem permutation_14_cell3 : aspis_statement.poseidon2.permute_optimized_untraced input_14 = .ok state_14_22 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  simp only [external_14_lead_3,lift,bind_ok,length_initial_3,length_internal_3,length_final_3]
  change (do
    let x ← aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_14_00
    let y ← aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ x
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ y) = _
  simp only [bind_tc_eq,phase_14_initial_3,phase_14_internal_3,phase_14_final_3,bind_ok]
#print axioms permutation_14_cell3
theorem parent_14_cell3 : aspis_statement.pool_v1.format.pool_v1_tree_parent chain_14 chain_14 = .ok chain_15 := by
  have inputEq : compressionInput3 chain_14 chain_14 = input_14 := by
    unfold compressionInput3 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    congr 1
  have cell := permutation_14_cell3
  rw [←inputEq] at cell
  convert compression_from_cell3 chain_14 chain_14 state_14_22 canonical_chain_14 canonical_chain_14 cell using 1 <;> congr 1
#print axioms parent_14_cell3
end AspisRefine.PoolHash3.Cert
end
