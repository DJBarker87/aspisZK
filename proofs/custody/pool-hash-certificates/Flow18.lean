import poolhash3cert.Constants3
import poolhash3cert.External18
import poolhash3cert.Internal18A
import poolhash3cert.Internal18B
import poolhash3cert.Sboxes18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem round_body_18_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_18_01)) := by
  convert initial_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_00 mixed_18_00 state_18_01 initial_constant_00 (by decide) (by decide) lookup_initial_00_3 sbox_loop_18_00_3 external_18_r00_3 using 1 <;> congr 1
#print axioms round_body_18_00_3
theorem round_body_18_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_18_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_18_02)) := by
  convert initial_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_18_01 mixed_18_01 state_18_02 initial_constant_01 (by decide) (by decide) lookup_initial_01_3 sbox_loop_18_01_3 external_18_r01_3 using 1 <;> congr 1
#print axioms round_body_18_01_3
theorem round_body_18_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_18_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_18_03)) := by
  convert initial_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_18_02 mixed_18_02 state_18_03 initial_constant_02 (by decide) (by decide) lookup_initial_02_3 sbox_loop_18_02_3 external_18_r02_3 using 1 <;> congr 1
#print axioms round_body_18_02_3
theorem round_body_18_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_18_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_18_04)) := by
  convert initial_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_18_03 mixed_18_03 state_18_04 initial_constant_03 (by decide) (by decide) lookup_initial_03_3 sbox_loop_18_03_3 external_18_r03_3 using 1 <;> congr 1
#print axioms round_body_18_03_3
theorem round_body_18_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_18_04 = .ok (.cont (⟨(index3 1 (by decide)),(index3 14 (by decide))⟩,state_18_05)) := by
  have image : firstSboxImage3 state_18_04 internal_constant_00 = mixed_18_04 := by congr 1
  convert internal_body_cell3 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_18_04 mixed_18_04 state_18_05 internal_constant_00 (by decide) (by decide) lookup_internal_00_3 (by decide) (by decide) image internal_18_04_3 using 1 <;> congr 1
#print axioms round_body_18_04_3
theorem round_body_18_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_18_05 = .ok (.cont (⟨(index3 2 (by decide)),(index3 14 (by decide))⟩,state_18_06)) := by
  have image : firstSboxImage3 state_18_05 internal_constant_01 = mixed_18_05 := by congr 1
  convert internal_body_cell3 ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_18_05 mixed_18_05 state_18_06 internal_constant_01 (by decide) (by decide) lookup_internal_01_3 (by decide) (by decide) image internal_18_05_3 using 1 <;> congr 1
#print axioms round_body_18_05_3
theorem round_body_18_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_18_06 = .ok (.cont (⟨(index3 3 (by decide)),(index3 14 (by decide))⟩,state_18_07)) := by
  have image : firstSboxImage3 state_18_06 internal_constant_02 = mixed_18_06 := by congr 1
  convert internal_body_cell3 ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_18_06 mixed_18_06 state_18_07 internal_constant_02 (by decide) (by decide) lookup_internal_02_3 (by decide) (by decide) image internal_18_06_3 using 1 <;> congr 1
#print axioms round_body_18_06_3
theorem round_body_18_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_18_07 = .ok (.cont (⟨(index3 4 (by decide)),(index3 14 (by decide))⟩,state_18_08)) := by
  have image : firstSboxImage3 state_18_07 internal_constant_03 = mixed_18_07 := by congr 1
  convert internal_body_cell3 ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_18_07 mixed_18_07 state_18_08 internal_constant_03 (by decide) (by decide) lookup_internal_03_3 (by decide) (by decide) image internal_18_07_3 using 1 <;> congr 1
#print axioms round_body_18_07_3
theorem round_body_18_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_18_08 = .ok (.cont (⟨(index3 5 (by decide)),(index3 14 (by decide))⟩,state_18_09)) := by
  have image : firstSboxImage3 state_18_08 internal_constant_04 = mixed_18_08 := by congr 1
  convert internal_body_cell3 ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_18_08 mixed_18_08 state_18_09 internal_constant_04 (by decide) (by decide) lookup_internal_04_3 (by decide) (by decide) image internal_18_08_3 using 1 <;> congr 1
#print axioms round_body_18_08_3
theorem round_body_18_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_18_09 = .ok (.cont (⟨(index3 6 (by decide)),(index3 14 (by decide))⟩,state_18_10)) := by
  have image : firstSboxImage3 state_18_09 internal_constant_05 = mixed_18_09 := by congr 1
  convert internal_body_cell3 ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_18_09 mixed_18_09 state_18_10 internal_constant_05 (by decide) (by decide) lookup_internal_05_3 (by decide) (by decide) image internal_18_09_3 using 1 <;> congr 1
#print axioms round_body_18_09_3
theorem round_body_18_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_18_10 = .ok (.cont (⟨(index3 7 (by decide)),(index3 14 (by decide))⟩,state_18_11)) := by
  have image : firstSboxImage3 state_18_10 internal_constant_06 = mixed_18_10 := by congr 1
  convert internal_body_cell3 ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_18_10 mixed_18_10 state_18_11 internal_constant_06 (by decide) (by decide) lookup_internal_06_3 (by decide) (by decide) image internal_18_10_3 using 1 <;> congr 1
#print axioms round_body_18_10_3
theorem round_body_18_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_18_11 = .ok (.cont (⟨(index3 8 (by decide)),(index3 14 (by decide))⟩,state_18_12)) := by
  have image : firstSboxImage3 state_18_11 internal_constant_07 = mixed_18_11 := by congr 1
  convert internal_body_cell3 ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_18_11 mixed_18_11 state_18_12 internal_constant_07 (by decide) (by decide) lookup_internal_07_3 (by decide) (by decide) image internal_18_11_3 using 1 <;> congr 1
#print axioms round_body_18_11_3
theorem round_body_18_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_18_12 = .ok (.cont (⟨(index3 9 (by decide)),(index3 14 (by decide))⟩,state_18_13)) := by
  have image : firstSboxImage3 state_18_12 internal_constant_08 = mixed_18_12 := by congr 1
  convert internal_body_cell3 ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_18_12 mixed_18_12 state_18_13 internal_constant_08 (by decide) (by decide) lookup_internal_08_3 (by decide) (by decide) image internal_18_12_3 using 1 <;> congr 1
#print axioms round_body_18_12_3
theorem round_body_18_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_18_13 = .ok (.cont (⟨(index3 10 (by decide)),(index3 14 (by decide))⟩,state_18_14)) := by
  have image : firstSboxImage3 state_18_13 internal_constant_09 = mixed_18_13 := by congr 1
  convert internal_body_cell3 ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_18_13 mixed_18_13 state_18_14 internal_constant_09 (by decide) (by decide) lookup_internal_09_3 (by decide) (by decide) image internal_18_13_3 using 1 <;> congr 1
#print axioms round_body_18_13_3
theorem round_body_18_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_18_14 = .ok (.cont (⟨(index3 11 (by decide)),(index3 14 (by decide))⟩,state_18_15)) := by
  have image : firstSboxImage3 state_18_14 internal_constant_10 = mixed_18_14 := by congr 1
  convert internal_body_cell3 ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_18_14 mixed_18_14 state_18_15 internal_constant_10 (by decide) (by decide) lookup_internal_10_3 (by decide) (by decide) image internal_18_14_3 using 1 <;> congr 1
#print axioms round_body_18_14_3
theorem round_body_18_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_18_15 = .ok (.cont (⟨(index3 12 (by decide)),(index3 14 (by decide))⟩,state_18_16)) := by
  have image : firstSboxImage3 state_18_15 internal_constant_11 = mixed_18_15 := by congr 1
  convert internal_body_cell3 ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_18_15 mixed_18_15 state_18_16 internal_constant_11 (by decide) (by decide) lookup_internal_11_3 (by decide) (by decide) image internal_18_15_3 using 1 <;> congr 1
#print axioms round_body_18_15_3
theorem round_body_18_16_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_18_16 = .ok (.cont (⟨(index3 13 (by decide)),(index3 14 (by decide))⟩,state_18_17)) := by
  have image : firstSboxImage3 state_18_16 internal_constant_12 = mixed_18_16 := by congr 1
  convert internal_body_cell3 ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_18_16 mixed_18_16 state_18_17 internal_constant_12 (by decide) (by decide) lookup_internal_12_3 (by decide) (by decide) image internal_18_16_3 using 1 <;> congr 1
#print axioms round_body_18_16_3
theorem round_body_18_17_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_18_17 = .ok (.cont (⟨(index3 14 (by decide)),(index3 14 (by decide))⟩,state_18_18)) := by
  have image : firstSboxImage3 state_18_17 internal_constant_13 = mixed_18_17 := by congr 1
  convert internal_body_cell3 ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_18_17 mixed_18_17 state_18_18 internal_constant_13 (by decide) (by decide) lookup_internal_13_3 (by decide) (by decide) image internal_18_17_3 using 1 <;> congr 1
#print axioms round_body_18_17_3
theorem round_body_18_18_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_18 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_18_19)) := by
  convert final_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_18 mixed_18_18 state_18_19 final_constant_00 (by decide) (by decide) lookup_final_00_3 sbox_loop_18_18_3 external_18_r18_3 using 1 <;> congr 1
#print axioms round_body_18_18_3
theorem round_body_18_19_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_18_19 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_18_20)) := by
  convert final_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_18_19 mixed_18_19 state_18_20 final_constant_01 (by decide) (by decide) lookup_final_01_3 sbox_loop_18_19_3 external_18_r19_3 using 1 <;> congr 1
#print axioms round_body_18_19_3
theorem round_body_18_20_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_18_20 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_18_21)) := by
  convert final_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_18_20 mixed_18_20 state_18_21 final_constant_02 (by decide) (by decide) lookup_final_02_3 sbox_loop_18_20_3 external_18_r20_3 using 1 <;> congr 1
#print axioms round_body_18_20_3
theorem round_body_18_21_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_18_21 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_18_22)) := by
  convert final_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_18_21 mixed_18_21 state_18_22 final_constant_03 (by decide) (by decide) lookup_final_03_3 sbox_loop_18_21_3 external_18_r21_3 using 1 <;> congr 1
#print axioms round_body_18_21_3
theorem phase_18_initial_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_00 = .ok state_18_04 := by
  rw [initial_continue3 _ _ _ _ round_body_18_00_3]
  rw [initial_continue3 _ _ _ _ round_body_18_01_3]
  rw [initial_continue3 _ _ _ _ round_body_18_02_3]
  rw [initial_continue3 _ _ _ _ round_body_18_03_3]
  exact initial_finished3 _ _ (by decide)
#print axioms phase_18_initial_3
theorem phase_18_internal_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_18_04 = .ok state_18_18 := by
  rw [internal_continue3 _ _ _ _ round_body_18_04_3]
  rw [internal_continue3 _ _ _ _ round_body_18_05_3]
  rw [internal_continue3 _ _ _ _ round_body_18_06_3]
  rw [internal_continue3 _ _ _ _ round_body_18_07_3]
  rw [internal_continue3 _ _ _ _ round_body_18_08_3]
  rw [internal_continue3 _ _ _ _ round_body_18_09_3]
  rw [internal_continue3 _ _ _ _ round_body_18_10_3]
  rw [internal_continue3 _ _ _ _ round_body_18_11_3]
  rw [internal_continue3 _ _ _ _ round_body_18_12_3]
  rw [internal_continue3 _ _ _ _ round_body_18_13_3]
  rw [internal_continue3 _ _ _ _ round_body_18_14_3]
  rw [internal_continue3 _ _ _ _ round_body_18_15_3]
  rw [internal_continue3 _ _ _ _ round_body_18_16_3]
  rw [internal_continue3 _ _ _ _ round_body_18_17_3]
  exact internal_finished3 _ _ (by decide)
#print axioms phase_18_internal_3
theorem phase_18_final_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_18 = .ok state_18_22 := by
  rw [final_continue3 _ _ _ _ round_body_18_18_3]
  rw [final_continue3 _ _ _ _ round_body_18_19_3]
  rw [final_continue3 _ _ _ _ round_body_18_20_3]
  rw [final_continue3 _ _ _ _ round_body_18_21_3]
  exact final_finished3 _ _ (by decide)
#print axioms phase_18_final_3
theorem permutation_18_cell3 : aspis_statement.poseidon2.permute_optimized_untraced input_18 = .ok state_18_22 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  simp only [external_18_lead_3,lift,bind_ok,length_initial_3,length_internal_3,length_final_3]
  change (do
    let x ← aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_18_00
    let y ← aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ x
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ y) = _
  simp only [bind_tc_eq,phase_18_initial_3,phase_18_internal_3,phase_18_final_3,bind_ok]
#print axioms permutation_18_cell3
theorem parent_18_cell3 : aspis_statement.pool_v1.format.pool_v1_tree_parent chain_18 chain_18 = .ok chain_19 := by
  have inputEq : compressionInput3 chain_18 chain_18 = input_18 := by
    unfold compressionInput3 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    congr 1
  have cell := permutation_18_cell3
  rw [←inputEq] at cell
  convert compression_from_cell3 chain_18 chain_18 state_18_22 canonical_chain_18 canonical_chain_18 cell using 1 <;> congr 1
#print axioms parent_18_cell3
end AspisRefine.PoolHash3.Cert
end
