import poolhash3cert.Constants3
import poolhash3cert.External21
import poolhash3cert.Internal21A
import poolhash3cert.Internal21B
import poolhash3cert.Sboxes21

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem round_body_21_00_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_00 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_21_01)) := by
  convert initial_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_00 mixed_21_00 state_21_01 initial_constant_00 (by decide) (by decide) lookup_initial_00_3 sbox_loop_21_00_3 external_21_r00_3 using 1 <;> congr 1
#print axioms round_body_21_00_3
theorem round_body_21_01_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_21_01 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_21_02)) := by
  convert initial_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_21_01 mixed_21_01 state_21_02 initial_constant_01 (by decide) (by decide) lookup_initial_01_3 sbox_loop_21_01_3 external_21_r01_3 using 1 <;> congr 1
#print axioms round_body_21_01_3
theorem round_body_21_02_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_21_02 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_21_03)) := by
  convert initial_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_21_02 mixed_21_02 state_21_03 initial_constant_02 (by decide) (by decide) lookup_initial_02_3 sbox_loop_21_02_3 external_21_r02_3 using 1 <;> congr 1
#print axioms round_body_21_02_3
theorem round_body_21_03_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_21_03 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_21_04)) := by
  convert initial_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_21_03 mixed_21_03 state_21_04 initial_constant_03 (by decide) (by decide) lookup_initial_03_3 sbox_loop_21_03_3 external_21_r03_3 using 1 <;> congr 1
#print axioms round_body_21_03_3
theorem round_body_21_04_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_21_04 = .ok (.cont (⟨(index3 1 (by decide)),(index3 14 (by decide))⟩,state_21_05)) := by
  have image : firstSboxImage3 state_21_04 internal_constant_00 = mixed_21_04 := by congr 1
  convert internal_body_cell3 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_21_04 mixed_21_04 state_21_05 internal_constant_00 (by decide) (by decide) lookup_internal_00_3 (by decide) (by decide) image internal_21_04_3 using 1 <;> congr 1
#print axioms round_body_21_04_3
theorem round_body_21_05_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_21_05 = .ok (.cont (⟨(index3 2 (by decide)),(index3 14 (by decide))⟩,state_21_06)) := by
  have image : firstSboxImage3 state_21_05 internal_constant_01 = mixed_21_05 := by congr 1
  convert internal_body_cell3 ⟨(index3 1 (by decide)),(index3 14 (by decide))⟩ state_21_05 mixed_21_05 state_21_06 internal_constant_01 (by decide) (by decide) lookup_internal_01_3 (by decide) (by decide) image internal_21_05_3 using 1 <;> congr 1
#print axioms round_body_21_05_3
theorem round_body_21_06_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_21_06 = .ok (.cont (⟨(index3 3 (by decide)),(index3 14 (by decide))⟩,state_21_07)) := by
  have image : firstSboxImage3 state_21_06 internal_constant_02 = mixed_21_06 := by congr 1
  convert internal_body_cell3 ⟨(index3 2 (by decide)),(index3 14 (by decide))⟩ state_21_06 mixed_21_06 state_21_07 internal_constant_02 (by decide) (by decide) lookup_internal_02_3 (by decide) (by decide) image internal_21_06_3 using 1 <;> congr 1
#print axioms round_body_21_06_3
theorem round_body_21_07_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_21_07 = .ok (.cont (⟨(index3 4 (by decide)),(index3 14 (by decide))⟩,state_21_08)) := by
  have image : firstSboxImage3 state_21_07 internal_constant_03 = mixed_21_07 := by congr 1
  convert internal_body_cell3 ⟨(index3 3 (by decide)),(index3 14 (by decide))⟩ state_21_07 mixed_21_07 state_21_08 internal_constant_03 (by decide) (by decide) lookup_internal_03_3 (by decide) (by decide) image internal_21_07_3 using 1 <;> congr 1
#print axioms round_body_21_07_3
theorem round_body_21_08_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_21_08 = .ok (.cont (⟨(index3 5 (by decide)),(index3 14 (by decide))⟩,state_21_09)) := by
  have image : firstSboxImage3 state_21_08 internal_constant_04 = mixed_21_08 := by congr 1
  convert internal_body_cell3 ⟨(index3 4 (by decide)),(index3 14 (by decide))⟩ state_21_08 mixed_21_08 state_21_09 internal_constant_04 (by decide) (by decide) lookup_internal_04_3 (by decide) (by decide) image internal_21_08_3 using 1 <;> congr 1
#print axioms round_body_21_08_3
theorem round_body_21_09_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_21_09 = .ok (.cont (⟨(index3 6 (by decide)),(index3 14 (by decide))⟩,state_21_10)) := by
  have image : firstSboxImage3 state_21_09 internal_constant_05 = mixed_21_09 := by congr 1
  convert internal_body_cell3 ⟨(index3 5 (by decide)),(index3 14 (by decide))⟩ state_21_09 mixed_21_09 state_21_10 internal_constant_05 (by decide) (by decide) lookup_internal_05_3 (by decide) (by decide) image internal_21_09_3 using 1 <;> congr 1
#print axioms round_body_21_09_3
theorem round_body_21_10_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_21_10 = .ok (.cont (⟨(index3 7 (by decide)),(index3 14 (by decide))⟩,state_21_11)) := by
  have image : firstSboxImage3 state_21_10 internal_constant_06 = mixed_21_10 := by congr 1
  convert internal_body_cell3 ⟨(index3 6 (by decide)),(index3 14 (by decide))⟩ state_21_10 mixed_21_10 state_21_11 internal_constant_06 (by decide) (by decide) lookup_internal_06_3 (by decide) (by decide) image internal_21_10_3 using 1 <;> congr 1
#print axioms round_body_21_10_3
theorem round_body_21_11_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_21_11 = .ok (.cont (⟨(index3 8 (by decide)),(index3 14 (by decide))⟩,state_21_12)) := by
  have image : firstSboxImage3 state_21_11 internal_constant_07 = mixed_21_11 := by congr 1
  convert internal_body_cell3 ⟨(index3 7 (by decide)),(index3 14 (by decide))⟩ state_21_11 mixed_21_11 state_21_12 internal_constant_07 (by decide) (by decide) lookup_internal_07_3 (by decide) (by decide) image internal_21_11_3 using 1 <;> congr 1
#print axioms round_body_21_11_3
theorem round_body_21_12_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_21_12 = .ok (.cont (⟨(index3 9 (by decide)),(index3 14 (by decide))⟩,state_21_13)) := by
  have image : firstSboxImage3 state_21_12 internal_constant_08 = mixed_21_12 := by congr 1
  convert internal_body_cell3 ⟨(index3 8 (by decide)),(index3 14 (by decide))⟩ state_21_12 mixed_21_12 state_21_13 internal_constant_08 (by decide) (by decide) lookup_internal_08_3 (by decide) (by decide) image internal_21_12_3 using 1 <;> congr 1
#print axioms round_body_21_12_3
theorem round_body_21_13_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_21_13 = .ok (.cont (⟨(index3 10 (by decide)),(index3 14 (by decide))⟩,state_21_14)) := by
  have image : firstSboxImage3 state_21_13 internal_constant_09 = mixed_21_13 := by congr 1
  convert internal_body_cell3 ⟨(index3 9 (by decide)),(index3 14 (by decide))⟩ state_21_13 mixed_21_13 state_21_14 internal_constant_09 (by decide) (by decide) lookup_internal_09_3 (by decide) (by decide) image internal_21_13_3 using 1 <;> congr 1
#print axioms round_body_21_13_3
theorem round_body_21_14_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_21_14 = .ok (.cont (⟨(index3 11 (by decide)),(index3 14 (by decide))⟩,state_21_15)) := by
  have image : firstSboxImage3 state_21_14 internal_constant_10 = mixed_21_14 := by congr 1
  convert internal_body_cell3 ⟨(index3 10 (by decide)),(index3 14 (by decide))⟩ state_21_14 mixed_21_14 state_21_15 internal_constant_10 (by decide) (by decide) lookup_internal_10_3 (by decide) (by decide) image internal_21_14_3 using 1 <;> congr 1
#print axioms round_body_21_14_3
theorem round_body_21_15_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_21_15 = .ok (.cont (⟨(index3 12 (by decide)),(index3 14 (by decide))⟩,state_21_16)) := by
  have image : firstSboxImage3 state_21_15 internal_constant_11 = mixed_21_15 := by congr 1
  convert internal_body_cell3 ⟨(index3 11 (by decide)),(index3 14 (by decide))⟩ state_21_15 mixed_21_15 state_21_16 internal_constant_11 (by decide) (by decide) lookup_internal_11_3 (by decide) (by decide) image internal_21_15_3 using 1 <;> congr 1
#print axioms round_body_21_15_3
theorem round_body_21_16_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_21_16 = .ok (.cont (⟨(index3 13 (by decide)),(index3 14 (by decide))⟩,state_21_17)) := by
  have image : firstSboxImage3 state_21_16 internal_constant_12 = mixed_21_16 := by congr 1
  convert internal_body_cell3 ⟨(index3 12 (by decide)),(index3 14 (by decide))⟩ state_21_16 mixed_21_16 state_21_17 internal_constant_12 (by decide) (by decide) lookup_internal_12_3 (by decide) (by decide) image internal_21_16_3 using 1 <;> congr 1
#print axioms round_body_21_16_3
theorem round_body_21_17_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_21_17 = .ok (.cont (⟨(index3 14 (by decide)),(index3 14 (by decide))⟩,state_21_18)) := by
  have image : firstSboxImage3 state_21_17 internal_constant_13 = mixed_21_17 := by congr 1
  convert internal_body_cell3 ⟨(index3 13 (by decide)),(index3 14 (by decide))⟩ state_21_17 mixed_21_17 state_21_18 internal_constant_13 (by decide) (by decide) lookup_internal_13_3 (by decide) (by decide) image internal_21_17_3 using 1 <;> congr 1
#print axioms round_body_21_17_3
theorem round_body_21_18_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_18 = .ok (.cont (⟨(index3 1 (by decide)),(index3 4 (by decide))⟩,state_21_19)) := by
  convert final_body_cell3 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_18 mixed_21_18 state_21_19 final_constant_00 (by decide) (by decide) lookup_final_00_3 sbox_loop_21_18_3 external_21_r18_3 using 1 <;> congr 1
#print axioms round_body_21_18_3
theorem round_body_21_19_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_21_19 = .ok (.cont (⟨(index3 2 (by decide)),(index3 4 (by decide))⟩,state_21_20)) := by
  convert final_body_cell3 ⟨(index3 1 (by decide)),(index3 4 (by decide))⟩ state_21_19 mixed_21_19 state_21_20 final_constant_01 (by decide) (by decide) lookup_final_01_3 sbox_loop_21_19_3 external_21_r19_3 using 1 <;> congr 1
#print axioms round_body_21_19_3
theorem round_body_21_20_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_21_20 = .ok (.cont (⟨(index3 3 (by decide)),(index3 4 (by decide))⟩,state_21_21)) := by
  convert final_body_cell3 ⟨(index3 2 (by decide)),(index3 4 (by decide))⟩ state_21_20 mixed_21_20 state_21_21 final_constant_02 (by decide) (by decide) lookup_final_02_3 sbox_loop_21_20_3 external_21_r20_3 using 1 <;> congr 1
#print axioms round_body_21_20_3
theorem round_body_21_21_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_21_21 = .ok (.cont (⟨(index3 4 (by decide)),(index3 4 (by decide))⟩,state_21_22)) := by
  convert final_body_cell3 ⟨(index3 3 (by decide)),(index3 4 (by decide))⟩ state_21_21 mixed_21_21 state_21_22 final_constant_03 (by decide) (by decide) lookup_final_03_3 sbox_loop_21_21_3 external_21_r21_3 using 1 <;> congr 1
#print axioms round_body_21_21_3
theorem phase_21_initial_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_00 = .ok state_21_04 := by
  rw [initial_continue3 _ _ _ _ round_body_21_00_3]
  rw [initial_continue3 _ _ _ _ round_body_21_01_3]
  rw [initial_continue3 _ _ _ _ round_body_21_02_3]
  rw [initial_continue3 _ _ _ _ round_body_21_03_3]
  exact initial_finished3 _ _ (by decide)
#print axioms phase_21_initial_3
theorem phase_21_internal_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ state_21_04 = .ok state_21_18 := by
  rw [internal_continue3 _ _ _ _ round_body_21_04_3]
  rw [internal_continue3 _ _ _ _ round_body_21_05_3]
  rw [internal_continue3 _ _ _ _ round_body_21_06_3]
  rw [internal_continue3 _ _ _ _ round_body_21_07_3]
  rw [internal_continue3 _ _ _ _ round_body_21_08_3]
  rw [internal_continue3 _ _ _ _ round_body_21_09_3]
  rw [internal_continue3 _ _ _ _ round_body_21_10_3]
  rw [internal_continue3 _ _ _ _ round_body_21_11_3]
  rw [internal_continue3 _ _ _ _ round_body_21_12_3]
  rw [internal_continue3 _ _ _ _ round_body_21_13_3]
  rw [internal_continue3 _ _ _ _ round_body_21_14_3]
  rw [internal_continue3 _ _ _ _ round_body_21_15_3]
  rw [internal_continue3 _ _ _ _ round_body_21_16_3]
  rw [internal_continue3 _ _ _ _ round_body_21_17_3]
  exact internal_finished3 _ _ (by decide)
#print axioms phase_21_internal_3
theorem phase_21_final_3 : aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_18 = .ok state_21_22 := by
  rw [final_continue3 _ _ _ _ round_body_21_18_3]
  rw [final_continue3 _ _ _ _ round_body_21_19_3]
  rw [final_continue3 _ _ _ _ round_body_21_20_3]
  rw [final_continue3 _ _ _ _ round_body_21_21_3]
  exact final_finished3 _ _ (by decide)
#print axioms phase_21_final_3
theorem permutation_21_cell3 : aspis_statement.poseidon2.permute_optimized_untraced input_21 = .ok state_21_22 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  simp only [external_21_lead_3,lift,bind_ok,length_initial_3,length_internal_3,length_final_3]
  change (do
    let x ← aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ state_21_00
    let y ← aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨(index3 0 (by decide)),(index3 14 (by decide))⟩ x
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨(index3 0 (by decide)),(index3 4 (by decide))⟩ y) = _
  simp only [bind_tc_eq,phase_21_initial_3,phase_21_internal_3,phase_21_final_3,bind_ok]
#print axioms permutation_21_cell3
theorem parent_21_cell3 : aspis_statement.pool_v1.format.pool_v1_tree_parent chain_19 chain_00 = .ok bad_root3 := by
  have inputEq : compressionInput3 chain_19 chain_00 = input_21 := by
    unfold compressionInput3 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    congr 1
  have cell := permutation_21_cell3
  rw [←inputEq] at cell
  convert compression_from_cell3 chain_19 chain_00 state_21_22 canonical_chain_19 canonical_chain_00 cell using 1 <;> congr 1
#print axioms parent_21_cell3
end AspisRefine.PoolHash3.Cert
end
