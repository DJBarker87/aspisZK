import poolhash3cert.Data3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem lookup_initial_00_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 0 (by decide)) = .ok initial_constant_00 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 0 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL
  all_goals congr 1
#print axioms lookup_initial_00_3
theorem lookup_initial_01_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 1 (by decide)) = .ok initial_constant_01 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 1 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL
  all_goals congr 1
#print axioms lookup_initial_01_3
theorem lookup_initial_02_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 2 (by decide)) = .ok initial_constant_02 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 2 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL
  all_goals congr 1
#print axioms lookup_initial_02_3
theorem lookup_initial_03_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 3 (by decide)) = .ok initial_constant_03 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 3 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL
  all_goals congr 1
#print axioms lookup_initial_03_3
theorem length_initial_3 : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_INITIAL) = (index3 4 (by decide)) := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val,Array.length_to_slice]
  simp only [index_val3,UScalar.ofNatCore_val_eq]
#print axioms length_initial_3
theorem lookup_final_00_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL (index3 0 (by decide)) = .ok final_constant_00 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_FINAL (index3 0 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL
  all_goals congr 1
#print axioms lookup_final_00_3
theorem lookup_final_01_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL (index3 1 (by decide)) = .ok final_constant_01 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_FINAL (index3 1 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL
  all_goals congr 1
#print axioms lookup_final_01_3
theorem lookup_final_02_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL (index3 2 (by decide)) = .ok final_constant_02 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_FINAL (index3 2 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL
  all_goals congr 1
#print axioms lookup_final_02_3
theorem lookup_final_03_3 : Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL (index3 3 (by decide)) = .ok final_constant_03 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.EXTERNAL_FINAL (index3 3 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL
  all_goals congr 1
#print axioms lookup_final_03_3
theorem length_final_3 : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_FINAL) = (index3 4 (by decide)) := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val,Array.length_to_slice]
  simp only [index_val3,UScalar.ofNatCore_val_eq]
#print axioms length_final_3
theorem lookup_internal_00_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 0 (by decide)) = .ok internal_constant_00 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 0 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_00_3
theorem lookup_internal_01_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 1 (by decide)) = .ok internal_constant_01 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 1 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_01_3
theorem lookup_internal_02_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 2 (by decide)) = .ok internal_constant_02 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 2 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_02_3
theorem lookup_internal_03_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 3 (by decide)) = .ok internal_constant_03 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 3 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_03_3
theorem lookup_internal_04_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 4 (by decide)) = .ok internal_constant_04 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 4 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_04_3
theorem lookup_internal_05_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 5 (by decide)) = .ok internal_constant_05 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 5 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_05_3
theorem lookup_internal_06_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 6 (by decide)) = .ok internal_constant_06 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 6 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_06_3
theorem lookup_internal_07_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 7 (by decide)) = .ok internal_constant_07 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 7 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_07_3
theorem lookup_internal_08_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 8 (by decide)) = .ok internal_constant_08 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 8 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_08_3
theorem lookup_internal_09_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 9 (by decide)) = .ok internal_constant_09 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 9 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_09_3
theorem lookup_internal_10_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 10 (by decide)) = .ok internal_constant_10 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 10 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_10_3
theorem lookup_internal_11_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 11 (by decide)) = .ok internal_constant_11 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 11 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_11_3
theorem lookup_internal_12_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 12 (by decide)) = .ok internal_constant_12 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 12 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_12_3
theorem lookup_internal_13_3 : Array.index_usize aspis_statement.poseidon2.INTERNAL (index3 13 (by decide)) = .ok internal_constant_13 := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL (index3 13 (by decide)) (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.INTERNAL
  all_goals congr 1
#print axioms lookup_internal_13_3
theorem length_internal_3 : Slice.len (Array.to_slice aspis_statement.poseidon2.INTERNAL) = (index3 14 (by decide)) := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val,Array.length_to_slice]
  simp only [index_val3,UScalar.ofNatCore_val_eq]
#print axioms length_internal_3
end AspisRefine.PoolHash3.Cert
end
