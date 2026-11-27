import poolhash3cert.Data3
import AspisPoolHashTableConstruction3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash2
/-! Bounded observations of literal source data. The recurrence itself
 is proved by root_constructs3 and table_constructs3. -/
def chainList3 : List Digest12 := [chain_00,chain_01,chain_02,chain_03,chain_04,chain_05,chain_06,chain_07,chain_08,chain_09,chain_10,chain_11,chain_12,chain_13,chain_14,chain_15,chain_16,chain_17,chain_18,chain_19,chain_20,chain_21]
def chain3 (i : Nat) : Digest12 := chainList3[i]!
theorem chain_list_canonical3 : NodeListCanon chainList3 := by
  exact ⟨canonical_chain_00,⟨canonical_chain_01,⟨canonical_chain_02,⟨canonical_chain_03,⟨canonical_chain_04,⟨canonical_chain_05,⟨canonical_chain_06,⟨canonical_chain_07,⟨canonical_chain_08,⟨canonical_chain_09,⟨canonical_chain_10,⟨canonical_chain_11,⟨canonical_chain_12,⟨canonical_chain_13,⟨canonical_chain_14,⟨canonical_chain_15,⟨canonical_chain_16,⟨canonical_chain_17,⟨canonical_chain_18,⟨canonical_chain_19,⟨canonical_chain_20,⟨canonical_chain_21,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms chain_list_canonical3
theorem chain_canonical3 (i : Nat) (bound : i < 22) : CanonicalWords11 (chain3 i) := by
  apply nodeListCanon_mem chain_list_canonical3
  have length : i < chainList3.length := by change i < 22; exact bound
  simp only [chain3,getElem!_pos,length]
  exact List.getElem_mem _
#print axioms chain_canonical3
theorem chain_at_00_3 : chain3 0 = chain_00 := by
  change chain_00 = chain_00
  exact Eq.refl _
#print axioms chain_at_00_3
theorem chain_at_01_3 : chain3 1 = chain_01 := by
  change chain_01 = chain_01
  exact Eq.refl _
#print axioms chain_at_01_3
theorem chain_at_02_3 : chain3 2 = chain_02 := by
  change chain_02 = chain_02
  exact Eq.refl _
#print axioms chain_at_02_3
theorem chain_at_03_3 : chain3 3 = chain_03 := by
  change chain_03 = chain_03
  exact Eq.refl _
#print axioms chain_at_03_3
theorem chain_at_04_3 : chain3 4 = chain_04 := by
  change chain_04 = chain_04
  exact Eq.refl _
#print axioms chain_at_04_3
theorem chain_at_05_3 : chain3 5 = chain_05 := by
  change chain_05 = chain_05
  exact Eq.refl _
#print axioms chain_at_05_3
theorem chain_at_06_3 : chain3 6 = chain_06 := by
  change chain_06 = chain_06
  exact Eq.refl _
#print axioms chain_at_06_3
theorem chain_at_07_3 : chain3 7 = chain_07 := by
  change chain_07 = chain_07
  exact Eq.refl _
#print axioms chain_at_07_3
theorem chain_at_08_3 : chain3 8 = chain_08 := by
  change chain_08 = chain_08
  exact Eq.refl _
#print axioms chain_at_08_3
theorem chain_at_09_3 : chain3 9 = chain_09 := by
  change chain_09 = chain_09
  exact Eq.refl _
#print axioms chain_at_09_3
theorem chain_at_10_3 : chain3 10 = chain_10 := by
  change chain_10 = chain_10
  exact Eq.refl _
#print axioms chain_at_10_3
theorem chain_at_11_3 : chain3 11 = chain_11 := by
  change chain_11 = chain_11
  exact Eq.refl _
#print axioms chain_at_11_3
theorem chain_at_12_3 : chain3 12 = chain_12 := by
  change chain_12 = chain_12
  exact Eq.refl _
#print axioms chain_at_12_3
theorem chain_at_13_3 : chain3 13 = chain_13 := by
  change chain_13 = chain_13
  exact Eq.refl _
#print axioms chain_at_13_3
theorem chain_at_14_3 : chain3 14 = chain_14 := by
  change chain_14 = chain_14
  exact Eq.refl _
#print axioms chain_at_14_3
theorem chain_at_15_3 : chain3 15 = chain_15 := by
  change chain_15 = chain_15
  exact Eq.refl _
#print axioms chain_at_15_3
theorem chain_at_16_3 : chain3 16 = chain_16 := by
  change chain_16 = chain_16
  exact Eq.refl _
#print axioms chain_at_16_3
theorem chain_at_17_3 : chain3 17 = chain_17 := by
  change chain_17 = chain_17
  exact Eq.refl _
#print axioms chain_at_17_3
theorem chain_at_18_3 : chain3 18 = chain_18 := by
  change chain_18 = chain_18
  exact Eq.refl _
#print axioms chain_at_18_3
theorem chain_at_19_3 : chain3 19 = chain_19 := by
  change chain_19 = chain_19
  exact Eq.refl _
#print axioms chain_at_19_3
theorem chain_at_20_3 : chain3 20 = chain_20 := by
  change chain_20 = chain_20
  exact Eq.refl _
#print axioms chain_at_20_3
theorem chain_at_21_3 : chain3 21 = chain_21 := by
  change chain_21 = chain_21
  exact Eq.refl _
#print axioms chain_at_21_3
theorem source_root_value_00_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[0]'(by simp) = chain3 0 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_00_3]
  apply Aeneas.Std.Array.ext
  simp only [Array.repeat,Array.from_val,chain_00,Array.make_val,aspis_core.field.M31.ZERO,UScalar.ofNatCore_val_eq]
  rfl
#print axioms source_root_value_00_3
theorem source_root_value_01_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[1]'(by simp) = chain3 1 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_01_3]
  change chain_01 = chain_01
  exact Eq.refl _
#print axioms source_root_value_01_3
theorem source_root_value_02_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[2]'(by simp) = chain3 2 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_02_3]
  change chain_02 = chain_02
  exact Eq.refl _
#print axioms source_root_value_02_3
theorem source_root_value_03_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[3]'(by simp) = chain3 3 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_03_3]
  change chain_03 = chain_03
  exact Eq.refl _
#print axioms source_root_value_03_3
theorem source_root_value_04_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[4]'(by simp) = chain3 4 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_04_3]
  change chain_04 = chain_04
  exact Eq.refl _
#print axioms source_root_value_04_3
theorem source_root_value_05_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[5]'(by simp) = chain3 5 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_05_3]
  change chain_05 = chain_05
  exact Eq.refl _
#print axioms source_root_value_05_3
theorem source_root_value_06_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[6]'(by simp) = chain3 6 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_06_3]
  change chain_06 = chain_06
  exact Eq.refl _
#print axioms source_root_value_06_3
theorem source_root_value_07_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[7]'(by simp) = chain3 7 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_07_3]
  change chain_07 = chain_07
  exact Eq.refl _
#print axioms source_root_value_07_3
theorem source_root_value_08_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[8]'(by simp) = chain3 8 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_08_3]
  change chain_08 = chain_08
  exact Eq.refl _
#print axioms source_root_value_08_3
theorem source_root_value_09_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[9]'(by simp) = chain3 9 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_09_3]
  change chain_09 = chain_09
  exact Eq.refl _
#print axioms source_root_value_09_3
theorem source_root_value_10_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[10]'(by simp) = chain3 10 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_10_3]
  change chain_10 = chain_10
  exact Eq.refl _
#print axioms source_root_value_10_3
theorem source_root_value_11_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[11]'(by simp) = chain3 11 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_11_3]
  change chain_11 = chain_11
  exact Eq.refl _
#print axioms source_root_value_11_3
theorem source_root_value_12_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[12]'(by simp) = chain3 12 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_12_3]
  change chain_12 = chain_12
  exact Eq.refl _
#print axioms source_root_value_12_3
theorem source_root_value_13_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[13]'(by simp) = chain3 13 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_13_3]
  change chain_13 = chain_13
  exact Eq.refl _
#print axioms source_root_value_13_3
theorem source_root_value_14_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[14]'(by simp) = chain3 14 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_14_3]
  change chain_14 = chain_14
  exact Eq.refl _
#print axioms source_root_value_14_3
theorem source_root_value_15_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[15]'(by simp) = chain3 15 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_15_3]
  change chain_15 = chain_15
  exact Eq.refl _
#print axioms source_root_value_15_3
theorem source_root_value_16_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[16]'(by simp) = chain3 16 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_16_3]
  change chain_16 = chain_16
  exact Eq.refl _
#print axioms source_root_value_16_3
theorem source_root_value_17_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[17]'(by simp) = chain3 17 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_17_3]
  change chain_17 = chain_17
  exact Eq.refl _
#print axioms source_root_value_17_3
theorem source_root_value_18_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[18]'(by simp) = chain3 18 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_18_3]
  change chain_18 = chain_18
  exact Eq.refl _
#print axioms source_root_value_18_3
theorem source_root_value_19_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[19]'(by simp) = chain3 19 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_19_3]
  change chain_19 = chain_19
  exact Eq.refl _
#print axioms source_root_value_19_3
theorem source_root_value_20_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[20]'(by simp) = chain3 20 := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_20_3]
  change chain_20 = chain_20
  exact Eq.refl _
#print axioms source_root_value_20_3
theorem source_root_value3 (i : Nat) (bound : i < 21) :
    empty_roots.POOL_V1_EMPTY_ROOTS.val[i]'(by simpa using bound) = chain3 i := by
  interval_cases i
  · exact source_root_value_00_3
  · exact source_root_value_01_3
  · exact source_root_value_02_3
  · exact source_root_value_03_3
  · exact source_root_value_04_3
  · exact source_root_value_05_3
  · exact source_root_value_06_3
  · exact source_root_value_07_3
  · exact source_root_value_08_3
  · exact source_root_value_09_3
  · exact source_root_value_10_3
  · exact source_root_value_11_3
  · exact source_root_value_12_3
  · exact source_root_value_13_3
  · exact source_root_value_14_3
  · exact source_root_value_15_3
  · exact source_root_value_16_3
  · exact source_root_value_17_3
  · exact source_root_value_18_3
  · exact source_root_value_19_3
  · exact source_root_value_20_3
#print axioms source_root_value3
@[local step] theorem source_root_index3 (i : Usize) (bound : i.val < 21) :
    Array.index_usize empty_roots.POOL_V1_EMPTY_ROOTS i ⦃ fun out => out = chain3 i.val ⦄ := by
  apply spec_mono (Array.index_usize_spec empty_roots.POOL_V1_EMPTY_ROOTS i (by simpa using bound))
  intro out eq
  rw [eq]
  exact source_root_value3 i.val bound
#print axioms source_root_index3

theorem pair_table_image3 : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok (constructedEmpty3 chain3) := by
  have hs : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS ⦃ fun out => out = constructedEmpty3 chain3 ⦄ := by
    unfold empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
    step*
    all_goals try scalar_tac
    apply Aeneas.Std.Array.ext
    simp_all only [constructedEmpty3,Array.make_val,UScalar.ofNatCore_val_eq]
    change [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19,chain3 20,chain3 21] = rootPrefix3 chain3 21
    have prefix00 : ([] : List Digest12) = rootPrefix3 chain3 0 := root_prefix_zero3 chain3
    have prefix01 : [chain3 1] = rootPrefix3 chain3 1 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 0 [] prefix00
    have prefix02 : [chain3 1,chain3 2] = rootPrefix3 chain3 2 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 1 [chain3 1] prefix01
    have prefix03 : [chain3 1,chain3 2,chain3 3] = rootPrefix3 chain3 3 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 2 [chain3 1,chain3 2] prefix02
    have prefix04 : [chain3 1,chain3 2,chain3 3,chain3 4] = rootPrefix3 chain3 4 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 3 [chain3 1,chain3 2,chain3 3] prefix03
    have prefix05 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5] = rootPrefix3 chain3 5 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 4 [chain3 1,chain3 2,chain3 3,chain3 4] prefix04
    have prefix06 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6] = rootPrefix3 chain3 6 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 5 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5] prefix05
    have prefix07 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7] = rootPrefix3 chain3 7 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 6 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6] prefix06
    have prefix08 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8] = rootPrefix3 chain3 8 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 7 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7] prefix07
    have prefix09 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9] = rootPrefix3 chain3 9 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 8 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8] prefix08
    have prefix10 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10] = rootPrefix3 chain3 10 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 9 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9] prefix09
    have prefix11 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11] = rootPrefix3 chain3 11 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 10 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10] prefix10
    have prefix12 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12] = rootPrefix3 chain3 12 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 11 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11] prefix11
    have prefix13 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13] = rootPrefix3 chain3 13 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 12 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12] prefix12
    have prefix14 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14] = rootPrefix3 chain3 14 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 13 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13] prefix13
    have prefix15 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15] = rootPrefix3 chain3 15 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 14 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14] prefix14
    have prefix16 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16] = rootPrefix3 chain3 16 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 15 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15] prefix15
    have prefix17 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17] = rootPrefix3 chain3 17 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 16 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16] prefix16
    have prefix18 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18] = rootPrefix3 chain3 18 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 17 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17] prefix17
    have prefix19 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19] = rootPrefix3 chain3 19 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 18 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18] prefix18
    have prefix20 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19,chain3 20] = rootPrefix3 chain3 20 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 19 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19] prefix19
    have prefix21 : [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19,chain3 20,chain3 21] = rootPrefix3 chain3 21 := by
      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 20 [chain3 1,chain3 2,chain3 3,chain3 4,chain3 5,chain3 6,chain3 7,chain3 8,chain3 9,chain3 10,chain3 11,chain3 12,chain3 13,chain3 14,chain3 15,chain3 16,chain3 17,chain3 18,chain3 19,chain3 20] prefix20
    exact prefix21
  obtain ⟨_,success,rfl⟩ := spec_result hs
  exact success
#print axioms pair_table_image3
end AspisRefine.PoolHash3.Cert
end
