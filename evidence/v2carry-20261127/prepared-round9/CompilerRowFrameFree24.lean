import CompilerRowFrameValueLoop24
import PathChildren
import CompilerRowValueOpen23
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open aspis_statement.pool_v1 in
theorem forest_path_row_start24 :
    ∃ z, pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = ok z ∧ z.val = 912 := by
  unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
  have h := usize_mul_small10 57#usize 16#usize (by simp)
  refine ⟨_, h, ?_⟩
  rw [usizen9_val _ (by simp)]; simp

open aspis_statement.pool_v1 in
theorem forest_value_row_start24 :
    ∃ z, pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok z ∧ z.val = 1008 := by
  unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  have h := usize_mul_small10 63#usize 16#usize (by simp)
  refine ⟨_, h, ?_⟩
  rw [usizen9_val _ (by simp)]; simp

open aspis_statement.pool_v1 in
theorem forest_poseidon_row_false24 (platform : I1.PlatformWord64) (r : Usize) (hr : 912 ≤ r.val) (x : Bool)
    (h : pair_forest_hiding.forest_poseidon_row r = ok x) : x = false := by
  unfold pair_forest_hiding.forest_poseidon_row at h
  have hm := wrap_mul_small platform pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
    pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    (by simp [pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
  have hv : (Usize.wrapping_mul pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 912 := by
    rw [hm]; simp [pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  simp only [lift, bind_ok] at h
  have e := Result.ok_injective h
  rw [← e]
  simp only [decide_eq_false_iff_not, UScalar.lt_equiv, hv]
  omega

/-- Cells of the value block are `Cls24` after the forest translation by 48. -/
theorem used_cls24 (i r : Nat) (hu : I3.UsedValueCell23 i r) : Cls24 (r - 48) i := by
  unfold I3.UsedValueCell23 at hu
  unfold Cls24 Match24 Grp24
  rcases hu with ⟨hi, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h with ⟨a, b⟩ | h | h | h
    · have : r = 1008 ∨ r = 1009 ∨ r = 1010 ∨ r = 1011 ∨ r = 1012 ∨ r = 1013 := by omega
      rcases this with h | h | h | h | h | h <;> subst h
      · exact Or.inl ⟨0, by omega, hi, by simp⟩
      · exact Or.inl ⟨0, by omega, hi, by simp⟩
      · exact Or.inl ⟨1, by omega, hi, by simp⟩
      · exact Or.inl ⟨1, by omega, hi, by simp⟩
      · exact Or.inl ⟨2, by omega, hi, by simp⟩
      · exact Or.inl ⟨2, by omega, hi, by simp⟩
    · subst h; exact Or.inl ⟨2, by omega, hi, by simp⟩
    · subst h; exact Or.inl ⟨0, by omega, hi, by simp⟩
    · subst h; exact Or.inl ⟨1, by omega, hi, by simp⟩
  · subst h1; exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · subst h1; exact Or.inr (Or.inr ⟨by omega, h2⟩)

open aspis_statement.pool_v1 in
theorem relation_used_true24 (platform : I1.PlatformWord64) (t c : Usize) (hcls : Cls24 t.val c.val)
    (ht : 960 ≤ t.val) (hc : c.val ≤ 10) (x : Bool)
    (h : pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 t c = ok x) : x = true := by
  unfold pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 at h
  obtain ⟨re, hre, vre⟩ := pair_poseidon_row_end23
  obtain ⟨tr, htr, vtr⟩ := pair_trace_rows23 platform
  have ht1 : t.val < 1024 := by
    unfold Cls24 Match24 Grp24 at hcls
    rcases hcls with ⟨v, hv, _, hm⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · interval_cases v <;> simp at hm <;> omega
    · omega
    · omega
  rw [hre] at h
  simp only [bind_ok] at h
  have h1 : ¬ t < re := by simp [UScalar.lt_equiv, vre]; omega
  simp only [h1, ite_false] at h
  rw [htr] at h
  simp only [bind_ok] at h
  have h2 : ¬ t >= tr := by simp [UScalar.le_equiv, vtr]; omega
  simp only [h2, ite_false] at h
  have h3 : ¬ c >= pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS := by
    simp [UScalar.le_equiv, pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS]; omega
  simp only [h3, ite_false] at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
    have := value_used24 platform t c hcls b1 hb1
    subst this
    simp only [ite_true] at h
    exact (Result.ok_injective h).symm
  · simp only [ite_true] at h
    exact (Result.ok_injective h).symm

open aspis_statement.pool_v1 in
theorem forest_aux_true24 (platform : I1.PlatformWord64) (r c : Usize) (hu : I3.UsedValueCell23 c.val r.val) (x : Bool)
    (h : pair_forest_hiding.forest_aux_cell_is_used r c = ok x) : x = true := by
  have hr1 : 1008 ≤ r.val ∧ r.val < 1024 := by unfold I3.UsedValueCell23 at hu; omega
  have hc : c.val ≤ 10 := by unfold I3.UsedValueCell23 at hu; omega
  unfold pair_forest_hiding.forest_aux_cell_is_used at h
  -- The relayer pin first asks whether (r,c) is one of the 30 partial-bit cells.
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z1, hz1, vz1⟩ := forest_value_row_start24
  rw [hz1] at hi
  have hiz1 := Result.ok_injective hi
  subst hiz1
  obtain ⟨pb, hpb, h⟩ := I1.bind_returns _ _ _ h
  cases pb
  swap
  · simp only [ite_true] at h
    exact (Result.ok_injective h).symm
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z, hz, vz⟩ := forest_path_row_start24
  rw [hz] at hi1
  have hiz := Result.ok_injective hi1
  subst hiz
  have n1 : ¬ r < z := by simp [UScalar.lt_equiv, vz]; omega
  simp only [n1, ite_false] at h
  have n2 : ¬ r < z1 := by simp [UScalar.lt_equiv, vz1]; omega
  simp only [n2, ite_false] at h
  simp only [lift, bind_ok] at h
  have hm := wrap_mul_small platform 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    (by simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
  have hmv : (Usize.wrapping_mul 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 48 := by
    rw [hm]; simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  have hs := wrap_sub_small platform r (Usize.wrapping_mul 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS)
    (by rw [hmv]; omega)
  rw [hmv] at hs
  exact relation_used_true24 platform _ c (by rw [hs]; exact used_cls24 c.val r.val hu)
    (by omega) hc x h

open aspis_statement.pool_v1 in
theorem free_not_used24 (platform : I1.PlatformWord64) (r c : Usize) (hu : I3.UsedValueCell23 c.val r.val)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  have hr1 : 1008 ≤ r.val ∧ r.val < 1024 := by unfold I3.UsedValueCell23 at hu; omega
  replace h := ForestRelFreeS7Core.old_of_new _ _ h
  unfold ForestRelFreeS7Core.oldBody at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hb0 := forest_poseidon_row_false24 platform r (by omega) b hb
  subst hb0
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  have := forest_aux_true24 platform r c hu b1 hb1
  subst this
  simp at h

#print axioms free_not_used24
end I2
