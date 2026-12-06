import CompilerRowFrameFree24
import RegistrySuffixDimensions10
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The occupancy auxiliary cells that the emitted occupancy lanes read: the input occupancy row 1017
(columns 0..10) and the output occupancy row 1018 (columns 0..9). -/
def UsedOccCell27 (i r : Nat) : Prop := (r = 1017 ∧ i ≤ 10) ∨ (r = 1018 ∧ i ≤ 9)

open aspis_statement.pool_v1 in
theorem occ_column_end27 : pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok 10#usize := by
  unfold pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END
    pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START
  rw [usize_add_small10 2#usize 8#usize (by decide)]
  congr 1

open aspis_statement.pool_v1 in
theorem occ_side_column27 : pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN = ok 10#usize := by
  unfold pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN
  exact occ_column_end27

open aspis_statement.pool_v1 in
theorem occupancy_used27 (t c : Usize) (hu : (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val ≤ 9)) (x : Bool)
    (h : pair_tree_hiding.occupancy_aux_cell_is_used t c = ok x) : x = true := by
  unfold pair_tree_hiding.occupancy_aux_cell_is_used at h
  rcases hu with ⟨ht, hc⟩ | ⟨ht, hc⟩
  · rw [legacy_input_occupancy10] at h
    simp only [bind_ok] at h
    have e : t = 969#usize := UScalar.eq_of_val_eq (by rw [ht]; rfl)
    subst e
    simp only [↓reduceIte] at h
    rw [occ_side_column27] at h
    simp only [bind_ok] at h
    have hl : c ≤ 10#usize := by simp [UScalar.le_equiv]; omega
    simp only [hl, ↓reduceIte] at h
    exact (Result.ok_injective h).symm
  · rw [legacy_input_occupancy10] at h
    simp only [bind_ok] at h
    have e : t = 970#usize := UScalar.eq_of_val_eq (by rw [ht]; rfl)
    subst e
    have n : ¬ (970#usize = 969#usize) := by decide
    simp only [n, ↓reduceIte] at h
    rw [legacy_output_occupancy10] at h
    simp only [bind_ok, ↓reduceIte] at h
    rw [occ_column_end27] at h
    simp only [bind_ok] at h
    have hl : c < 10#usize := by simp [UScalar.lt_equiv]; omega
    simp only [hl] at h
    exact (Result.ok_injective h).symm

open aspis_statement.pool_v1 in
theorem occ_relation_used27 (platform : I1.PlatformWord64) (t c : Usize)
    (hu : (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val ≤ 9)) (x : Bool)
    (h : pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 t c = ok x) : x = true := by
  unfold pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 at h
  obtain ⟨re, hre, vre⟩ := pair_poseidon_row_end23
  obtain ⟨tr, htr, vtr⟩ := pair_trace_rows23 platform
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
    cases b1
    · simp only [Bool.false_eq_true, ite_false] at h
      exact occupancy_used27 t c hu x h
    · simp only [ite_true] at h
      exact (Result.ok_injective h).symm
  · simp only [ite_true] at h
    exact (Result.ok_injective h).symm

open aspis_statement.pool_v1 in
theorem occ_aux_true27 (platform : I1.PlatformWord64) (r c : Usize) (hu : UsedOccCell27 c.val r.val) (x : Bool)
    (h : pair_forest_hiding.forest_aux_cell_is_used r c = ok x) : x = true := by
  have hr1 : 1017 ≤ r.val ∧ r.val < 1024 := by unfold UsedOccCell27 at hu; omega
  unfold pair_forest_hiding.forest_aux_cell_is_used at h
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z1, hz1, vz1⟩ := forest_value_row_start24
  rw [hz1] at hi1
  have hiz1 := Result.ok_injective hi1
  subst hiz1
  obtain ⟨pb, hpb, h⟩ := I1.bind_returns _ _ _ h
  cases pb
  swap
  · simp only [ite_true] at h
    exact (Result.ok_injective h).symm
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z, hz, vz⟩ := forest_path_row_start24
  rw [hz] at hi
  have hiz := Result.ok_injective hi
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
  refine occ_relation_used27 platform _ c ?_ x h
  rw [hs]
  unfold UsedOccCell27 at hu
  omega

open aspis_statement.pool_v1 in
theorem occ_free_not_used27 (platform : I1.PlatformWord64) (r c : Usize) (hu : UsedOccCell27 c.val r.val)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  have hr1 : 1017 ≤ r.val ∧ r.val < 1024 := by unfold UsedOccCell27 at hu; omega
  replace h := ForestRelFreeS7Core.old_of_new _ _ h
  unfold ForestRelFreeS7Core.oldBody at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hb0 := forest_poseidon_row_false24 platform r (by omega) b hb
  subst hb0
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  have := occ_aux_true27 platform r c hu b1 hb1
  subst this
  simp at h

#print axioms occ_free_not_used27
end I2
