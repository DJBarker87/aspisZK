import CompilerRowCopyFrame26
import CompilerRowFrameInventory24
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open aspis_statement.pool_v1 in
theorem occ_input26 :
    ∃ z, pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = ok z ∧ z.val = 969 := by
  unfold pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW
  obtain ⟨s,hs,vs⟩ := pair_value_aux_start23
  rw [hs]
  simp only [bind_ok]
  have h := usize_add_small10 s 9#usize (by simp [vs])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [vs])]
  simp [vs]

open aspis_statement.pool_v1 in
theorem occ_output26 :
    ∃ z, pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = ok z ∧ z.val = 970 := by
  unfold pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW
  obtain ⟨s,hs,vs⟩ := pair_value_aux_start23
  rw [hs]
  simp only [bind_ok]
  have h := usize_add_small10 s 10#usize (by simp [vs])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [vs])]
  simp [vs]

open aspis_statement.pool_v1 in
theorem occ_colend26 :
    ∃ z, pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok z ∧ z.val = 10 := by
  unfold pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END
  have h := usize_add_small10 pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START 8#usize
    (by simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START])]
  simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START]

open aspis_statement.pool_v1 in
theorem occupancy_true26 (t c : Usize) (hv : (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val < 10)) (x : Bool)
    (h : pair_tree_hiding.occupancy_aux_cell_is_used t c = ok x) : x = true := by
  unfold pair_tree_hiding.occupancy_aux_cell_is_used at h
  obtain ⟨zi,hzi,vzi⟩ := occ_input26
  obtain ⟨zo,hzo,vzo⟩ := occ_output26
  obtain ⟨ze,hze,vze⟩ := occ_colend26
  have hsel : pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN = ok ze := by
    unfold pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN
    exact hze
  simp only [hzi, hzo, hze, hsel, bind_ok, usize_eq_val24, UScalar.le_equiv, UScalar.lt_equiv, vzi, vzo, vze] at h
  split_ifs at h <;>
    first
    | (exfalso; omega)
    | (have hx := Result.ok_injective h
       subst hx
       first | rfl | (simp; omega))

open aspis_statement.pool_v1 in
theorem relation_used_true26 (platform : I1.PlatformWord64) (t c : Usize)
    (hv : ((t.val = 960 ∨ t.val = 962 ∨ t.val = 964) ∧ c.val ≤ 10) ∨ (t.val = 966 ∧ c.val < 3) ∨
      (t.val = 967 ∧ c.val < 2) ∨ (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val < 10)) (x : Bool)
    (h : pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 t c = ok x) : x = true := by
  have hc : c.val ≤ 10 := by omega
  have ht : 960 ≤ t.val := by omega
  by_cases hocc : (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val < 10)
  · unfold pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 at h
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
        exact occupancy_true26 t c hocc x h
      · simp only [ite_true] at h
        exact (Result.ok_injective h).symm
    · simp only [ite_true] at h
      exact (Result.ok_injective h).symm
  · have hcls : Cls24 t.val c.val := by
      unfold Cls24 Match24 Grp24
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
      · rcases h1 with h1 | h1 | h1
        · exact Or.inl ⟨0, by omega, h2, by rw [h1]; simp⟩
        · exact Or.inl ⟨1, by omega, h2, by rw [h1]; simp⟩
        · exact Or.inl ⟨2, by omega, h2, by rw [h1]; simp⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact absurd (Or.inl h) hocc
      · exact absurd (Or.inr h) hocc
    exact relation_used_true24 platform t c hcls ht hc x h

open aspis_statement.pool_v1 in
theorem forest_aux_true26 (platform : I1.PlatformWord64) (r c : Usize) (hu : CopyUsed26 r.val c.val)
    (hr : 912 ≤ r.val) (x : Bool)
    (h : pair_forest_hiding.forest_aux_cell_is_used r c = ok x) : x = true := by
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
  by_cases hlt : r.val < 1008
  · have p2 : r < z1 := by simp [UScalar.lt_equiv, vz1]; omega
    simp only [p2, ite_true] at h
    have hex : ∃ l, l < 24 ∧ PMatch26 l r.val c.val :=
      path_match_ex26 _ _ hr hlt (by unfold CopyUsed26 at hu; omega)
    exact forest_path_used26 platform r c hex x h
  · have n2 : ¬ r < z1 := by simp [UScalar.lt_equiv, vz1]; omega
    simp only [n2, ite_false] at h
    simp only [lift, bind_ok] at h
    have hm := wrap_mul_small platform 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
      (by simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
    have hmv : (Usize.wrapping_mul 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 48 := by
      rw [hm]; simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
    have hs := wrap_sub_small platform r (Usize.wrapping_mul 3#usize pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS)
      (by rw [hmv]; omega)
    rw [hmv] at hs
    apply relation_used_true26 platform _ c _ x h
    rw [hs]
    unfold CopyUsed26 at hu
    omega

open aspis_statement.pool_v1 in
theorem copy_not_free26 (platform : I1.PlatformWord64) (r c : Usize) (hu : CopyUsed26 r.val c.val)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  replace h := ForestRelFreeS7Core.old_of_new _ _ h
  unfold ForestRelFreeS7Core.oldBody at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  by_cases hr : r.val < 912
  · have hb1 := forest_poseidon_row_true26 platform r hr b hb
    subst hb1
    simp only [ite_true] at h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    have vi := rem_read r pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS i
      (by simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]) hi
    have e := Result.ok_injective h
    simp [UScalar.le_equiv, pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1,
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS] at e vi
    unfold CopyUsed26 at hu
    omega
  · have hb0 := forest_poseidon_row_false24 platform r (by omega) b hb
    subst hb0
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
    have := forest_aux_true26 platform r c hu (by omega) b1 hb1
    subst this
    simp at h

theorem copy_not_elig26 (platform : I1.PlatformWord64) (c r : Nat) (hu : CopyUsed26 r c) : ¬ Elig24 c r := by
  rintro ⟨ru, cu, hru, hcu, hfree⟩
  exact copy_not_free26 platform ru cu (by rw [hru, hcu]; exact hu) hfree

#print axioms occupancy_true26
#print axioms relation_used_true26
#print axioms forest_aux_true26
#print axioms copy_not_free26
#print axioms copy_not_elig26
end I2
