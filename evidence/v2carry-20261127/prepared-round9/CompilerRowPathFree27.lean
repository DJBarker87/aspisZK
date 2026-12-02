import CompilerRowFrameFree24
import CompilerRowFrameInventory24
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
/- Region classification of the cells the copy tuples, the path lanes and the occupancy lanes read, and the
   fact that none of them is mask-eligible (`pool_v1_pair_forest_relation_free_mask_cell_v1` is never `ok true` there).  The statements and
   proofs are those of the copy branch (CompilerRowCopyFrame26 / CompilerRowCopyFrameFree26 on branch
   codex/pv-i3b-20261118), renamed with suffix 27 so that both branches can be merged. -/
/-- The forest path-aux rows `913 + 4 l` (columns 0..8) and `914 + 4 l` (all columns), `l < 24`. -/
def PMatch27 (l row col : Nat) : Prop := (row = 913+4*l ∧ col ≤ 8) ∨ row = 914+4*l

/-- Cells that the copy tuples read, classified by the region of the trace they live in: Poseidon rows
whose local row is below the padding start (13), forest path-aux rows, and value / occupancy aux rows. -/
def CopyUsed27 (r c : Nat) : Prop :=
  c < 16 ∧ r < 1024 ∧
  ((r < 912 ∧ r % 16 < 13) ∨
   (912 ≤ r ∧ r < 1008 ∧ ((r % 4 = 1 ∧ c ≤ 8) ∨ r % 4 = 2)) ∨
   (1008 ≤ r ∧ ((c ≤ 10 ∧ (r = 1008 ∨ r = 1010 ∨ r = 1012)) ∨ (r = 1014 ∧ c < 3) ∨ (r = 1015 ∧ c < 2) ∨
     (r = 1017 ∧ c ≤ 10) ∨ (r = 1018 ∧ c < 10))))

theorem path_match_ex27 (r c : Nat) (h1 : 912 ≤ r) (h2 : r < 1008) (h : (r % 4 = 1 ∧ c ≤ 8) ∨ r % 4 = 2) :
    ∃ l, l < 24 ∧ PMatch27 l r c := by
  rcases h with ⟨a, b⟩ | a
  · exact ⟨(r - 913) / 4, by omega, Or.inl ⟨by omega, b⟩⟩
  · exact ⟨(r - 914) / 4, by omega, Or.inr (by omega)⟩

theorem forest_poseidon_row_true27 (platform : I1.PlatformWord64) (r : Usize) (hr : r.val < 912) (x : Bool)
    (h : aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row r = ok x) : x = true := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row at h
  have hm := wrap_mul_small platform aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    (by simp [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
  have hv : (Usize.wrapping_mul aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 912 := by
    rw [hm]; simp [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  simp only [lift, bind_ok] at h
  have e := Result.ok_injective h
  rw [← e]
  simp only [decide_eq_true_eq, UScalar.lt_equiv, hv]
  omega

theorem forest_path_body27 (platform : I1.PlatformWord64) (row col : Usize)
    (hex : ∃ l, l < 24 ∧ PMatch27 l row.val col.val)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 24) (hs : iter.start.val ≤ 24)
    (hnot : ∀ l, l < iter.start.val → ¬ PMatch27 l row.val col.val) :
    I1.Returns (fun r => match r with
      | .cont iter' => iter'.end.val = 24 ∧ iter'.start.val ≤ 24 ∧
          ∀ l, l < iter'.start.val → ¬ PMatch27 l row.val col.val
      | .done b => b = true)
      (aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body row col iter) := by
  intro r hr
  unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body at hr
  obtain ⟨⟨o,iter1⟩,hnext,hr⟩ := I1.bind_returns _ _ _ hr
  cases o with
  | none =>
    have hst := I3.bounded_next_none 24 (by omega) iter iter1 he hs hnext
    obtain ⟨l,hl,hm⟩ := hex
    exact absurd hm (hnot l (by omega))
  | some value =>
    obtain ⟨hk,hs1,he1,hlt⟩ := I3.bounded_next_some 24 (by omega) iter iter1 value he hs hnext
    have hvk : value.val = iter.start.val := by rw [hk]
    obtain ⟨base,hbase,vb⟩ := forest_base9 platform value (by omega)
    simp only [Aeneas.Std.uncurry, hbase, bind_ok] at hr
    have hbv : base.val = 913 + 4*iter.start.val := by unfold pathRow at vb; omega
    have hb1 : (Usize.wrapping_add base 1#usize).val = 914 + 4*iter.start.val := by
      rw [wrap_add_small platform base 1#usize (by simp; omega)]; simp; omega
    have h8 : (8#usize).val = 8 := by simp
    simp only [lift, bind_ok] at hr
    simp only [usize_eq_val24, UScalar.le_equiv, hbv, hb1, h8] at hr
    have cont : ¬ PMatch27 iter.start.val row.val col.val →
        (iter1.end.val = 24 ∧ iter1.start.val ≤ 24 ∧ ∀ l, l < iter1.start.val → ¬ PMatch27 l row.val col.val) := by
      intro hn
      refine ⟨by rw [he1]; exact he, by omega, ?_⟩
      intro l hl
      by_cases hls : l < iter.start.val
      · exact hnot l hls
      · have : l = iter.start.val := by omega
        rw [this]; exact hn
    split_ifs at hr <;> cases Result.ok_injective hr <;>
      first | rfl | exact cont (by intro hm; unfold PMatch27 at hm; omega)

theorem forest_path_used27 (platform : I1.PlatformWord64) (row col : Usize)
    (hex : ∃ l, l < 24 ∧ PMatch27 l row.val col.val) (x : Bool)
    (h : aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used row col = ok x) : x = true := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used
    aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop at h
  exact I1.loop_return_invariant
    (fun iter1 => aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body row col iter1)
    (fun iter => iter.end.val = 24 ∧ iter.start.val ≤ 24 ∧ ∀ l, l < iter.start.val → ¬ PMatch27 l row.val col.val)
    (fun b => b = true)
    (by
      intro iter hi r hr
      have key := forest_path_body27 platform row col hex iter hi.1 hi.2.1 hi.2.2 r hr
      cases r <;> exact key)
    {start := 0#usize, «end» := aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1}
    ⟨by simp [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1], by simp,
      by intro v hv; simp at hv⟩ x h


open aspis_statement.pool_v1 in
theorem occ_input27 :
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
theorem occ_output27 :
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
theorem occ_colend27 :
    ∃ z, pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok z ∧ z.val = 10 := by
  unfold pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END
  have h := usize_add_small10 pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START 8#usize
    (by simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START])]
  simp [pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START]

open aspis_statement.pool_v1 in
theorem occupancy_true27 (t c : Usize) (hv : (t.val = 969 ∧ c.val ≤ 10) ∨ (t.val = 970 ∧ c.val < 10)) (x : Bool)
    (h : pair_tree_hiding.occupancy_aux_cell_is_used t c = ok x) : x = true := by
  unfold pair_tree_hiding.occupancy_aux_cell_is_used at h
  obtain ⟨zi,hzi,vzi⟩ := occ_input27
  obtain ⟨zo,hzo,vzo⟩ := occ_output27
  obtain ⟨ze,hze,vze⟩ := occ_colend27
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
theorem relation_used_true27 (platform : I1.PlatformWord64) (t c : Usize)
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
        exact occupancy_true27 t c hocc x h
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
theorem forest_aux_true27 (platform : I1.PlatformWord64) (r c : Usize) (hu : CopyUsed27 r.val c.val)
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
    have hex : ∃ l, l < 24 ∧ PMatch27 l r.val c.val :=
      path_match_ex27 _ _ hr hlt (by unfold CopyUsed27 at hu; omega)
    exact forest_path_used27 platform r c hex x h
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
    apply relation_used_true27 platform _ c _ x h
    rw [hs]
    unfold CopyUsed27 at hu
    omega

open aspis_statement.pool_v1 in
theorem copy_not_free27 (platform : I1.PlatformWord64) (r c : Usize) (hu : CopyUsed27 r.val c.val)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  replace h := ForestRelFreeS7Core.old_of_new _ _ h
  unfold ForestRelFreeS7Core.oldBody at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  by_cases hr : r.val < 912
  · have hb1 := forest_poseidon_row_true27 platform r hr b hb
    subst hb1
    simp only [ite_true] at h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    have vi := rem_read r pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS i
      (by simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]) hi
    have e := Result.ok_injective h
    simp [UScalar.le_equiv, pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1,
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS] at e vi
    unfold CopyUsed27 at hu
    omega
  · have hb0 := forest_poseidon_row_false24 platform r (by omega) b hb
    subst hb0
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
    have := forest_aux_true27 platform r c hu (by omega) b1 hb1
    subst this
    simp at h

theorem copy_not_elig27 (platform : I1.PlatformWord64) (c r : Nat) (hu : CopyUsed27 r c) : ¬ Elig24 c r := by
  rintro ⟨ru, cu, hru, hcu, hfree⟩
  exact copy_not_free27 platform ru cu (by rw [hru, hcu]; exact hu) hfree


#print axioms copy_not_elig27
end I2
