import CompilerRowFrameFree24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The forest path-aux rows `913 + 4 l` (columns 0..8) and `914 + 4 l` (all columns), `l < 24`. -/
def PMatch26 (l row col : Nat) : Prop := (row = 913+4*l ∧ col ≤ 8) ∨ row = 914+4*l

/-- Cells that the copy tuples read, classified by the region of the trace they live in: Poseidon rows
whose local row is below the padding start (13), forest path-aux rows, and value / occupancy aux rows. -/
def CopyUsed26 (r c : Nat) : Prop :=
  c < 16 ∧ r < 1024 ∧
  ((r < 912 ∧ r % 16 < 13) ∨
   (912 ≤ r ∧ r < 1008 ∧ ((r % 4 = 1 ∧ c ≤ 8) ∨ r % 4 = 2)) ∨
   (1008 ≤ r ∧ ((c ≤ 10 ∧ (r = 1008 ∨ r = 1010 ∨ r = 1012)) ∨ (r = 1014 ∧ c < 3) ∨ (r = 1015 ∧ c < 2) ∨
     (r = 1017 ∧ c ≤ 10) ∨ (r = 1018 ∧ c < 10))))

theorem path_match_ex26 (r c : Nat) (h1 : 912 ≤ r) (h2 : r < 1008) (h : (r % 4 = 1 ∧ c ≤ 8) ∨ r % 4 = 2) :
    ∃ l, l < 24 ∧ PMatch26 l r c := by
  rcases h with ⟨a, b⟩ | a
  · exact ⟨(r - 913) / 4, by omega, Or.inl ⟨by omega, b⟩⟩
  · exact ⟨(r - 914) / 4, by omega, Or.inr (by omega)⟩

theorem forest_poseidon_row_true26 (platform : I1.PlatformWord64) (r : Usize) (hr : r.val < 912) (x : Bool)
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

theorem forest_path_body26 (platform : I1.PlatformWord64) (row col : Usize)
    (hex : ∃ l, l < 24 ∧ PMatch26 l row.val col.val)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 24) (hs : iter.start.val ≤ 24)
    (hnot : ∀ l, l < iter.start.val → ¬ PMatch26 l row.val col.val) :
    I1.Returns (fun r => match r with
      | .cont iter' => iter'.end.val = 24 ∧ iter'.start.val ≤ 24 ∧
          ∀ l, l < iter'.start.val → ¬ PMatch26 l row.val col.val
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
    have cont : ¬ PMatch26 iter.start.val row.val col.val →
        (iter1.end.val = 24 ∧ iter1.start.val ≤ 24 ∧ ∀ l, l < iter1.start.val → ¬ PMatch26 l row.val col.val) := by
      intro hn
      refine ⟨by rw [he1]; exact he, by omega, ?_⟩
      intro l hl
      by_cases hls : l < iter.start.val
      · exact hnot l hls
      · have : l = iter.start.val := by omega
        rw [this]; exact hn
    split_ifs at hr <;> cases Result.ok_injective hr <;>
      first | rfl | exact cont (by intro hm; unfold PMatch26 at hm; omega)

theorem forest_path_used26 (platform : I1.PlatformWord64) (row col : Usize)
    (hex : ∃ l, l < 24 ∧ PMatch26 l row.val col.val) (x : Bool)
    (h : aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used row col = ok x) : x = true := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used
    aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop at h
  exact I1.loop_return_invariant
    (fun iter1 => aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body row col iter1)
    (fun iter => iter.end.val = 24 ∧ iter.start.val ≤ 24 ∧ ∀ l, l < iter.start.val → ¬ PMatch26 l row.val col.val)
    (fun b => b = true)
    (by
      intro iter hi r hr
      have key := forest_path_body26 platform row col hex iter hi.1 hi.2.1 hi.2.2 r hr
      cases r <;> exact key)
    {start := 0#usize, «end» := aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1}
    ⟨by simp [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1], by simp,
      by intro v hv; simp at hv⟩ x h

#print axioms forest_poseidon_row_true26
#print axioms forest_path_used26
end I2
