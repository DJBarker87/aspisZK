import CompilerRowPadActive26e
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩

theorem vec_push_read26 {α : Type} (v : alloc.vec.Vec α) (x : α) (v' : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have := Result.ok_injective h
    rw [← this]
    simp only [alloc.vec.Vec.from,List.concat_eq_append]
    exact Slice.from_val _ _
  · simp at h

theorem vec_index_read26 (v : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (i : Usize) (x : PoolV1PairCopyRowLinkV1)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1) v i = ok x) :
    x = v.val[i.val]! := by
  unfold alloc.vec.Vec.index at h
  simp [core.slice.index.SliceIndexUsizeSlice] at h
  exact slice_index_read26 v.slice i x h

theorem vec_len_val26 {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  first | exact alloc.vec.Vec.len_val v | simp [alloc.vec.Vec.len] | simp

theorem active_rows_loop_cover26 (platform : I1.PlatformWord64)
    (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (rows rowsF : alloc.vec.Vec U16)
    (h : pool_v1_pair_forest_copy_active_rows_v1_loop schedule rows 0#usize = ok rowsF) :
    ∀ j, j < schedule.val.length → (schedule.val[j]!).producer_row ∈ rowsF.val ∧
      (schedule.val[j]!).consumer_row ∈ rowsF.val := by
  unfold pool_v1_pair_forest_copy_active_rows_v1_loop at h
  have key := I1.loop_return_invariant
    (fun p => pool_v1_pair_forest_copy_active_rows_v1_loop.body schedule p.1 p.2)
    (fun p => p.2.val ≤ schedule.val.length ∧ ∀ j, j < p.2.val →
      (schedule.val[j]!).producer_row ∈ p.1.val ∧ (schedule.val[j]!).consumer_row ∈ p.1.val)
    (fun r => ∀ j, j < schedule.val.length → (schedule.val[j]!).producer_row ∈ r.val ∧
      (schedule.val[j]!).consumer_row ∈ r.val)
    (by
      rintro ⟨rs,idx⟩ ⟨hle,hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold pool_v1_pair_forest_copy_active_rows_v1_loop.body at hr
      by_cases hlt : idx < alloc.vec.Vec.len schedule
      · have hlt' : idx.val < schedule.val.length := by
          have := (UScalar.lt_equiv idx (alloc.vec.Vec.len schedule)).mp hlt
          rw [vec_len_val26] at this; exact this
        simp only [hlt,ite_true] at hr
        obtain ⟨p,hp,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rs1,h1,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rs2,h2,hr⟩ := I1.bind_returns _ _ _ hr
        try simp only [lift,bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have ep := vec_index_read26 schedule idx p hp
        have v1 := vec_push_read26 rs _ rs1 h1
        have v2 := vec_push_read26 rs1 _ rs2 h2
        have hw : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
          rw [Usize.wrapping_add_val_eq]
          have h3 : idx.val < (alloc.vec.Vec.len schedule).val := (UScalar.lt_equiv idx _).mp hlt
          have h4 : (alloc.vec.Vec.len schedule).val < Usize.size := by scalar_tac
          rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
        refine ⟨by rw [hw]; omega,?_⟩
        intro j hj
        rw [hw] at hj
        rw [v2,v1]
        by_cases hjl : j < idx.val
        · obtain ⟨a,b⟩ := hinv j hjl
          exact ⟨List.mem_append_left _ (List.mem_append_left _ a),List.mem_append_left _ (List.mem_append_left _ b)⟩
        · have : j = idx.val := by omega
          subst this
          rw [← ep]
          exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),List.mem_append_right _ (List.mem_singleton_self _)⟩
      · simp only [hlt,ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro j hj
        have : schedule.val.length ≤ idx.val := by
          have h3 : ¬ idx.val < (alloc.vec.Vec.len schedule).val := fun h4 => hlt ((UScalar.lt_equiv idx _).mpr h4)
          rw [vec_len_val26] at h3; omega
        exact hinv j (by omega))
    (rows,0#usize) ⟨Nat.zero_le _,by intro j hj; exact absurd hj (by simp)⟩ rowsF h
  exact key

#print axioms vec_push_read26
#print axioms vec_index_read26
#print axioms active_rows_loop_cover26
end I3
