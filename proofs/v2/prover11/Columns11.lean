import Count11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open aspis_statement.trace_v4

theorem count_all (lib : AnySpec) (n i : ℕ) (v : Vec TraceCell)
    (stop : i + n = 16) (room : v.val.length + 1024*n ≤ 16384)
    {k} (e : countColumns n i = some k) :
    ∃ w, pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
      ⟨idx i,16#usize⟩ v = ok w ∧ w.val.length = v.val.length + k := by
  induction n generalizing i v k with
  | zero =>
    have hk : k = 0 := (Option.some.inj e).symm
    subst k
    refine ⟨v,?_,rfl⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
    rw [loop]
    dsimp only [pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body]
    rw [next_eq,next,ite_eq_right (show ¬ (idx i).val < (16#usize).val by
      rw [idx_val (by omega)]; change ¬ i < 16; omega),bind_ok]
    exact bind_ok _ _
  | succ n ih =>
    have lt : i < 16 := by omega
    rw [countColumns] at e
    cases eb : countCells (idx i) 1024 0 with
    | none => rw [eb] at e; cases e
    | some b =>
      rw [eb] at e
      cases et : countColumns n (i+1) with
      | none => simp [et] at e
      | some m =>
        have ek : k = b + m := by simpa [et] using e.symm
        subst k
        obtain ⟨u,run,lu,bu⟩ := count_column lib (idx i) 1024 0 v rfl (by omega) eb
        obtain ⟨w,hw,l⟩ := ih (i+1) u (by omega) (by omega) et
        refine ⟨w,?_,by omega⟩
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
        rw [loop]
        dsimp only [pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body]
        rw [next_eq,next,ite_eq_left (show (idx i).val < (16#usize).val by
          rw [idx_val (by omega)]; exact lt),step_idx (by omega),bind_ok]
        change Aeneas.Std.bind (Aeneas.Std.bind POOL_V1_PAIR_TRACE_ROWS (fun stop =>
          Aeneas.Std.bind (pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
            ⟨idx 0,stop⟩ v (idx i)) (fun z =>
            ok (cont ((⟨idx (i+1),16#usize⟩ : core.ops.range.Range Usize),z))))) _ = _
        rw [trace_rows,bind_ok,run,bind_ok,bind_ok]
        simpa only [pool_v1_pair_forest_relation_free_mask_cells_v1_loop0,
          pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body,trace_rows] using hw

#print axioms count_all
end
end V2.Prover11
