import R2LGlueMaskCellPred
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding
attribute [local instance] Classical.propDecidable

/-!
# Frozen `pin3` Relation-Free Mask Cells Count (`3773`)

Uses `pool_v1_pair_forest_relation_free_mask_cell_v1_eq` (`R2LGlueMaskCellPred`) and symbolic
region counting (`2736 + 936 + 101 = 3773`) to prove:
`pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells) ∧ cells.val.length = 3773`.
-/

private theorem count_poseidon_rows (k : Nat) :
    (List.range (16 * k)).countP (fun r => decide (r % 16 ≥ 13)) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : List.range (16 * (k + 1)) = List.range (16 * k) ++ List.range' (16 * k) 16 := by
      rw [show 16 * (k + 1) = 16 * k + 16 by omega, List.range_add, List.range'_eq_map_range]
    rw [hsplit, List.countP_append, ih]
    have hblk : (List.range' (16 * k) 16).countP (fun r => decide (r % 16 ≥ 13)) = 3 := by
      rw [List.range'_eq_map_range, List.countP_map]
      have hmod : ∀ j : Nat, (16 * k + j) % 16 = j % 16 := fun j => by omega
      simp only [Function.comp_def, hmod]
      decide
    rw [hblk]; omega

private theorem count_path_aux_rows (c : Nat) (k : Nat) :
    (List.range' 912 (16 * k)).countP (fun r => !forestPathAuxUsedNat r c) =
      k * (if c > 8 then 12 else 8) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : List.range' 912 (16 * (k + 1)) =
        List.range' 912 (16 * k) ++ List.range' (912 + 16 * k) 16 := by
      rw [show 16 * (k + 1) = 16 * k + 16 by omega]
      simpa using (List.range'_append (s := 912) (m := 16 * k) (n := 16) (step := 1)).symm
    rw [hsplit, List.countP_append, ih]
    have hblk : (List.range' (912 + 16 * k) 16).countP (fun r => !forestPathAuxUsedNat r c) =
        if c > 8 then 12 else 8 := by
      rw [List.range'_eq_map_range, List.countP_map]
      have hmod : ∀ j : Nat, (912 + 16 * k + j) % 16 = j % 16 := fun j => by omega
      simp only [Function.comp_def, forestPathAuxUsedNat, hmod]
      by_cases hc8 : c ≤ 8
      · have hgt : ¬ (c > 8) := by omega
        simp only [hc8, hgt, decide_true, ↓reduceIte, Bool.and_true]
        decide
      · have hgt : c > 8 := by omega
        simp only [hc8, hgt, decide_false, ↓reduceIte, Bool.and_false, Bool.false_or]
        decide
    rw [hblk]
    split_ifs <;> omega

private theorem count_col_free (c : Nat) (hc : c < 16) :
    (List.range 1024).countP (fun r => forestCellFreeNat r c) =
      171 + 6 * (if c > 8 then 12 else 8) +
        (List.range' 1008 16).countP (fun r => !valueFeeAuxUsedNat r c) := by
  have h1 : List.range 1024 = List.range 912 ++ List.range' 912 96 ++ List.range' 1008 16 := by
    rw [show (1024 : Nat) = 1008 + 16 by rfl, List.range_add,
      show (1008 : Nat) = 912 + 96 by rfl, List.range_add]
    simp only [List.range'_eq_map_range]
  rw [h1, List.countP_append, List.countP_append]
  have hp1 : (List.range 912).countP (fun r => forestCellFreeNat r c) = 171 := by
    have hcongr : ∀ r ∈ List.range 912, forestCellFreeNat r c = decide (r % 16 ≥ 13) := by
      intro r hr; rw [List.mem_range] at hr; simp [forestCellFreeNat, hr]
    rw [List.countP_congr (fun r hr => by rw [hcongr r hr])]
    simpa using count_poseidon_rows 57
  have hp2 : (List.range' 912 96).countP (fun r => forestCellFreeNat r c) =
      6 * (if c > 8 then 12 else 8) := by
    have hcongr : ∀ r ∈ List.range' 912 96, forestCellFreeNat r c = !forestPathAuxUsedNat r c := by
      intro r hr; rw [List.mem_range'] at hr; rcases hr with ⟨i, hi, rfl⟩
      simp only [forestCellFreeNat, show ¬ (912 + 1 * i < 912) by omega,
        show 912 + 1 * i < 1008 by omega, ↓reduceIte]
    rw [List.countP_congr (fun r hr => by rw [hcongr r hr])]
    simpa using count_path_aux_rows c 6
  have hp3 : (List.range' 1008 16).countP (fun r => forestCellFreeNat r c) =
      (List.range' 1008 16).countP (fun r => !valueFeeAuxUsedNat r c) := by
    apply List.countP_congr
    intro r hr; rw [List.mem_range'] at hr; rcases hr with ⟨i, hi, rfl⟩
    simp only [forestCellFreeNat, show ¬ (1008 + 1 * i < 912) by omega,
      show ¬ (1008 + 1 * i < 1008) by omega, ↓reduceIte]
  rw [hp1, hp2, hp3]

private theorem sum_value_fee_free :
    ((List.range 16).map (fun c =>
      (List.range' 1008 16).countP (fun r => !valueFeeAuxUsedNat r c))).sum = 101 := by
  decide

private theorem sum_all_free_cells :
    ((List.range 16).map (fun c =>
      (List.range 1024).countP (fun r => forestCellFreeNat r c))).sum = 3773 := by
  have hcongr : (List.range 16).map (fun c =>
      (List.range 1024).countP (fun r => forestCellFreeNat r c)) =
      (List.range 16).map (fun c =>
        171 + 6 * (if c > 8 then 12 else 8) +
          (List.range' 1008 16).countP (fun r => !valueFeeAuxUsedNat r c)) := by
    apply List.map_congr_left
    intro c hc; rw [List.mem_range] at hc; exact count_col_free c hc
  rw [hcongr]
  have hsplit : ∀ (l : List Nat) (f g : Nat → Nat),
      (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [hsplit, sum_value_fee_free]
  have hfirst : ((List.range 16).map (fun c => 171 + 6 * (if c > 8 then 12 else 8))).sum = 3672 := by
    decide
  rw [hfirst]

private theorem mask_cells_inner_loop_ok (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (col : Usize) (hc : col.val < 16) :
    ∀ n (s : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      s.val + n = 1024 → cells.val.length + n < 1000000 →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
          { start := s, «end» := 1024#usize } cells col = ok cells' ∧
        cells'.val.length = cells.val.length +
          (List.range' s.val n).countP (fun r => forestCellFreeNat r col.val) := by
  intro n
  induction n with
  | zero =>
    intro s cells hs _
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
        { start := s, «end» := 1024#usize } cells = ok (ControlFlow.done cells) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
      rw [glue_range_next_ge s 1024#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    refine ⟨cells, ?_, by simp⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro s cells hs hlen
    obtain ⟨s', hs'v, hnext⟩ := glue_range_next_lt platform s 1024#usize (by simp; omega) (by simp)
    have hcell := pool_v1_pair_forest_relation_free_mask_cell_v1_eq platform anyR pairEq s col
      (by omega) hc
    have hrange : List.range' s.val (m + 1) = s.val :: List.range' s'.val m := by
      rw [List.range'_succ, hs'v]
    by_cases hf : forestCellFreeNat s.val col.val = true
    · have hpush : ∃ cells1,
          alloc.vec.Vec.push cells
            ({ row := UScalar.cast .U16 s, column := UScalar.cast .U8 col } :
              aspis_statement.trace_v4.TraceCell) = ok cells1 ∧
          cells1.val.length = cells.val.length + 1 := by
        have hle : cells.val.length + 1 ≤ Usize.max :=
          PlatformWord.le_usize_max_of_lt_2_32 (by omega)
        unfold alloc.vec.Vec.push
        simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
        exact ⟨_, rfl, by simp⟩
      obtain ⟨cells1, hpush, hlen1⟩ := hpush
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells1)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hf]; simp only [bind_tc_eq, bind_ok, ↓reduceIte, lift]
        rw [hpush]; simp only [bind_tc_eq, bind_ok]
      obtain ⟨cells', hrec, hlen'⟩ := ih s' cells1 (by omega) (by omega)
      refine ⟨cells', ?_, ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · rw [hrange, List.countP_cons, hf, hlen', hlen1]; simp; omega
    · have hff : forestCellFreeNat s.val col.val = false := Bool.eq_false_iff.mpr hf
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hff]; simp only [bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨cells', hrec, hlen'⟩ := ih s' cells (by omega) (by omega)
      refine ⟨cells', ?_, ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · rw [hrange, List.countP_cons, hff, hlen']; simp

private theorem mask_cells_outer_loop_ok (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver) :
    ∀ n (s : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      s.val + n = 16 → cells.val.length + 1024 * n < 1000000 →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
          { start := s, «end» := 16#usize } cells = ok cells' ∧
        cells'.val.length = cells.val.length +
          ((List.range' s.val n).map (fun c =>
            (List.range 1024).countP (fun r => forestCellFreeNat r c))).sum := by
  intro n
  induction n with
  | zero =>
    intro s cells hs _
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
        { start := s, «end» := 16#usize } cells = ok (ControlFlow.done cells) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
      rw [glue_range_next_ge s 16#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    refine ⟨cells, ?_, by simp⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro s cells hs hlen
    obtain ⟨s', hs'v, hnext⟩ := glue_range_next_lt platform s 16#usize (by simp; omega) (by simp)
    obtain ⟨cells1, hinner, hlen1⟩ := mask_cells_inner_loop_ok platform anyR pairEq s (by omega)
      1024 0#usize cells (by simp) (by omega)
    have h0 : List.range' (0#usize).val 1024 = List.range 1024 := by
      rw [show (0#usize).val = 0 from rfl, ← List.range_eq_range']
    rw [h0] at hlen1
    have hle1024 : (List.range 1024).countP (fun r => forestCellFreeNat r s.val) ≤ 1024 := by
      calc (List.range 1024).countP _ ≤ (List.range 1024).length := List.countP_le_length
        _ = 1024 := by simp
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
        { start := s, «end» := 16#usize } cells =
        ok (ControlFlow.cont ({ start := s', «end» := 16#usize }, cells1)) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
      rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      rw [glue_const_trace_rows platform]; simp only [bind_tc_eq, bind_ok]
      rw [hinner]; simp only [bind_tc_eq, bind_ok]
    obtain ⟨cells', hrec, hlen'⟩ := ih s' cells1 (by omega) (by omega)
    refine ⟨cells', ?_, ?_⟩
    · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
      exact hrec
    · have hrange : List.range' s.val (m + 1) = s.val :: List.range' s'.val m := by
        rw [List.range'_succ, hs'v]
      rw [hrange, List.map_cons, List.sum_cons, hlen', hlen1]
      omega

/-- Frozen `pin3` `pool_v1_pair_forest_relation_free_mask_cells_v1` succeeds and returns
a vector of exact length `3773` (down by `30` from old-format `3803` due to the `30`
`fee_conservation.is_partial_bit_cell` cells). -/
theorem forest_relation_free_mask_cells_ok (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver) :
    ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells) ∧
      cells.val.length = 3773 := by
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  obtain ⟨cells, hloop, hlen⟩ := mask_cells_outer_loop_ok platform anyR pairEq
    16 0#usize (alloc.vec.Vec.new aspis_statement.trace_v4.TraceCell) (by simp) (by simp)
  refine ⟨cells, ?_, ?_⟩
  · unfold pool_v1_pair_forest_relation_free_mask_cells_v1 POOL_V1_PAIR_TRACE_COLUMNS
    rw [hsched]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hloop]
    simp [bind_tc_eq, bind_ok]
  · rw [hlen, show (alloc.vec.Vec.new aspis_statement.trace_v4.TraceCell).val.length = 0 from rfl,
      Nat.zero_add, show (0#usize).val = 0 from rfl, ← List.range_eq_range', sum_all_free_cells]

#print axioms forest_relation_free_mask_cells_ok

end PTOP.R2L.Glue
