import R2LGlueMaskOrder
import R2LGlueApplyTotal
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis PVQM31 Classical
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_prover.state_only_hiding
open PTOP.R2L PTOP.R2L.Material
attribute [local instance] Classical.propDecidable
local instance : Inhabited aspis_statement.trace_v4.TraceCell := ⟨{ column := 0#u8, row := 0#u16 }⟩

/-!
# Exact Pointwise Values of `apply_pool_v1_pair_forest_mask_material_v1`

Proves:
1. `forest_relation_free_mask_cells_list_eq`: `cellsV` is literally `emittedMaskCellsList`
   (element-by-element `(column.val, row.val) = (emittedMaskCell j).1.val, (emittedMaskCell j).2.val`).
2. `inactive_dependent_rows_eq_emittedDepRow`: `deps[l]! = some d` with `d.val = (emittedDepRow l).val`.
3. `add_cell_masks_loop_vals`: exact `absM31` values after adding all 3773 mask cells.
4. `balance_trace_columns_preserves_ne`: balancing only overwrites `emittedDepRow l`.
5. `apply_pool_v1_mask_material_vals`: exact pointwise `absM31` values of `noised.c1[l][r]`
   for all `l : Fin 16` and `r : Fin 1024` with `r ≠ emittedDepRow l`.
-/

/-! ## 1. `cellsV` equals `emittedMaskCellsList` -/

private theorem mask_cells_inner_loop_list (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (col : Usize) (hcol : col.val < 16) :
    ∀ n (s : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      s.val + n = 1024 → cells.val.length + n < 1000000 →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
          { start := s, «end» := 1024#usize } cells col = ok cells' ∧
        cells'.val.map (fun tc => (tc.column.val, tc.row.val)) =
          cells.val.map (fun tc => (tc.column.val, tc.row.val)) ++
            ((List.range' s.val n).filter (fun r => forestCellFreeNat r col.val)).map (fun r => (col.val, r)) := by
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
    have hcell := pool_v1_pair_forest_relation_free_mask_cell_v1_eq platform anyR pairEq
      s col (by omega) hcol
    have hrange : List.range' s.val (m + 1) = s.val :: List.range' s'.val m := by
      rw [List.range'_succ, hs'v]
    by_cases hf : forestCellFreeNat s.val col.val = true
    · let tc : aspis_statement.trace_v4.TraceCell :=
        { column := UScalar.cast .U8 col, row := UScalar.cast .U16 s }
      have hpush : ∃ cells1, alloc.vec.Vec.push cells tc = ok cells1 ∧
          cells1.val = cells.val ++ [tc] := by
        have hle : cells.val.length + 1 ≤ Usize.max :=
          PlatformWord.le_usize_max_of_lt_2_32 (by omega)
        unfold alloc.vec.Vec.push
        simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
        exact ⟨_, rfl, by simp⟩
      obtain ⟨cells1, hpush_ok, hcells1_val⟩ := hpush
      have htc_col : tc.column.val = col.val := by
        change (BitVec.setWidth 8 col.bv).toNat = col.val
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega : col.val < 2 ^ 8)
      have htc_row : tc.row.val = s.val := by
        change (BitVec.setWidth 16 s.bv).toNat = s.val
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega : s.val < 2 ^ 16)
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells1)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hf]; simp only [bind_tc_eq, bind_ok, ↓reduceIte, lift]
        rw [hpush_ok]; simp only [bind_tc_eq, bind_ok]
      have hlen1 : cells1.val.length = cells.val.length + 1 := by rw [hcells1_val]; simp
      obtain ⟨cells', hrec, hlist'⟩ := ih s' cells1 (by omega) (by omega)
      refine ⟨cells', ?_, ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · rw [hlist', hcells1_val, hrange, List.filter_cons, hf]
        simp [htc_col, htc_row, List.append_assoc]
    · have hff : forestCellFreeNat s.val col.val = false := Bool.eq_false_iff.mpr hf
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hff]; simp only [bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨cells', hrec, hlist'⟩ := ih s' cells (by omega) (by omega)
      refine ⟨cells', ?_, ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · rw [hlist', hrange, List.filter_cons, hff]; simp

private theorem mask_cells_outer_loop_list (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver) :
    ∀ n (s : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      s.val + n = 16 → cells.val.length + 1024 * n < 1000000 →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
          { start := s, «end» := 16#usize } cells = ok cells' ∧
        cells'.val.map (fun tc => (tc.column.val, tc.row.val)) =
          cells.val.map (fun tc => (tc.column.val, tc.row.val)) ++
            (List.range' s.val n).flatMap (fun c =>
              ((List.range 1024).filter (fun r => forestCellFreeNat r c)).map (fun r => (c, r))) := by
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
    obtain ⟨cells1, hinner, hlist1⟩ := mask_cells_inner_loop_list platform anyR pairEq s (by omega)
      1024 0#usize cells (by simp) (by omega)
    have h0 : List.range' (0#usize).val 1024 = List.range 1024 := by
      rw [show (0#usize).val = 0 from rfl, ← List.range_eq_range']
    rw [h0] at hlist1
    have hlen1 : cells1.val.length ≤ cells.val.length + 1024 := by
      have hlm := congrArg List.length hlist1
      simp only [List.length_map, List.length_append] at hlm
      have hle : ((List.range 1024).filter (fun r => forestCellFreeNat r s.val)).length ≤ 1024 := by
        calc _ ≤ (List.range 1024).length := List.length_filter_le _ _
          _ = 1024 := by simp
      omega
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
        { start := s, «end» := 16#usize } cells =
        ok (ControlFlow.cont ({ start := s', «end» := 16#usize }, cells1)) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
      rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      rw [glue_const_trace_rows platform]; simp only [bind_tc_eq, bind_ok]
      rw [hinner]; simp only [bind_tc_eq, bind_ok]
    obtain ⟨cells', hrec, hlist'⟩ := ih s' cells1 (by omega) (by omega)
    refine ⟨cells', ?_, ?_⟩
    · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
      exact hrec
    · have hrange : List.range' s.val (m + 1) = s.val :: List.range' s'.val m := by
        rw [List.range'_succ, hs'v]
      rw [hlist', hlist1, hrange, List.flatMap_cons, List.append_assoc]

theorem forest_relation_free_mask_cells_list_eq (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (hcells : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV)) :
    cellsV.val.map (fun tc => (tc.column.val, tc.row.val)) =
      emittedMaskCellsList.map (fun p => (p.1.val, p.2.val)) := by
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  obtain ⟨cells', hloop, hlist⟩ := mask_cells_outer_loop_list platform anyR pairEq
    16 0#usize (alloc.vec.Vec.new aspis_statement.trace_v4.TraceCell) (by simp) (by simp)
  have hok : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells') := by
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1 POOL_V1_PAIR_TRACE_COLUMNS
    rw [hsched]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hloop]; simp [bind_tc_eq, bind_ok]
  have heq : cellsV = cells' := by
    have h := ok.injEq.mp (hcells.symm.trans hok); cases h; rfl
  subst heq
  rw [hlist]
  have hnil : (alloc.vec.Vec.new aspis_statement.trace_v4.TraceCell).val = [] := rfl
  rw [hnil, List.map_nil, List.nil_append, show (0#usize).val = 0 from rfl, ← List.range_eq_range']
  unfold emittedMaskCellsList
  rw [List.map_flatMap]
  have hmap16 : (List.finRange 16).map Fin.val = List.range 16 := by
    apply List.ext_getElem <;> simp
  have hmap1024 : (List.finRange 1024).map Fin.val = List.range 1024 := by
    apply List.ext_getElem <;> simp
  rw [← hmap16, List.flatMap_map]
  congr 1
  funext c
  rw [List.map_map, ← hmap1024, List.filter_map, List.map_map]
  rfl

theorem cellsV_getElem_eq_emittedMaskCell (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (hcells : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV))
    (j : Fin 3773) :
    (cellsV.val[j.val]!).column.val = (emittedMaskCell j).1.val ∧
    (cellsV.val[j.val]!).row.val = (emittedMaskCell j).2.val := by
  have hlist := forest_relation_free_mask_cells_list_eq platform contents reserve72 anyR pairEq cellsV hcells
  have hlen : cellsV.val.length = 3773 := by
    have h := congrArg List.length hlist
    simp only [List.length_map, emittedMaskCellsList_length] at h
    exact h
  have hget := congrArg (fun l => l[j.val]?) hlist
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : j.val < cellsV.val.length),
      List.getElem?_map, List.getElem?_eq_getElem (by rw [emittedMaskCellsList_length]; exact j.isLt)] at hget
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
  rw [getElem!_pos cellsV.val j.val (by omega)]
  exact hget

/-! ## 2. `inactive_dependent_rows` equals `emittedDepRow` -/

private def DepMaxInv (cells : Slice aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize) (k : Nat) (deps : Array (Option Usize) 16#usize) : Prop :=
  ∀ col < 16,
    (∀ d, deps[col]! = some d →
      d.val < 1024 ∧ active.val[d.val]! = false ∧ forestCellFreeNat d.val col = true ∧
      ∀ j < k, (cells.val[j]!).column.val = col → active.val[(cells.val[j]!).row.val]! = false →
        (cells.val[j]!).row.val ≤ d.val) ∧
    (∀ j < k, (cells.val[j]!).column.val = col → active.val[(cells.val[j]!).row.val]! = false →
      deps[col]!.isSome = true)

private theorem inactive_dependent_rows_loop_max (platform : I1.PlatformWord64)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hlen : cells.val.length = 3773)
    (hcells : ∀ j : Fin 3773,
      (cells.val[j.val]!).column.val = (emittedMaskCell j).1.val ∧
      (cells.val[j.val]!).row.val = (emittedMaskCell j).2.val) :
    ∀ n (index : Usize) (deps : Array (Option Usize) 16#usize),
      index.val + n = 3773 → DepMaxInv cells active index.val deps →
      ∃ deps',
        inactive_dependent_rows_loop cells active deps index = ok deps' ∧
        DepMaxInv cells active 3773 deps' := by
  intro n
  induction n with
  | zero =>
    intro index deps hidx hinv
    have hge : ¬ index < Slice.len cells := by
      intro hlt; have := (UScalar.lt_equiv index (Slice.len cells)).mp hlt; simp [hlen] at this; omega
    refine ⟨deps, ?_, by rw [show index.val = 3773 by omega] at hinv; exact hinv⟩
    unfold inactive_dependent_rows_loop
    rw [loop]; unfold inactive_dependent_rows_loop.body
    simp [hge]
  | succ m ih =>
    intro index deps hidx hinv
    have hlt_nat : index.val < 3773 := by omega
    have hlt : index < Slice.len cells := (UScalar.lt_equiv index (Slice.len cells)).mpr (by simp [hlen]; omega)
    let tc := cells.val[index.val]!
    have hget : Slice.index_usize cells index = ok tc := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      simp [tc, getElem!_pos cells.val index.val (by omega)]
    have htc := hcells ⟨index.val, hlt_nat⟩
    have hcol_lt : tc.column.val < 16 := by rw [htc.1]; exact (emittedMaskCell ⟨index.val, hlt_nat⟩).1.isLt
    have hrow_lt : tc.row.val < 1024 := by rw [htc.2]; exact (emittedMaskCell ⟨index.val, hlt_nat⟩).2.isLt
    have hfree_tc : forestCellFreeNat tc.row.val tc.column.val = true := by
      rw [htc.1, htc.2]
      exact (mem_emittedMaskCellsList_iff _).mp (List.getElem_mem _)
    let rowU : Usize := core.convert.num.FromUsizeU16.from tc.row
    let colU : Usize := core.convert.num.FromUsizeU8.from tc.column
    have hrowU_val : rowU.val = tc.row.val := core.convert.num.FromUsizeU16.from_val_eq tc.row
    have hcolU_val : colU.val = tc.column.val := core.convert.num.FromUsizeU8.from_val_eq tc.column
    have h1024 : (1024#usize).val = 1024 := rfl
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
    have hget_a : Array.index_usize active rowU = ok active.val[tc.row.val]! := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, hrowU_val, List.getElem?_eq_getElem (by omega)]
      simp [getElem!_pos active.val tc.row.val (by omega)]
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      wrap_add_one_val platform index (by omega)
    have h16 : (16#usize).val = 16 := rfl
    have hd16 : deps.val.length = 16 := by rw [deps.property, h16]
    by_cases hact : active.val[tc.row.val]! = true
    · have hstep_ok : inactive_dependent_rows_step deps tc active = ok deps := by
        unfold inactive_dependent_rows_step
        simp only [lift, bind_ok]
        change (do let b ← Array.index_usize active rowU; if b then ok deps else Array.update deps colU (some rowU)) = ok deps
        rw [hget_a, hact]; simp only [bind_ok, ↓reduceIte]
      have hbody : inactive_dependent_rows_loop.body cells active deps index =
          ok (ControlFlow.cont (deps, Std.Usize.wrapping_add index 1#usize)) := by
        unfold inactive_dependent_rows_loop.body
        simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hstep_ok, lift]
      have hinv1 : DepMaxInv cells active (Std.Usize.wrapping_add index 1#usize).val deps := by
        rw [hstep_val]
        intro col hcol
        refine ⟨fun d hd => ?_, fun j hj hcj haj => ?_⟩
        · have ⟨hd1, hd2, hd3, hd4⟩ := (hinv col hcol).1 d hd
          refine ⟨hd1, hd2, hd3, fun j hj hcj haj => ?_⟩
          by_cases hje : j = index.val
          · subst hje; change active.val[tc.row.val]! = false at haj; rw [hact] at haj; cases haj
          · exact hd4 j (by omega) hcj haj
        · by_cases hje : j = index.val
          · subst hje; change active.val[tc.row.val]! = false at haj; rw [hact] at haj; cases haj
          · exact (hinv col hcol).2 j (by omega) hcj haj
      obtain ⟨deps', hrec, hinv'⟩ := ih (Std.Usize.wrapping_add index 1#usize) deps (by omega) hinv1
      refine ⟨deps', ?_, hinv'⟩
      unfold inactive_dependent_rows_loop
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]; exact hrec
    · have hact_f : active.val[tc.row.val]! = false := Bool.eq_false_iff.mpr hact
      let deps1 := deps.set colU (some rowU)
      have hupd : Array.update deps colU (some rowU) = ok deps1 := by
        unfold Array.update
        rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
        rfl
      have hstep_ok : inactive_dependent_rows_step deps tc active = ok deps1 := by
        unfold inactive_dependent_rows_step
        simp only [lift, bind_ok]
        change (do let b ← Array.index_usize active rowU; if b then ok deps else Array.update deps colU (some rowU)) = ok deps1
        rw [hget_a, hact_f]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hupd]
      have hbody : inactive_dependent_rows_loop.body cells active deps index =
          ok (ControlFlow.cont (deps1, Std.Usize.wrapping_add index 1#usize)) := by
        unfold inactive_dependent_rows_loop.body
        simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hstep_ok, lift]
      have hinv1 : DepMaxInv cells active (Std.Usize.wrapping_add index 1#usize).val deps1 := by
        rw [hstep_val]
        intro col hcol
        by_cases hcc : colU.val = col
        · have hset : deps1[col]! = some rowU :=
            Array.getElem!_Nat_set_eq deps colU col (some rowU) ⟨hcc, by simp [Array.length, hd16]; omega⟩
          refine ⟨fun d hd => ?_, fun j hj hcj haj => by rw [hset]; rfl⟩
          rw [hset, Option.some.injEq] at hd; subst hd
          refine ⟨by omega, by rw [hrowU_val]; exact hact_f, by rw [hrowU_val, ← hcc, hcolU_val]; exact hfree_tc, ?_⟩
          intro j hj hcj _
          by_cases hje : j = index.val
          · subst hje; rw [hrowU_val]
          · have hjlt : j < index.val := by omega
            have hmono := emittedMaskCell_strictMono (show (⟨j, by omega⟩ : Fin 3773) < ⟨index.val, hlt_nat⟩ from hjlt)
            have hjc := hcells ⟨j, by omega⟩
            have hsame : (emittedMaskCell ⟨j, by omega⟩).1.val = (emittedMaskCell ⟨index.val, hlt_nat⟩).1.val := by
              rw [← hjc.1, ← htc.1, hcj, ← hcc, hcolU_val]
            dsimp only at hmono
            rw [hjc.2, hrowU_val, htc.2]
            omega
        · have hset : deps1[col]! = deps[col]! := Array.getElem!_Nat_set_ne deps colU col (some rowU) hcc
          rw [hset]
          refine ⟨fun d hd => ?_, fun j hj hcj haj => ?_⟩
          · have ⟨hd1, hd2, hd3, hd4⟩ := (hinv col hcol).1 d hd
            refine ⟨hd1, hd2, hd3, fun j hj hcj haj => ?_⟩
            by_cases hje : j = index.val
            · subst hje; change tc.column.val = col at hcj; omega
            · exact hd4 j (by omega) hcj haj
          · by_cases hje : j = index.val
            · subst hje; change tc.column.val = col at hcj; omega
            · exact (hinv col hcol).2 j (by omega) hcj haj
      obtain ⟨deps', hrec, hinv'⟩ := ih (Std.Usize.wrapping_add index 1#usize) deps1 (by omega) hinv1
      refine ⟨deps', ?_, hinv'⟩
      unfold inactive_dependent_rows_loop
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]; exact hrec

theorem inactive_dependent_rows_eq_emittedDepRow (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (hcells : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV))
    (active : Array Bool 1024#usize)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (deps : Array (Option Usize) 16#usize)
    (hdeps : inactive_dependent_rows (alloc.vec.Vec.deref cellsV) active = ok deps) :
    ∀ l : Fin 16, ∃ d, deps[l.val]! = some d ∧ d.val = (emittedDepRow l).val := by
  have hlist := forest_relation_free_mask_cells_list_eq platform contents reserve72 anyR pairEq cellsV hcells
  have hlen : (alloc.vec.Vec.deref cellsV).val.length = 3773 := by
    have h := congrArg List.length hlist
    simp only [List.length_map, emittedMaskCellsList_length] at h
    simpa [alloc.vec.Vec.deref] using h
  have hget := fun j => cellsV_getElem_eq_emittedMaskCell platform contents reserve72 anyR pairEq cellsV hcells j
  have hget_s : ∀ j : Fin 3773,
      ((alloc.vec.Vec.deref cellsV).val[j.val]!).column.val = (emittedMaskCell j).1.val ∧
      ((alloc.vec.Vec.deref cellsV).val[j.val]!).row.val = (emittedMaskCell j).2.val := by
    intro j; simpa [alloc.vec.Vec.deref] using hget j
  obtain ⟨deps', hloop, hinv⟩ := inactive_dependent_rows_loop_max platform
    (alloc.vec.Vec.deref cellsV) active hlen hget_s 3773 0#usize (Array.repeat 16#usize none) (by simp)
    (by
      intro col _
      refine ⟨fun d hd => ?_, fun j hj => by simp [show (0#usize).val = 0 from rfl] at hj⟩
      have : (Array.repeat 16#usize (none : Option Usize))[col]! = none := by
        rw [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [this] at hd; cases hd)
  have hdeps_eq : deps = deps' := by
    unfold inactive_dependent_rows at hdeps
    simp only [bind_tc_eq, bind_ok] at hdeps
    exact ok.injEq.mp (hdeps.symm.trans hloop)
  subst hdeps_eq
  intro l
  have hcand_mem := Finset.max'_mem (emittedDepCandidates l) (emittedDepCandidates_nonempty l)
  set rmax := emittedDepRow l
  have hrmax_free : forestCellFreeNat rmax.val l.val = true :=
    (Finset.mem_filter.mp hcand_mem).2.1
  have hrmax_inact : active.val[rmax.val]! = false := by
    rw [hmatch rmax.val rmax.isLt]
    exact (Finset.mem_filter.mp hcand_mem).2.2
  have hmem_list : (l, rmax) ∈ emittedMaskCellsList := (mem_emittedMaskCellsList_iff (l, rmax)).mpr hrmax_free
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem_list
  have hk3773 : k < 3773 := by rw [← emittedMaskCellsList_length]; exact hk
  have hkc := hget_s ⟨k, hk3773⟩
  have hcolk : ((alloc.vec.Vec.deref cellsV).val[k]!).column.val = l.val := by
    rw [hkc.1]; change (emittedMaskCellsList[k]'hk).1.val = l.val; rw [hkeq]
  have hrowk : ((alloc.vec.Vec.deref cellsV).val[k]!).row.val = rmax.val := by
    rw [hkc.2]; change (emittedMaskCellsList[k]'hk).2.val = rmax.val; rw [hkeq]
  have hsome := (hinv l.val l.isLt).2 k hk3773 hcolk (by rw [hrowk]; exact hrmax_inact)
  cases ho : deps[l.val]! with
  | none => rw [ho] at hsome; cases hsome
  | some d =>
    refine ⟨d, rfl, ?_⟩
    have ⟨hd_lt, hd_inact, hd_free, hd_ge⟩ := (hinv l.val l.isLt).1 d ho
    have hle1 : rmax.val ≤ d.val := by
      have := hd_ge k hk3773 hcolk (by rw [hrowk]; exact hrmax_inact)
      rw [hrowk] at this; exact this
    have hd_cand : (⟨d.val, hd_lt⟩ : Fin 1024) ∈ emittedDepCandidates l := by
      simp only [emittedDepCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hd_free, by rw [← hmatch d.val hd_lt]; exact hd_inact⟩
    have hle2 : d.val ≤ rmax.val := Fin.le_def.mp (Finset.le_max' (emittedDepCandidates l) ⟨d.val, hd_lt⟩ hd_cand)
    omega

/-! ## 3. `add_cell_masks_loop` exact values -/

private theorem mem_of_mem_set_a {α : Type} {l : List α} {i : Nat} {a y : α}
    (hy : y ∈ l.set i a) : y ∈ l ∨ y = a := by
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hy
  by_cases hki : k = i
  · subst hki; right; rw [← hkeq, List.getElem_set_self]
  · left; rw [← hkeq, List.getElem_set_ne (Ne.symm hki)]; exact List.getElem_mem _

private theorem add_cell_masks_loop_vals (platform : I1.PlatformWord64)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (masks : alloc.vec.Vec aspis_core.field.M31)
    (hlen : cells.val.length = 3773) (hmlen : masks.val.length = 3773)
    (hcan : ∀ x ∈ masks.val, CanonM31 x)
    (hcells : ∀ j : Fin 3773,
      (cells.val[j.val]!).column.val = (emittedMaskCell j).1.val ∧
      (cells.val[j.val]!).row.val = (emittedMaskCell j).2.val)
    (trace0 : aspis_statement.state_only_trace.StateOnlyTraceFoundation) :
    ∀ n (index : Usize) (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
      index.val + n = 3773 → GlueTraceInv trace →
      (∀ l : Fin 16, ∀ r : Fin 1024,
        (∀ j < index.val, ¬ ((cells.val[j]!).column.val = l.val ∧ (cells.val[j]!).row.val = r.val)) →
          (trace.c1[l.val]!).val[r.val]! = (trace0.c1[l.val]!).val[r.val]!) →
      (∀ l : Fin 16, ∀ r : Fin 1024, ∀ j < index.val,
        (cells.val[j]!).column.val = l.val → (cells.val[j]!).row.val = r.val →
          absM31 ((trace.c1[l.val]!).val[r.val]!) =
            absM31 ((trace0.c1[l.val]!).val[r.val]!) + absM31 (masks.val[j]!)) →
      ∃ out, add_cell_masks_loop trace cells masks index = ok out ∧
        GlueTraceInv out ∧
        (∀ l : Fin 16, ∀ r : Fin 1024,
          (∀ j < 3773, ¬ ((cells.val[j]!).column.val = l.val ∧ (cells.val[j]!).row.val = r.val)) →
            (out.c1[l.val]!).val[r.val]! = (trace0.c1[l.val]!).val[r.val]!) ∧
        (∀ j : Fin 3773,
          let l := (emittedMaskCell j).1
          let r := (emittedMaskCell j).2
          absM31 ((out.c1[l.val]!).val[r.val]!) =
            absM31 ((trace0.c1[l.val]!).val[r.val]!) + absM31 (masks.val[j.val]!)) := by
  intro n
  induction n with
  | zero =>
    intro index trace hidx hinv hunm hmod
    have hge : ¬ index < Slice.len cells := by
      intro hlt; have := (UScalar.lt_equiv index (Slice.len cells)).mp hlt; simp [hlen] at this; omega
    have hi3773 : index.val = 3773 := by omega
    refine ⟨trace, ?_, hinv, by simpa [hi3773] using hunm, ?_⟩
    · unfold add_cell_masks_loop; rw [loop]; unfold add_cell_masks_loop.body; simp [hge]
    · intro j
      have hjc := hcells j
      exact hmod (emittedMaskCell j).1 (emittedMaskCell j).2 j.val (by omega) hjc.1 hjc.2
  | succ m ih =>
    intro index trace hidx hinv hunm hmod
    have hlt_nat : index.val < 3773 := by omega
    have hlt : index < Slice.len cells := (UScalar.lt_equiv index (Slice.len cells)).mpr (by simp [hlen]; omega)
    let tc := cells.val[index.val]!
    let mk := masks.val[index.val]!
    have htc := hcells ⟨index.val, hlt_nat⟩
    have hcol_lt : tc.column.val < 16 := by rw [htc.1]; exact (emittedMaskCell ⟨index.val, hlt_nat⟩).1.isLt
    have hrow_lt : tc.row.val < 1024 := by rw [htc.2]; exact (emittedMaskCell ⟨index.val, hlt_nat⟩).2.isLt
    have hget_c : Slice.index_usize cells index = ok tc := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      simp [tc, getElem!_pos cells.val index.val (by omega)]
    have hget_m : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) masks index = ok mk := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
      dsimp only
      have hmlen_s : masks.slice.val.length = 3773 := hmlen
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec masks.slice index
        (by simpa [Slice.length] using (by omega : index.val < masks.slice.val.length)))
      rw [hx]; congr 1
      rw [hxv]; dsimp only [mk]; rw [getElem!_pos masks.val index.val (by omega)]; rfl
    have hmk_can : CanonM31 mk := by
      dsimp only [mk]; rw [getElem!_pos masks.val index.val (by omega)]; exact hcan _ (List.getElem_mem _)
    let rowU : Usize := core.convert.num.FromUsizeU16.from tc.row
    let colU : Usize := core.convert.num.FromUsizeU8.from tc.column
    have hrowU_val : rowU.val = tc.row.val := core.convert.num.FromUsizeU16.from_val_eq tc.row
    have hcolU_val : colU.val = tc.column.val := core.convert.num.FromUsizeU8.from_val_eq tc.column
    have h16 : (16#usize).val = 16 := rfl
    have hc16 : trace.c1.val.length = 16 := by rw [trace.c1.property, h16]
    let v := trace.c1[tc.column.val]!
    have ⟨hvlen, hvcan⟩ := hinv tc.column.val hcol_lt
    have hvlen_v : v.val.length = 1024 := hvlen
    have hget_v : Array.index_usize trace.c1 colU = ok v := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, hcolU_val, List.getElem?_eq_getElem (by omega)]
      simp [v, Array.getElem!_Nat_eq, getElem!_pos trace.c1.val tc.column.val (by omega)]
    have hget_x : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU = ok v.val[tc.row.val]! := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
      dsimp only
      have hvlen_s : v.slice.val.length = 1024 := hvlen_v
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec v.slice rowU
        (by simpa [Slice.length] using (by omega : rowU.val < v.slice.val.length)))
      rw [hx]; congr 1
      rw [hxv, getElem!_pos v.val tc.row.val (by omega)]
      simp only [hrowU_val]; rfl
    have hx_can : CanonM31 v.val[tc.row.val]! := by
      rw [getElem!_pos v.val tc.row.val (by omega)]; exact hvcan _ (List.getElem_mem _)
    obtain ⟨m1, hm1, hm1_can, hm1_abs⟩ := m31_add_refines v.val[tc.row.val]! mk hx_can hmk_can
    have hmut_arr : Array.index_mut_usize trace.c1 colU = ok (v, fun v' => trace.c1.set colU v') := by
      unfold Array.index_mut_usize; rw [hget_v]; simp only [bind_tc_eq, bind_ok]
    have hmut_vec : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU =
        ok (v.val[tc.row.val]!, fun x' => v.set rowU x') := by
      unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
      dsimp only
      have hvlen_s : v.slice.val.length = 1024 := hvlen_v
      obtain ⟨⟨old, sback⟩, hs, hs_spec⟩ := I2.spec_to_ok29 (Slice.index_mut_usize_spec v.slice rowU
        (by simpa [Slice.length] using (by omega : rowU.val < v.slice.val.length)))
      rw [hs]; simp only [bind_tc_eq, bind_ok]
      have h1 : old = v.val[tc.row.val]! := by
        rw [hs_spec.1, getElem!_pos v.val tc.row.val (by omega)]
        simp only [hrowU_val]; rfl
      have h2 : (fun o' => ({ slice := sback o' } : alloc.vec.Vec aspis_core.field.M31)) =
          fun x' => v.set rowU x' := by
        funext x'; rw [hs_spec.2]; cases v; rfl
      rw [h1, h2]; rfl
    let t1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation :=
      { c1 := trace.c1.set colU (v.set rowU m1) }
    have hadd_step : add_cell_mask trace tc mk = ok t1 := by
      unfold add_cell_mask
      simp only [lift, bind_ok]
      change (do
        let v0 ← Array.index_usize trace.c1 colU
        let m0 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v0 rowU
        let m1' ← aspis_core.field.M31.add m0 mk
        let (v1, back) ← Array.index_mut_usize trace.c1 colU
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v1 rowU
        ok ({ c1 := back (back1 m1') } : aspis_statement.state_only_trace.StateOnlyTraceFoundation)) = ok t1
      rw [hget_v, bind_ok, hget_x, bind_ok, hm1, bind_ok, hmut_arr, bind_ok]
      change (do
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU
        ok ({ c1 := trace.c1.set colU (back1 m1) } : aspis_statement.state_only_trace.StateOnlyTraceFoundation)) = ok t1
      rw [hmut_vec, bind_ok]; rfl
    have hinv1 : GlueTraceInv t1 := by
      intro i hi
      by_cases hic : colU.val = i
      · dsimp only [t1]
        rw [Array.getElem!_Nat_set_eq trace.c1 colU i (v.set rowU m1) ⟨hic, by simp [Array.length, hc16]; omega⟩]
        rw [alloc.vec.Vec.set_val_eq]
        refine ⟨by rw [List.length_set]; exact hvlen, fun y hy => ?_⟩
        rcases mem_of_mem_set_a hy with h | rfl
        · exact hvcan y h
        · exact hm1_can
      · dsimp only [t1]; rw [Array.getElem!_Nat_set_ne trace.c1 colU i (v.set rowU m1) hic]; exact hinv i hi
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      wrap_add_one_val platform index (by omega)
    have hnot_seen : ∀ j < index.val, ¬ ((cells.val[j]!).column.val = tc.column.val ∧ (cells.val[j]!).row.val = tc.row.val) := by
      intro j hj ⟨hjc, hjr⟩
      have hmono := emittedMaskCell_strictMono (show (⟨j, by omega⟩ : Fin 3773) < ⟨index.val, hlt_nat⟩ from hj)
      have hje := hcells ⟨j, by omega⟩
      dsimp only at hmono hje
      rw [← hje.1, ← hje.2, ← htc.1, ← htc.2, hjc, hjr] at hmono
      exact Nat.lt_irrefl _ hmono
    have hv_eq0 : v.val[tc.row.val]! = (trace0.c1[tc.column.val]!).val[tc.row.val]! :=
      hunm ⟨tc.column.val, hcol_lt⟩ ⟨tc.row.val, hrow_lt⟩ hnot_seen
    have hunm1 : ∀ l : Fin 16, ∀ r : Fin 1024,
        (∀ j < (Std.Usize.wrapping_add index 1#usize).val,
          ¬ ((cells.val[j]!).column.val = l.val ∧ (cells.val[j]!).row.val = r.val)) →
        (t1.c1[l.val]!).val[r.val]! = (trace0.c1[l.val]!).val[r.val]! := by
      intro l r hall
      have hne_cur : ¬ (tc.column.val = l.val ∧ tc.row.val = r.val) :=
        hall index.val (by omega)
      by_cases hcc : colU.val = l.val
      · have hrr : rowU.val ≠ r.val := by intro h; exact hne_cur ⟨by omega, by omega⟩
        dsimp only [t1]
        rw [Array.getElem!_Nat_set_eq trace.c1 colU l.val (v.set rowU m1) ⟨hcc, by simp [Array.length, hc16]⟩]
        rw [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hrr,
          ← List.getElem!_eq_getElem?_getD]
        have : v = trace.c1[l.val]! := by dsimp only [v]; rw [← hcolU_val, hcc]
        rw [this]
        exact hunm l r (fun j hj => hall j (by omega))
      · dsimp only [t1]
        rw [Array.getElem!_Nat_set_ne trace.c1 colU l.val (v.set rowU m1) hcc]
        exact hunm l r (fun j hj => hall j (by omega))
    have hmod1 : ∀ l : Fin 16, ∀ r : Fin 1024, ∀ j < (Std.Usize.wrapping_add index 1#usize).val,
        (cells.val[j]!).column.val = l.val → (cells.val[j]!).row.val = r.val →
        absM31 ((t1.c1[l.val]!).val[r.val]!) =
          absM31 ((trace0.c1[l.val]!).val[r.val]!) + absM31 (masks.val[j]!) := by
      intro l r j hj hcj hrj
      by_cases hje : j = index.val
      · subst hje
        have hcc : colU.val = l.val := by rw [hcolU_val]; exact hcj
        have hrr : rowU.val = r.val := by rw [hrowU_val]; exact hrj
        dsimp only [t1]
        rw [Array.getElem!_Nat_set_eq trace.c1 colU l.val (v.set rowU m1) ⟨hcc, by simp [Array.length, hc16]⟩]
        rw [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, ← hrr,
          List.getElem?_set_self (by rw [hrowU_val, hvlen_v]; exact hrow_lt), Option.getD_some]
        rw [hm1_abs, hv_eq0]
        change absM31 ((trace0.c1[tc.column.val]!).val[tc.row.val]!) + absM31 (masks.val[index.val]!) =
          absM31 ((trace0.c1[l.val]!).val[rowU.val]!) + absM31 (masks.val[index.val]!)
        rw [hcj, hrowU_val]
      · have hjlt : j < index.val := by omega
        have hne_cur : ¬ (tc.column.val = l.val ∧ tc.row.val = r.val) := by
          rintro ⟨hc1, hr1⟩
          exact hnot_seen j hjlt ⟨hcj.trans hc1.symm, hrj.trans hr1.symm⟩
        by_cases hcc : colU.val = l.val
        · have hrr : rowU.val ≠ r.val := by intro h; exact hne_cur ⟨by omega, by omega⟩
          dsimp only [t1]
          rw [Array.getElem!_Nat_set_eq trace.c1 colU l.val (v.set rowU m1) ⟨hcc, by simp [Array.length, hc16]⟩]
          rw [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hrr,
            ← List.getElem!_eq_getElem?_getD]
          have : v = trace.c1[l.val]! := by dsimp only [v]; rw [← hcolU_val, hcc]
          rw [this]; exact hmod l r j hjlt hcj hrj
        · dsimp only [t1]
          rw [Array.getElem!_Nat_set_ne trace.c1 colU l.val (v.set rowU m1) hcc]
          exact hmod l r j hjlt hcj hrj
    obtain ⟨out, hout, hinv_out, hunm_out, hmod_out⟩ :=
      ih (Std.Usize.wrapping_add index 1#usize) t1 (by omega) hinv1 hunm1 hmod1
    have hbody : add_cell_masks_loop.body cells masks trace index =
        ok (ControlFlow.cont (t1, Std.Usize.wrapping_add index 1#usize)) := by
      unfold add_cell_masks_loop.body
      simp only [hlt, ↓reduceIte, hget_c, bind_tc_eq, bind_ok, hget_m, hadd_step, lift]
    refine ⟨out, ?_, hinv_out, hunm_out, hmod_out⟩
    unfold add_cell_masks_loop; rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact hout

/-! ## 4. `balance_trace_columns_loop` preserves all rows `r ≠ dep` -/

private theorem balanceM31Table_preserves_ne_a (platform : I1.PlatformWord64)
    (values balanced : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (dep : Usize) (hdep : dep.val < 1024)
    (active : Array Bool 1024#usize) (hinact : active.val[dep.val]! = false)
    (hbal : balanceM31Table values dep active = ok (.Ok (), balanced)) :
    ∀ r < 1024, r ≠ dep.val → balanced.val[r]! = values.val[r]! := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen, h1024])
  have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
  have hget_a : Array.index_usize active dep = ok false := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dep.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  unfold balanceM31Table at hbal
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hget_a, bind_ok] at hbal
  rcases ledger_result_cases (tableSum aspis_core.field.M31.add values active dep 1024 aspis_core.field.M31.ZERO 0#usize) with
    ⟨sum, hsum⟩ | ⟨e, hsum⟩ | hsum
  · rw [hsum] at hbal; simp only [bind_ok] at hbal
    rcases ledger_result_cases (aspis_core.field.M31.sub aspis_core.field.M31.ZERO sum) with
      ⟨repl, hrepl⟩ | ⟨e, hrepl⟩ | hrepl
    · rw [hrepl] at hbal; simp only [bind_ok] at hbal
      obtain ⟨u, hu, hu_val⟩ := I2.spec_to_ok29 (Slice.update_spec values dep repl (by
        change dep.val < values.val.length; rw [hvlen]; exact hdep))
      rw [hu] at hbal; simp only [bind_ok] at hbal
      have hbu := ok.injEq.mp hbal; cases hbu
      intro r hr hne
      rw [hu_val, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
        ← List.getElem!_eq_getElem?_getD]
    · rw [hrepl] at hbal; simp at hbal
    · rw [hrepl] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal

private theorem balance_trace_columns_loop_preserves_ne (platform : I1.PlatformWord64)
    (deps : Array (Option Usize) 16#usize) (active : Array Bool 1024#usize)
    (masks : Array U16 64#usize)
    (hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16))
    (hdeps : ∀ col < 16, ∃ d, deps[col]! = some d ∧ d.val < 1024 ∧ active.val[d.val]! = false) :
    ∀ n (col : Usize) (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
      col.val + n = 16 → GlueTraceInv trace →
      ∃ out, balance_trace_columns_loop trace deps active col = ok (.Ok (), out) ∧
        (∀ c < col.val, out.c1[c]! = trace.c1[c]!) ∧
        (∀ c, col.val ≤ c → c < 16 → ∀ d, deps[c]! = some d →
          ∀ r < 1024, r ≠ d.val → (out.c1[c]!).val[r]! = (trace.c1[c]!).val[r]!) := by
  intro n
  induction n with
  | zero =>
    intro col trace hcol _
    have hge : ¬ col < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS := by
      intro hlt
      have := (UScalar.lt_equiv col aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mp hlt
      simp [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS] at this; omega
    refine ⟨trace, ?_, fun _ _ => rfl, fun c hc1 hc2 => by omega⟩
    unfold balance_trace_columns_loop; rw [loop]; unfold balance_trace_columns_loop.body; simp [hge]
  | succ m ih =>
    intro col trace hcol hinv
    have hlt_nat : col.val < 16 := by omega
    have hlt : col < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS :=
      (UScalar.lt_equiv col aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mpr
        (by simpa [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS])
    have h16 : (16#usize).val = 16 := rfl
    have hc16 : trace.c1.val.length = 16 := by rw [trace.c1.property, h16]
    have hd16 : deps.val.length = 16 := by rw [deps.property, h16]
    let v := trace.c1[col.val]!
    obtain ⟨d, hdep_eq, hd_lt, hd_inact⟩ := hdeps col.val hlt_nat
    have hget_v : Array.index_usize trace.c1 col = ok v := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      simp [v, Array.getElem!_Nat_eq, getElem!_pos trace.c1.val col.val (by omega)]
    have hmut : Array.index_mut_usize trace.c1 col = ok (v, fun v' => trace.c1.set col v') := by
      unfold Array.index_mut_usize; rw [hget_v]; simp only [bind_tc_eq, bind_ok]
    have hget_d : Array.index_usize deps col = ok (some d) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      have hpos : deps.val[col.val]'(by omega) = some d := by
        have h := hdep_eq
        rw [Array.getElem!_Nat_eq, getElem!_pos deps.val col.val (by omega)] at h; exact h
      rw [hpos]
    have ⟨hvlen, hvcan⟩ := hinv col.val hlt_nat
    let dm := alloc.vec.Vec.deref_mut v
    have hdm_len : dm.1.val.length = 1024 := by cases v; exact hvlen
    obtain ⟨s1, hs1, hs1_len, hs1_can, _⟩ :=
      balanceM31Table_inactive_sum_zero platform dm.1 hdm_len (by cases v; exact hvcan)
        d hd_lt active masks hmatch hd_inact
    have hpres_s1 := balanceM31Table_preserves_ne_a platform dm.1 s1 hdm_len d hd_lt active hd_inact hs1
    have hs1' : balance_m31_copy_inactive dm.1 d active = ok (.Ok (), s1) := by
      rw [Material.balance_m31 platform]; exact hs1
    let t1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation :=
      { c1 := trace.c1.set col (dm.2 s1) }
    have hinv1 : GlueTraceInv t1 := by
      intro j hj
      by_cases hjc : col.val = j
      · have hset : (t1.c1[j]!).val = s1.val := by
          dsimp only [t1]
          rw [Array.getElem!_Nat_set_eq trace.c1 col j (dm.2 s1) ⟨hjc, by simp [Array.length, hc16]; omega⟩]
          cases v; rfl
        rw [hset]; exact ⟨hs1_len, hs1_can⟩
      · have hset : t1.c1[j]! = trace.c1[j]! := by
          dsimp only [t1]; exact Array.getElem!_Nat_set_ne trace.c1 col j (dm.2 s1) hjc
        rw [hset]; exact hinv j hj
    have hstep_val : (Std.Usize.wrapping_add col 1#usize).val = col.val + 1 :=
      wrap_add_one_val platform col (by omega)
    obtain ⟨out, hout, hpre_out, htail_out⟩ := ih (Std.Usize.wrapping_add col 1#usize) t1 (by omega) hinv1
    have hbody : balance_trace_columns_loop.body deps active trace col =
        ok (ControlFlow.cont (t1, Std.Usize.wrapping_add col 1#usize)) := by
      unfold balance_trace_columns_loop.body
      simp only [hlt, ↓reduceIte, hmut, bind_ok, lift, hget_d]
      change (do
        let i ← core.option.Option.unwrap (some d)
        let (r, s1') ← balance_m31_copy_inactive dm.1 i active
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ =>
          ok (ControlFlow.cont
            (({ c1 := trace.c1.set col (dm.2 s1') } : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
             Std.Usize.wrapping_add col 1#usize))
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame StateOnlyMaskBuildError) residual
          ok (ControlFlow.done
            (r1, ({ c1 := trace.c1.set col (dm.2 s1') } : aspis_statement.state_only_trace.StateOnlyTraceFoundation)))) =
        ok (ControlFlow.cont (t1, Std.Usize.wrapping_add col 1#usize))
      simp only [core.option.Option.unwrap, ofOption, bind_tc_eq, bind_ok, hs1']
      change (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok () : core.result.Result Unit StateOnlyMaskBuildError)
        match cf with
        | .Continue _ => ok (ControlFlow.cont (t1, Std.Usize.wrapping_add col 1#usize))
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame StateOnlyMaskBuildError) residual
          ok (ControlFlow.done (r1, t1))) =
        ok (ControlFlow.cont (t1, Std.Usize.wrapping_add col 1#usize))
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    refine ⟨out, ?_, ?_, ?_⟩
    · unfold balance_trace_columns_loop; rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
      exact hout
    · intro c hc
      rw [hpre_out c (by omega)]
      dsimp only [t1]; exact Array.getElem!_Nat_set_ne trace.c1 col c (dm.2 s1) (by omega)
    · intro c hc1 hc2 d' hd' r hr hne
      by_cases hce : c = col.val
      · subst hce
        have hd_eq : d' = d := Option.some.inj (hd'.symm.trans hdep_eq)
        subst hd_eq
        rw [hpre_out col.val (by omega)]
        have hset : (t1.c1[col.val]!).val = s1.val := by
          dsimp only [t1]
          rw [Array.getElem!_Nat_set_eq trace.c1 col col.val (dm.2 s1) ⟨rfl, by simp [Array.length, hc16]; omega⟩]
          cases v; rfl
        rw [hset, hpres_s1 r hr hne]
        cases v; rfl
      · rw [htail_out c (by omega) hc2 d' hd' r hr hne]
        dsimp only [t1]
        rw [Array.getElem!_Nat_set_ne trace.c1 col c (dm.2 s1) (by omega)]

/-! ## 5. Combined `apply_pool_v1_mask_material_vals` -/

theorem apply_pool_v1_mask_material_vals (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize)
    (material : StateOnlyMaskMaterial) (hshape : GlueMaterialShape cellsV active material)
    (applied : AppliedStateOnlyMasks)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (happly : apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 material =
      ok (.Ok applied, noised)) :
    (∀ l : Fin 16, ∀ r : Fin 1024, r ≠ emittedDepRow l →
      forestCellFreeNat r.val l.val = false →
      (noised.c1[l.val]!).val[r.val]! = (compiled.semantic_c1.c1[l.val]!).val[r.val]!) ∧
    (∀ j : Fin 3773,
      let l := (emittedMaskCell j).1
      let r := (emittedMaskCell j).2
      r ≠ emittedDepRow l →
      absM31 ((noised.c1[l.val]!).val[r.val]!) =
        absM31 ((compiled.semantic_c1.c1[l.val]!).val[r.val]!) + absM31 (material.c1.val[j.val]!)) := by
  have hcells := hshape.hcells
  have hact := hshape.hact
  have hmatch := hshape.hmatch
  have hinv0 : GlueTraceInv compiled.semantic_c1 := glue_trace_inv_of_compile32 platform payment compiled returned
  have hlist := forest_relation_free_mask_cells_list_eq platform contents reserve72 anyR pairEq cellsV hcells
  have hlen_cells : cellsV.val.length = 3773 := by
    have h := congrArg List.length hlist
    simp only [List.length_map, emittedMaskCellsList_length] at h; exact h
  have hlen_slice : (alloc.vec.Vec.deref cellsV).val.length = 3773 := by
    simpa [alloc.vec.Vec.deref] using hlen_cells
  have hget_s : ∀ j : Fin 3773,
      ((alloc.vec.Vec.deref cellsV).val[j.val]!).column.val = (emittedMaskCell j).1.val ∧
      ((alloc.vec.Vec.deref cellsV).val[j.val]!).row.val = (emittedMaskCell j).2.val := by
    intro j; simpa [alloc.vec.Vec.deref] using
      cellsV_getElem_eq_emittedMaskCell platform contents reserve72 anyR pairEq cellsV hcells j
  have ⟨hcells_bd, hcells_r13⟩ :=
    forest_mask_cells_bounds_and_row13 platform contents reserve72 anyR pairEq cellsV hcells
  have hact13 : active.val[13]! = false := by rw [hmatch 13 (by omega)]; exact row13_not_active_mask
  obtain ⟨i1024, hi1024, hi1024_val⟩ := I2.state_rows24 platform
  have hb_false : any_m31_column_len_differs (Array.to_slice compiled.semantic_c1.c1) i1024 = ok false := by
    apply any_m31_column_len_differs_false platform
    intro j hj
    have hj16 : j < 16 := by simpa [Array.to_slice, Slice.from_val, compiled.semantic_c1.c1.property] using hj
    simpa [Array.to_slice, Slice.from_val, Array.getElem!_Nat_eq, hi1024_val] using (hinv0 j hj16).1
  have hb1_false : any_m31_column_len_differs (Array.to_slice material.mask_only_c1) i1024 = ok false := by
    apply any_m31_column_len_differs_false platform
    intro j hj
    have hj10 : j < 10 := by simpa [Array.to_slice, Slice.from_val, material.mask_only_c1.property] using hj
    simpa [Array.to_slice, Slice.from_val, hi1024_val] using hshape.hmo_len j hj10
  have hne_c1 : (alloc.vec.Vec.len material.c1 != Slice.len (alloc.vec.Vec.deref cellsV)) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len_val, Slice.len_val, alloc.vec.Vec.deref, Slice.from_val] using hshape.hc1_len
  have hne_g : (alloc.vec.Vec.len material.g != i1024) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val, hi1024_val]; exact hshape.hg_len
  have hne_h1 : (alloc.vec.Vec.len material.h1_padding != i1024) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val, hi1024_val]; exact hshape.hh1_len
  have hbd_slice : ∀ c ∈ (alloc.vec.Vec.deref cellsV).val, c.column.val < 16 ∧ c.row.val < 1024 := by
    simpa [alloc.vec.Vec.deref, Slice.from_val] using hcells_bd
  obtain ⟨deps, hdeps_loop, hdeps_inv, _, hdeps_seen⟩ :=
    inactive_dependent_rows_loop_ok platform (alloc.vec.Vec.deref cellsV) active hbd_slice
      (alloc.vec.Vec.deref cellsV).val.length 0#usize (Array.repeat 16#usize none) (by simp)
      (by
        intro col _ d hd
        have : (Array.repeat 16#usize (none : Option Usize))[col]! = none := by
          rw [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
          split <;> rfl
        rw [this] at hd; cases hd)
  have hdeps_ok : inactive_dependent_rows (alloc.vec.Vec.deref cellsV) active = ok deps := by
    unfold inactive_dependent_rows; simp only [bind_ok]; exact hdeps_loop
  have hdeps_dep := inactive_dependent_rows_eq_emittedDepRow platform contents reserve72 anyR pairEq
    cellsV hcells active hmatch deps hdeps_ok
  have hdeps_some : ∀ col < 16, deps[col]!.isSome = true := by
    intro col hcol; obtain ⟨d, hd, _⟩ := hdeps_dep ⟨col, hcol⟩; rw [hd]; rfl
  have hb2_false : any_dependent_is_none deps = ok false := by
    unfold any_dependent_is_none
    exact any_dependent_is_none_loop_false platform deps hdeps_some 16 0#usize (by simp)
  have hdeps_ex : ∀ col < 16, ∃ d, deps[col]! = some d ∧ d.val < 1024 ∧ active.val[d.val]! = false := by
    intro col hcol
    obtain ⟨d, hd, _⟩ := hdeps_dep ⟨col, hcol⟩
    exact ⟨d, hd, hdeps_inv col hcol d hd⟩
  obtain ⟨_, htake_c1⟩ := mt1 material.c1
  obtain ⟨trace1, hadd_loop, hinv1, hunm1, hmod1⟩ :=
    add_cell_masks_loop_vals platform (alloc.vec.Vec.deref cellsV) material.c1
      hlen_slice (by rw [hshape.hc1_len, hlen_cells]) hshape.hc1_can hget_s compiled.semantic_c1
      3773 0#usize compiled.semantic_c1 (by simp) hinv0 (fun _ _ _ => rfl)
      (fun _ _ j hj => by simp [show (0#usize).val = 0 from rfl] at hj)
  have hadd_ok : add_cell_masks compiled.semantic_c1 (alloc.vec.Vec.deref cellsV) material.c1 = ok trace1 := hadd_loop
  obtain ⟨trace2, hbal_ok, _, hpres2⟩ :=
    balance_trace_columns_loop_preserves_ne platform deps active
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch hdeps_ex 16 0#usize trace1
      (by simp [show (0#usize).val = 0 from rfl]) hinv1
  obtain ⟨_, htake_mo⟩ := mt2 material.mask_only_c1
  obtain ⟨_, htake_g⟩ := mt3 material.g
  obtain ⟨_, htake_h1⟩ := mt3 material.h1_padding
  -- Tie `noised = trace2` via `happly`
  let applied' : AppliedStateOnlyMasks :=
    { mask_only_c1 := material.mask_only_c1, g := material.g,
      h1_padding := material.h1_padding, mask_nonce := material.mask_nonce }
  have hlay_eq : apply_mask_material_for_layout compiled.semantic_c1 material
      (alloc.vec.Vec.deref cellsV) active = ok (.Ok applied', trace2) := by
    unfold apply_mask_material_for_layout
    simp only [lift, bind_ok, hi1024, hb_false, Bool.false_eq_true, ↓reduceIte,
      hne_c1, hb1_false, hne_g, hne_h1, hdeps_ok, hb2_false, htake_c1]
    change (do
      let trace1' ← add_cell_masks compiled.semantic_c1 (alloc.vec.Vec.deref cellsV) material.c1
      let (r, t2) ← balance_trace_columns trace1' deps active
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
          (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
        let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
        let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
        ok (core.result.Result.Ok
          ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
            AppliedStateOnlyMasks), t2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AppliedStateOnlyMasks (core.convert.FromSame StateOnlyMaskBuildError) residual
        ok (r1, t2)) = ok (.Ok applied', trace2)
    rw [hadd_ok]; simp only [bind_tc_eq, bind_ok]
    change (do
      let (r, t2) ← balance_trace_columns_loop trace1 deps active 0#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
          (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
        let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
        let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
        ok (core.result.Result.Ok
          ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
            AppliedStateOnlyMasks), t2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AppliedStateOnlyMasks (core.convert.FromSame StateOnlyMaskBuildError) residual
        ok (r1, t2)) = ok (.Ok applied', trace2)
    rw [hbal_ok]; simp only [bind_tc_eq, bind_ok]
    change (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok () : core.result.Result Unit StateOnlyMaskBuildError)
      match cf with
      | .Continue _ =>
        let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
          (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
        let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
        let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
        ok (core.result.Result.Ok
          ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
            AppliedStateOnlyMasks), trace2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AppliedStateOnlyMasks (core.convert.FromSame StateOnlyMaskBuildError) residual
        ok (r1, trace2)) = ok (.Ok applied', trace2)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    change (do
      let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
        (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
      let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
      let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
      ok (core.result.Result.Ok
        ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
          AppliedStateOnlyMasks), trace2)) = ok (.Ok applied', trace2)
    rw [htake_mo]; simp only [bind_tc_eq, bind_ok]
    change (do
      let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
      let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
      ok (core.result.Result.Ok
        ({ mask_only_c1 := material.mask_only_c1, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
          AppliedStateOnlyMasks), trace2)) = ok (.Ok applied', trace2)
    rw [htake_g]; simp only [bind_tc_eq, bind_ok]
    change (do
      let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
      ok (core.result.Result.Ok
        ({ mask_only_c1 := material.mask_only_c1, g := material.g, h1_padding := v2, mask_nonce := material.mask_nonce } :
          AppliedStateOnlyMasks), trace2)) = ok (.Ok applied', trace2)
    rw [htake_h1]; simp only [bind_tc_eq, bind_ok]; rfl
  have happly2 : apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 material =
      ok (.Ok applied', trace2) := by
    unfold apply_pool_v1_pair_forest_mask_material_v1
    simp only [hcells, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok, hact, hlay_eq]
  have hnoised_eq : noised = trace2 := by
    have h := ok.injEq.mp (happly.symm.trans happly2)
    exact (Prod.mk.inj h).2
  subst hnoised_eq
  constructor
  · intro l r hne hnotfree
    obtain ⟨d, hd, hdv⟩ := hdeps_dep l
    have hrne : r.val ≠ d.val := by intro h; exact hne (Fin.ext (by omega))
    rw [hpres2 l.val (by simp) l.isLt d hd r.val r.isLt hrne]
    apply hunm1 l r
    intro j hj ⟨hjc, hjr⟩
    have hje := hget_s ⟨j, hj⟩
    have hfree_j : forestCellFreeNat (emittedMaskCell ⟨j, hj⟩).2.val (emittedMaskCell ⟨j, hj⟩).1.val = true :=
      (mem_emittedMaskCellsList_iff _).mp (List.getElem_mem _)
    rw [← hje.1, ← hje.2, hjc, hjr] at hfree_j
    rw [hnotfree] at hfree_j; cases hfree_j
  · intro j l r hne
    obtain ⟨d, hd, hdv⟩ := hdeps_dep l
    have hrne : r.val ≠ d.val := by intro h; exact hne (Fin.ext (by rw [h, hdv]))
    rw [hpres2 l.val (by simp) l.isLt d hd r.val r.isLt hrne]
    exact hmod1 j

end PTOP.R2L.Glue
end
