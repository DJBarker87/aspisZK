import R2LGlueMaskLayoutCounts
import R2LGlueActiveRowMasks
import R2LGlueBalanceZero
import CompilerRowBindEntry32b
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding

local instance : Inhabited aspis_statement.trace_v4.TraceCell :=
  ⟨{ row := 0#u16, column := 0#u8 }⟩

/-- Every one of the 16 C1 trace columns has length 1024 and canonical M31 entries. -/
def GlueTraceInv (t : aspis_statement.state_only_trace.StateOnlyTraceFoundation) : Prop :=
  ∀ i : Nat, i < 16 → (t.c1[i]!).val.length = 1024 ∧ ∀ x ∈ (t.c1[i]!).val, CanonM31 x

/-- Every compiled payment (`CompileReturn32`) has `GlueTraceInv compiled.semantic_c1`. -/
theorem glue_trace_inv_of_compile32 (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (h : I3.CompileReturn32 payment compiled) : GlueTraceInv compiled.semantic_c1 := by
  have hbank : I1.BankShape compiled.semantic_c1.c1 := by
    cases payment with
    | PrivateTransfer p =>
      obtain ⟨w, ctx, s, he⟩ := h
      exact ((I1.i1_target platform).1 p w ctx s compiled he).2.2
    | Withdrawal p =>
      obtain ⟨w, ctx, s, he⟩ := h
      exact ((I1.i1_target platform).2 p w ctx s compiled he).2.2
  intro i hi
  have h16 : (16#usize).val = 16 := by simp
  have hlen : compiled.semantic_c1.c1.val.length = 16 := by rw [compiled.semantic_c1.c1.property, h16]
  have hh : compiled.semantic_c1.c1[i]! = compiled.semantic_c1.c1.val[i]'(by omega) := by
    rw [Array.getElem!_Nat_eq]; exact getElem!_pos _ i (by omega)
  rw [hh]
  exact hbank _ (List.getElem_mem _)

/-!
# Helper Loop Totality Lemmas for `apply_pool_v1_pair_forest_mask_material_v1`

Provides cell bounds + row-13 membership for `pool_v1_pair_forest_relation_free_mask_cells_v1`
and totality of each internal helper loop of `apply_mask_material_for_layout`.
-/

theorem row13_free (col : Nat) : forestCellFreeNat 13 col = true := by
  simp [forestCellFreeNat]

theorem row13_not_active_mask :
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[13 / 16]!).val (13 % 16) = false := by
  unfold aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  decide

private theorem mask_cells_inner_props (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (col : Usize) (hc : col.val < 16) :
    ∀ n (s : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      s.val + n = 1024 → cells.val.length + n < 1000000 →
      (∀ c ∈ cells.val, c.column.val < 16 ∧ c.row.val < 1024) →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
          { start := s, «end» := 1024#usize } cells col = ok cells' ∧
        cells'.val.length ≤ cells.val.length + n ∧
        (∀ c ∈ cells.val, c ∈ cells'.val) ∧
        (∀ c ∈ cells'.val, c.column.val < 16 ∧ c.row.val < 1024) ∧
        (∀ r, s.val ≤ r → r < 1024 → forestCellFreeNat r col.val = true →
          ∃ c ∈ cells'.val, c.column.val = col.val ∧ c.row.val = r) := by
  intro n
  induction n with
  | zero =>
    intro s cells hs _ hbd
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
        { start := s, «end» := 1024#usize } cells = ok (ControlFlow.done cells) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
      rw [glue_range_next_ge s 1024#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    refine ⟨cells, ?_, by omega, fun _ h => h, hbd, fun r hr1 hr2 _ => by omega⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro s cells hs hlen hbd
    obtain ⟨s', hs'v, hnext⟩ := glue_range_next_lt platform s 1024#usize (by simp; omega) (by simp)
    have hcell := pool_v1_pair_forest_relation_free_mask_cell_v1_eq platform anyR pairEq s col
      (by omega) hc
    by_cases hf : forestCellFreeNat s.val col.val = true
    · have hlt_max : cells.val.length < Usize.max := by
        have hm := PlatformWord.usize_max_ge
        omega
      let newCell : aspis_statement.trace_v4.TraceCell :=
        { row := UScalar.cast .U16 s, column := UScalar.cast .U8 col }
      obtain ⟨cells1, hpush, hval1⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec cells newCell hlt_max)
      have hnew_col : newCell.column.val = col.val := by
        simp only [newCell, UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by change col.val < 2 ^ 8; omega)
      have hnew_row : newCell.row.val = s.val := by
        simp only [newCell, UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by change s.val < 2 ^ 16; omega)
      have hlen1 : cells1.val.length = cells.val.length + 1 := by simp [hval1]
      have hbd1 : ∀ c ∈ cells1.val, c.column.val < 16 ∧ c.row.val < 1024 := by
        intro c hc1
        rw [hval1, List.mem_append, List.mem_singleton] at hc1
        rcases hc1 with hc0 | rfl
        · exact hbd c hc0
        · exact ⟨by omega, by omega⟩
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells1)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hf]; simp only [bind_tc_eq, bind_ok, ↓reduceIte, lift]
        change alloc.vec.Vec.push cells newCell >>= _ = _
        rw [hpush]; simp only [bind_tc_eq, bind_ok]
      obtain ⟨cells', hrec, hlen', hsub', hbd', hmem'⟩ := ih s' cells1 (by omega)
        (by omega) hbd1
      refine ⟨cells', ?_, by omega,
        fun c hc0 => hsub' c (by rw [hval1]; exact List.mem_append_left _ hc0), hbd', ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · intro r hr1 hr2 hfr
        by_cases hrs : r = s.val
        · exact ⟨newCell, hsub' newCell (by rw [hval1]; exact List.mem_append_right _ (List.mem_singleton_self _)),
            hnew_col, by omega⟩
        · exact hmem' r (by omega) hr2 hfr
    · have hf_false : forestCellFreeNat s.val col.val = false := by
        cases h : forestCellFreeNat s.val col.val <;> simp_all
      have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body col
          { start := s, «end» := 1024#usize } cells =
          ok (ControlFlow.cont ({ start := s', «end» := 1024#usize }, cells)) := by
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hcell, hf_false]; simp only [bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨cells', hrec, hlen', hsub', hbd', hmem'⟩ := ih s' cells (by omega) (by omega) hbd
      refine ⟨cells', ?_, by omega, hsub', hbd', ?_⟩
      · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · intro r hr1 hr2 hfr
        have hrs : r ≠ s.val := by intro heq; subst heq; rw [hf_false] at hfr; cases hfr
        exact hmem' r (by omega) hr2 hfr

private theorem mask_cells_outer_props (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver) :
    ∀ n (col : Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell),
      col.val + n = 16 → cells.val.length + n * 1024 < 1000000 →
      (∀ c ∈ cells.val, c.column.val < 16 ∧ c.row.val < 1024) →
      ∃ cells',
        pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
          { start := col, «end» := 16#usize } cells = ok cells' ∧
        (∀ c ∈ cells.val, c ∈ cells'.val) ∧
        (∀ c ∈ cells'.val, c.column.val < 16 ∧ c.row.val < 1024) ∧
        (∀ c, col.val ≤ c → c < 16 →
          ∃ tc ∈ cells'.val, tc.column.val = c ∧ tc.row.val = 13) := by
  intro n
  induction n with
  | zero =>
    intro col cells hcol _ hbd
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
        { start := col, «end» := 16#usize } cells = ok (ControlFlow.done cells) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
      rw [glue_range_next_ge col 16#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    refine ⟨cells, ?_, fun _ h => h, hbd, fun c hc1 hc2 => by omega⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro col cells hcol hlen hbd
    obtain ⟨col', hcol'v, hnext⟩ := glue_range_next_lt platform col 16#usize (by simp; omega) (by simp)
    obtain ⟨cells1, hinner, hlen1, hsub1, hbd1, hmem1⟩ :=
      mask_cells_inner_props platform anyR pairEq col (by omega) 1024 0#usize cells
        (by simp) (by omega) hbd
    have hbody : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
        { start := col, «end» := 16#usize } cells =
        ok (ControlFlow.cont ({ start := col', «end» := 16#usize }, cells1)) := by
      unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
      rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      rw [glue_const_trace_rows platform]
      simp only [bind_tc_eq, bind_ok]
      rw [hinner]; simp only [bind_tc_eq, bind_ok]
    obtain ⟨cells', hrec, hsub', hbd', hmem'⟩ := ih col' cells1 (by omega) (by omega) hbd1
    refine ⟨cells', ?_, fun c hc0 => hsub' c (hsub1 c hc0), hbd', ?_⟩
    · unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
      exact hrec
    · intro c hc1 hc2
      by_cases hcc : c = col.val
      · obtain ⟨tc, htc, htc_c, htc_r⟩ := hmem1 13 (by simp) (by omega) (row13_free col.val)
        exact ⟨tc, hsub' tc htc, by omega, htc_r⟩
      · exact hmem' c (by omega) hc2

theorem forest_mask_cells_bounds_and_row13 (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (hcells : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells)) :
    (∀ c ∈ cells.val, c.column.val < 16 ∧ c.row.val < 1024) ∧
    (∀ col < 16, ∃ tc ∈ cells.val, tc.column.val = col ∧ tc.row.val = 13) := by
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  obtain ⟨cells', hloop, _, hbd, hmem⟩ := mask_cells_outer_props platform anyR pairEq
    16 0#usize (alloc.vec.Vec.new aspis_statement.trace_v4.TraceCell)
    (by simp) (by simp) (by intro c hc; simp [alloc.vec.Vec.new] at hc)
  have hok : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells') := by
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1 POOL_V1_PAIR_TRACE_COLUMNS
    rw [hsched]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hloop]; simp [bind_tc_eq, bind_ok]
  have heq : cells = cells' := core.result.Result.Ok.inj (Result.ok_injective (hcells.symm.trans hok))
  subst heq
  exact ⟨hbd, fun col hcol => hmem col (by simp) hcol⟩

theorem wrap_add_one_val (_platform : I1.PlatformWord64) (i : Usize) (hi : i.val + 1 < 2 ^ 32) :
    (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  PlatformWord.usize_wrapping_add_one i hi

private theorem any_m31_column_len_differs_loop_false (_platform : I1.PlatformWord64)
    (columns : Slice (alloc.vec.Vec aspis_core.field.M31)) (len : Usize)
    (hall : ∀ j < columns.val.length, (columns.val[j]!).val.length = len.val) :
    ∀ n (index : Usize), index.val + n = columns.val.length →
      any_m31_column_len_differs_loop columns len false index = ok false := by
  intro n
  induction n with
  | zero =>
    intro index hidx
    have hge : ¬ index < Slice.len columns := by
      intro hlt; have := (UScalar.lt_equiv index (Slice.len columns)).mp hlt; simp at this; omega
    unfold any_m31_column_len_differs_loop
    rw [loop]
    unfold any_m31_column_len_differs_loop.body
    simp [hge]
  | succ m ih =>
    intro index hidx
    have hlt_nat : index.val < columns.val.length := by omega
    have hlt : index < Slice.len columns := (UScalar.lt_equiv index (Slice.len columns)).mpr (by simpa)
    have hget : Slice.index_usize columns index = ok (columns.val[index.val]!) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt_nat, getElem!_pos columns.val index.val hlt_nat]
    have hlen_eq : alloc.vec.Vec.len (columns.val[index.val]!) = len :=
      UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val]; exact hall index.val hlt_nat)
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 := by
      have hmax : columns.val.length ≤ Usize.max := columns.length_ineq
      have hms : Usize.max < UScalar.size .Usize := by
        have hs := PlatformWord.two_pow_32_le_two_pow_usize_numBits
        rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
        omega
      rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hbody : any_m31_column_len_differs_loop.body columns len false index =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add index 1#usize)) := by
      unfold any_m31_column_len_differs_loop.body
      simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hlen_eq, bne_self_eq_false,
        any_or_step, Bool.false_eq_true, lift]
    unfold any_m31_column_len_differs_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add index 1#usize) (by omega)

theorem any_m31_column_len_differs_false (platform : I1.PlatformWord64)
    (columns : Slice (alloc.vec.Vec aspis_core.field.M31)) (len : Usize)
    (hall : ∀ j < columns.val.length, (columns.val[j]!).val.length = len.val) :
    any_m31_column_len_differs columns len = ok false := by
  unfold any_m31_column_len_differs
  exact any_m31_column_len_differs_loop_false platform columns len hall columns.val.length 0#usize (by simp)

theorem inactive_dependent_rows_loop_ok (_platform : I1.PlatformWord64)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hbd : ∀ c ∈ cells.val, c.column.val < 16 ∧ c.row.val < 1024) :
    ∀ n (index : Usize) (deps : Array (Option Usize) 16#usize),
      index.val + n = cells.val.length →
      (∀ col < 16, ∀ d, deps[col]! = some d → d.val < 1024 ∧ active.val[d.val]! = false) →
      ∃ deps',
        inactive_dependent_rows_loop cells active deps index = ok deps' ∧
        (∀ col < 16, ∀ d, deps'[col]! = some d → d.val < 1024 ∧ active.val[d.val]! = false) ∧
        (∀ col < 16, deps[col]!.isSome = true → deps'[col]!.isSome = true) ∧
        (∀ k, index.val ≤ k → k < cells.val.length →
          active.val[(cells.val[k]!).row.val]! = false →
          deps'[(cells.val[k]!).column.val]!.isSome = true) := by
  intro n
  induction n with
  | zero =>
    intro index deps hidx hinv
    have hge : ¬ index < Slice.len cells := by
      intro hlt; have := (UScalar.lt_equiv index (Slice.len cells)).mp hlt; simp at this; omega
    refine ⟨deps, ?_, hinv, fun _ _ h => h, fun k hk1 hk2 _ => by omega⟩
    unfold inactive_dependent_rows_loop
    rw [loop]
    unfold inactive_dependent_rows_loop.body
    simp [hge]
  | succ m ih =>
    intro index deps hidx hinv
    have hlt_nat : index.val < cells.val.length := by omega
    have hlt : index < Slice.len cells := (UScalar.lt_equiv index (Slice.len cells)).mpr (by simpa)
    let tc := cells.val[index.val]!
    have htc_mem : tc ∈ cells.val := by
      dsimp only [tc]; rw [getElem!_pos cells.val index.val hlt_nat]; exact List.getElem_mem _
    have ⟨hcol_lt, hrow_lt⟩ := hbd tc htc_mem
    have hget : Slice.index_usize cells index = ok tc := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt_nat]
      simp [tc, getElem!_pos cells.val index.val hlt_nat]
    let rowU : Usize := core.convert.num.FromUsizeU16.from tc.row
    let colU : Usize := core.convert.num.FromUsizeU8.from tc.column
    have hrowU : rowU.val = tc.row.val := core.convert.num.FromUsizeU16.from_val_eq tc.row
    have hcolU : colU.val = tc.column.val := core.convert.num.FromUsizeU8.from_val_eq tc.column
    have h1024 : (1024#usize).val = 1024 := rfl
    have ha_len : active.val.length = 1024 := by rw [active.property, h1024]
    have ha_get : Array.index_usize active rowU = ok (active.val[tc.row.val]!) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, hrowU, List.getElem?_eq_getElem (by omega),
        getElem!_pos active.val tc.row.val (by omega)]
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 := by
      have hmax : cells.val.length ≤ Usize.max := cells.length_ineq
      have hms : Usize.max < UScalar.size .Usize := by
        have hs := PlatformWord.two_pow_32_le_two_pow_usize_numBits
        rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
        omega
      rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    cases hact : active.val[tc.row.val]!
    · have h16 : (16#usize).val = 16 := by simp
      have hd_len : deps.val.length = 16 := by rw [deps.property, h16]
      have hcol_bound : colU.val < deps.val.length := by omega
      let deps1 := deps.set colU (some rowU)
      have hupd : Array.update deps colU (some rowU) = ok deps1 := by
        unfold Array.update
        rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hcol_bound]
        rfl
      have hdeps1_eq : deps1 = deps.set colU (some rowU) := rfl
      have hstep : inactive_dependent_rows_step deps tc active = ok deps1 := by
        unfold inactive_dependent_rows_step
        simp only [lift, bind_ok]
        change (do let b ← Array.index_usize active rowU; if b then ok deps else Array.update deps colU (some rowU)) = ok deps1
        rw [ha_get, hact]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hupd]
      have hinv1 : ∀ col < 16, ∀ d, deps1[col]! = some d → d.val < 1024 ∧ active.val[d.val]! = false := by
        intro col hcol d hd
        rw [hdeps1_eq] at hd
        by_cases hcc : colU.val = col
        · rw [Array.getElem!_Nat_set_eq deps colU col (some rowU) ⟨hcc, by simp [Array.length, hd_len]; omega⟩] at hd
          have hdeq : d = rowU := (Option.some.inj hd).symm
          rw [hdeq, hrowU]; exact ⟨hrow_lt, hact⟩
        · rw [Array.getElem!_Nat_set_ne deps colU col (some rowU) hcc] at hd
          exact hinv col hcol d hd
      obtain ⟨deps', hrec, hinv', hmono', hseen'⟩ := ih (Std.Usize.wrapping_add index 1#usize) deps1
        (by omega) hinv1
      have hbody : inactive_dependent_rows_loop.body cells active deps index =
          ok (ControlFlow.cont (deps1, Std.Usize.wrapping_add index 1#usize)) := by
        unfold inactive_dependent_rows_loop.body
        simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hstep, lift]
      refine ⟨deps', ?_, hinv', ?_, ?_⟩
      · unfold inactive_dependent_rows_loop
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · intro col hcol hsome
        apply hmono' col hcol
        rw [hdeps1_eq]
        by_cases hcc : colU.val = col
        · rw [Array.getElem!_Nat_set_eq deps colU col (some rowU) ⟨hcc, by simp [Array.length, hd_len]; omega⟩]; rfl
        · rw [Array.getElem!_Nat_set_ne deps colU col (some rowU) hcc]; exact hsome
      · intro k hk1 hk2 hka
        by_cases hki : k = index.val
        · subst hki
          apply hmono' tc.column.val hcol_lt
          rw [hdeps1_eq, Array.getElem!_Nat_set_eq deps colU tc.column.val (some rowU) ⟨hcolU, by simp [Array.length, hd_len]; omega⟩]; rfl
        · exact hseen' k (by omega) hk2 hka
    · have hstep : inactive_dependent_rows_step deps tc active = ok deps := by
        unfold inactive_dependent_rows_step
        simp only [lift, bind_ok]
        change (do let b ← Array.index_usize active rowU; if b then ok deps else Array.update deps colU (some rowU)) = ok deps
        rw [ha_get, hact]; simp
      obtain ⟨deps', hrec, hinv', hmono', hseen'⟩ := ih (Std.Usize.wrapping_add index 1#usize) deps
        (by omega) hinv
      have hbody : inactive_dependent_rows_loop.body cells active deps index =
          ok (ControlFlow.cont (deps, Std.Usize.wrapping_add index 1#usize)) := by
        unfold inactive_dependent_rows_loop.body
        simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hstep, lift]
      refine ⟨deps', ?_, hinv', hmono', ?_⟩
      · unfold inactive_dependent_rows_loop
        rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
        exact hrec
      · intro k hk1 hk2 hka
        by_cases hki : k = index.val
        · subst hki; rw [hact] at hka; cases hka
        · exact hseen' k (by omega) hk2 hka

theorem any_dependent_is_none_loop_false (platform : I1.PlatformWord64)
    (deps : Array (Option Usize) 16#usize)
    (hsome : ∀ col < 16, deps[col]!.isSome = true) :
    ∀ n (index : Usize), index.val + n = 16 →
      any_dependent_is_none_loop deps false index = ok false := by
  intro n
  induction n with
  | zero =>
    intro index hidx
    have hge : ¬ index < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS := by
      intro hlt
      have := (UScalar.lt_equiv index aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mp hlt
      simp [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS] at this; omega
    unfold any_dependent_is_none_loop
    rw [loop]; unfold any_dependent_is_none_loop.body
    simp [hge]
  | succ m ih =>
    intro index hidx
    have hlt_nat : index.val < 16 := by omega
    have hlt : index < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS :=
      (UScalar.lt_equiv index aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mpr
        (by simpa [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS])
    have h16 : (16#usize).val = 16 := by simp
    have hd_len : deps.val.length = 16 := by rw [deps.property, h16]
    have hget : Array.index_usize deps index = ok (deps[index.val]!) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      simp [Array.getElem!_Nat_eq, getElem!_pos deps.val index.val (by omega)]
    have hnot_none : core.option.Option.is_none (deps[index.val]!) = false := by
      have hs := hsome index.val hlt_nat
      cases ho : deps[index.val]! with
      | none => rw [ho] at hs; cases hs
      | some _ => rfl
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      wrap_add_one_val platform index (by omega)
    have hbody : any_dependent_is_none_loop.body deps false index =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add index 1#usize)) := by
      unfold any_dependent_is_none_loop.body
      simp only [hlt, ↓reduceIte, hget, bind_tc_eq, bind_ok, hnot_none, any_or_step,
        Bool.false_eq_true, lift]
    unfold any_dependent_is_none_loop
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add index 1#usize) (by omega)

private theorem vec_index_usize_ok {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!) := by
  unfold alloc.vec.Vec.index; dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
  unfold core.slice.index.Usize.index
  obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec v.slice i hi)
  rw [hx, hxv, getElem!_pos v.val i.val hi]; rfl

private theorem vec_index_mut_usize_ok {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val]!, fun x' => v.set i x') := by
  unfold alloc.vec.Vec.index_mut; dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref_mut]
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize
  have hgs : Slice.index_usize v.slice i = ok (v.val[i.val]!) := vec_index_usize_ok v i hi
  rw [hgs]; simp only [bind_tc_eq, bind_ok]
  rfl

private theorem add_cell_mask_total
    (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (cell : aspis_statement.trace_v4.TraceCell) (mask : aspis_core.field.M31)
    (hinv : GlueTraceInv trace) (hcol : cell.column.val < 16) (hrow : cell.row.val < 1024)
    (hmask : CanonM31 mask) :
    ∃ t', add_cell_mask trace cell mask = ok t' ∧ GlueTraceInv t' := by
  let colU := core.convert.num.FromUsizeU8.from cell.column
  let rowU := core.convert.num.FromUsizeU16.from cell.row
  have hcolU : colU.val = cell.column.val := core.convert.num.FromUsizeU8.from_val_eq cell.column
  have hrowU : rowU.val = cell.row.val := core.convert.num.FromUsizeU16.from_val_eq cell.row
  have h16 : (16#usize).val = 16 := by simp
  have hc16 : trace.c1.val.length = 16 := by rw [trace.c1.property, h16]
  let v := trace.c1[cell.column.val]!
  have ⟨hvlen, hvcan⟩ := hinv cell.column.val hcol
  have hvlen' : v.val.length = 1024 := hvlen
  have hrow_lt_v : rowU.val < v.val.length := by rw [hrowU, hvlen']; exact hrow
  have hget_v : Array.index_usize trace.c1 colU = ok v := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, hcolU, List.getElem?_eq_getElem (by omega)]
    simp [v, Array.getElem!_Nat_eq, getElem!_pos trace.c1.val cell.column.val (by omega)]
  have hget_m : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU =
      ok (v.val[rowU.val]!) := vec_index_usize_ok v rowU hrow_lt_v
  have hm_can : CanonM31 (v.val[rowU.val]!) := by
    rw [getElem!_pos v.val rowU.val hrow_lt_v]; exact hvcan _ (List.getElem_mem _)
  obtain ⟨m1, hm1, hm1_can, _⟩ := m31_add_refines (v.val[rowU.val]!) mask hm_can hmask
  have hmut_arr : Array.index_mut_usize trace.c1 colU = ok (v, fun v' => trace.c1.set colU v') := by
    unfold Array.index_mut_usize
    rw [hget_v]; simp only [bind_tc_eq, bind_ok]
  have hmut_vec : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU =
      ok (v.val[rowU.val]!, fun x' => v.set rowU x') := vec_index_mut_usize_ok v rowU hrow_lt_v
  let t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation :=
    { c1 := trace.c1.set colU (v.set rowU m1) }
  have hok : add_cell_mask trace cell mask = ok t' := by
    unfold add_cell_mask
    simp only [lift, bind_ok]
    change (do
      let v0 ← Array.index_usize trace.c1 colU
      let m0 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v0 rowU
      let m1' ← aspis_core.field.M31.add m0 mask
      let (v1, back) ← Array.index_mut_usize trace.c1 colU
      let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v1 rowU
      ok ({ c1 := back (back1 m1') } : aspis_statement.state_only_trace.StateOnlyTraceFoundation)) = ok t'
    rw [hget_v, bind_ok, hget_m, bind_ok, hm1, bind_ok, hmut_arr, bind_ok]
    change (do
      let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v rowU
      ok ({ c1 := trace.c1.set colU (back1 m1) } : aspis_statement.state_only_trace.StateOnlyTraceFoundation)) = ok t'
    rw [hmut_vec, bind_ok]; rfl
  have hinv' : GlueTraceInv t' := by
    intro i hi
    by_cases hic : colU.val = i
    · dsimp only [t']
      rw [Array.getElem!_Nat_set_eq trace.c1 colU i (v.set rowU m1) ⟨hic, by simp [Array.length, hc16]; omega⟩]
      rw [alloc.vec.Vec.set_val_eq]
      refine ⟨by rw [List.length_set]; exact hvlen', ?_⟩
      intro y hy
      rcases mem_of_mem_set hy with hy | rfl
      · exact hvcan y hy
      · exact hm1_can
    · dsimp only [t']
      rw [Array.getElem!_Nat_set_ne trace.c1 colU i (v.set rowU m1) hic]
      exact hinv i hi
  exact ⟨t', hok, hinv'⟩

theorem add_cell_masks_loop_total (_platform : I1.PlatformWord64)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (masks : alloc.vec.Vec aspis_core.field.M31)
    (hbd : ∀ c ∈ cells.val, c.column.val < 16 ∧ c.row.val < 1024)
    (hlen : masks.val.length = cells.val.length)
    (hcan : ∀ x ∈ masks.val, CanonM31 x) :
    ∀ n (index : Usize) (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
      index.val + n = cells.val.length → GlueTraceInv trace →
      ∃ out, add_cell_masks_loop trace cells masks index = ok out ∧ GlueTraceInv out := by
  intro n
  induction n with
  | zero =>
    intro index trace hidx hinv
    have hge : ¬ index < Slice.len cells := by
      intro hlt; have := (UScalar.lt_equiv index (Slice.len cells)).mp hlt; simp at this; omega
    refine ⟨trace, ?_, hinv⟩
    unfold add_cell_masks_loop
    rw [loop]; unfold add_cell_masks_loop.body
    simp [hge]
  | succ m ih =>
    intro index trace hidx hinv
    have hlt_nat : index.val < cells.val.length := by omega
    have hlt : index < Slice.len cells := (UScalar.lt_equiv index (Slice.len cells)).mpr (by simpa)
    let tc := cells.val[index.val]!
    let mk := masks.val[index.val]!
    have hget_c : Slice.index_usize cells index = ok tc := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt_nat]
      simp [tc, getElem!_pos cells.val index.val hlt_nat]
    have hlt_m : index.val < masks.val.length := by omega
    have hget_m : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) masks index = ok mk :=
      vec_index_usize_ok masks index hlt_m
    have htc_mem : tc ∈ cells.val := by
      dsimp only [tc]; rw [getElem!_pos cells.val index.val hlt_nat]; exact List.getElem_mem _
    have hmk_mem : mk ∈ masks.val := by
      dsimp only [mk]; rw [getElem!_pos masks.val index.val hlt_m]; exact List.getElem_mem _
    obtain ⟨t1, ht1, hinv1⟩ := add_cell_mask_total trace tc mk hinv
      (hbd tc htc_mem).1 (hbd tc htc_mem).2 (hcan mk hmk_mem)
    have hstep_val : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 := by
      have hmax : cells.val.length ≤ Usize.max := cells.length_ineq
      have hms : Usize.max < UScalar.size .Usize := by
        have hs := PlatformWord.two_pow_32_le_two_pow_usize_numBits
        rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
        omega
      rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨out, hout, hinv_out⟩ := ih (Std.Usize.wrapping_add index 1#usize) t1 (by omega) hinv1
    have hbody : add_cell_masks_loop.body cells masks trace index =
        ok (ControlFlow.cont (t1, Std.Usize.wrapping_add index 1#usize)) := by
      unfold add_cell_masks_loop.body
      simp only [hlt, ↓reduceIte, hget_c, bind_tc_eq, bind_ok, hget_m, ht1, lift]
    refine ⟨out, ?_, hinv_out⟩
    unfold add_cell_masks_loop
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact hout

theorem balance_trace_columns_loop_total (platform : I1.PlatformWord64)
    (deps : Array (Option Usize) 16#usize) (active : Array Bool 1024#usize)
    (masks : Array U16 64#usize)
    (hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16))
    (hdeps : ∀ col < 16, ∃ d, deps[col]! = some d ∧ d.val < 1024 ∧ active.val[d.val]! = false) :
    ∀ n (col : Usize) (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
      col.val + n = 16 → GlueTraceInv trace →
      (∀ c < col.val, prover.inactive_sum_m31 (alloc.vec.Vec.deref (trace.c1[c]!)) masks = ok aspis_core.field.M31.ZERO) →
      ∃ out, balance_trace_columns_loop trace deps active col = ok (.Ok (), out) ∧
        GlueTraceInv out ∧
        (∀ c < 16, prover.inactive_sum_m31 (alloc.vec.Vec.deref (out.c1[c]!)) masks = ok aspis_core.field.M31.ZERO) := by
  intro n
  induction n with
  | zero =>
    intro col trace hcol hinv hbal
    have hge : ¬ col < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS := by
      intro hlt
      have := (UScalar.lt_equiv col aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mp hlt
      simp [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS] at this; omega
    refine ⟨trace, ?_, hinv, fun c hc => hbal c (by omega)⟩
    unfold balance_trace_columns_loop
    rw [loop]; unfold balance_trace_columns_loop.body
    simp [hge]
  | succ m ih =>
    intro col trace hcol hinv hbal
    have hlt_nat : col.val < 16 := by omega
    have hlt : col < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS :=
      (UScalar.lt_equiv col aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mpr
        (by simpa [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS])
    have h16 : (16#usize).val = 16 := by simp
    have hc16 : trace.c1.val.length = 16 := by rw [trace.c1.property, h16]
    have hd16 : deps.val.length = 16 := by rw [deps.property, h16]
    let v := trace.c1[col.val]!
    obtain ⟨d, hdep_eq, hd_lt, hd_inact⟩ := hdeps col.val hlt_nat
    have hget_v : Array.index_usize trace.c1 col = ok v := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      simp [v, Array.getElem!_Nat_eq, getElem!_pos trace.c1.val col.val (by omega)]
    have hmut : Array.index_mut_usize trace.c1 col = ok (v, fun v' => trace.c1.set col v') := by
      unfold Array.index_mut_usize
      rw [hget_v]; simp only [bind_tc_eq, bind_ok]
    have hget_d : Array.index_usize deps col = ok (some d) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      have hpos : deps.val[col.val]'(by omega) = some d := by
        have h := hdep_eq
        rw [Array.getElem!_Nat_eq, getElem!_pos deps.val col.val (by omega)] at h
        exact h
      rw [hpos]
    have ⟨hvlen, hvcan⟩ := hinv col.val hlt_nat
    let dm := alloc.vec.Vec.deref_mut v
    have hdm_len : dm.1.val.length = 1024 := by
      cases v; exact hvlen
    obtain ⟨s1, hs1, hs1_len, hs1_can, hs1_zero⟩ :=
      balanceM31Table_inactive_sum_zero platform dm.1 hdm_len (by cases v; exact hvcan)
        d hd_lt active masks hmatch hd_inact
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
          dsimp only [t1]
          exact Array.getElem!_Nat_set_ne trace.c1 col j (dm.2 s1) hjc
        rw [hset]; exact hinv j hj
    have hstep_val : (Std.Usize.wrapping_add col 1#usize).val = col.val + 1 :=
      wrap_add_one_val platform col (by omega)
    have hbal1 : ∀ c < (Std.Usize.wrapping_add col 1#usize).val,
        prover.inactive_sum_m31 (alloc.vec.Vec.deref (t1.c1[c]!)) masks = ok aspis_core.field.M31.ZERO := by
      intro c hc
      rw [hstep_val] at hc
      by_cases hcc : col.val = c
      · have hset : alloc.vec.Vec.deref (t1.c1[c]!) = s1 := by
          dsimp only [t1]
          rw [Array.getElem!_Nat_set_eq trace.c1 col c (dm.2 s1) ⟨hcc, by simp [Array.length, hc16]; omega⟩]
          apply Slice.ext; simp only [dm, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut, Slice.from_val]; rfl
        rw [hset]; exact hs1_zero
      · have hset : t1.c1[c]! = trace.c1[c]! := by
          dsimp only [t1]
          exact Array.getElem!_Nat_set_ne trace.c1 col c (dm.2 s1) hcc
        rw [hset]; exact hbal c (by omega)
    obtain ⟨out, hout, hinv_out, hbal_out⟩ :=
      ih (Std.Usize.wrapping_add col 1#usize) t1 (by omega) hinv1 hbal1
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
      simp only [core.option.Option.unwrap, ofOption, bind_ok, hs1']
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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine ⟨out, ?_, hinv_out, hbal_out⟩
    unfold balance_trace_columns_loop
    rw [loop]; simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact hout

end PTOP.R2L.Glue
