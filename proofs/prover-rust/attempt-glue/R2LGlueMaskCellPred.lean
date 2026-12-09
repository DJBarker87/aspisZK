import RegistryForestSchedule10
import R2LGlueStdRows
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.fee_conservation
attribute [local instance] Classical.propDecidable

/-!
# Frozen `pin3` Relation-Free Mask Cell Predicate (`pool_v1_pair_forest_relation_free_mask_cell_v1`)

Proves symbolically that `pool_v1_pair_forest_relation_free_mask_cell_v1 row col` agrees with
the closed-form `Bool` predicate `forestCellFreeNat row.val col.val` for all `row < 1024`, `col < 16`,
using the owner-adopted `rangeUsizeProver` and `pairUsizeEqProver` for `fee_conservation.is_partial_bit_cell`.
-/

theorem glue_usize_numBits (_platform : I1.PlatformWord64) : 32 ≤ UScalarTy.Usize.numBits :=
  PlatformWord.usize_numBits_ge_32

theorem glue_usize_max_ge (_platform : I1.PlatformWord64) : 1000000 ≤ UScalar.max .Usize := by
  have hm := PlatformWord.uscalar_usize_max_ge
  omega

theorem glue_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

theorem glue_usize_wrapping_sub_val (a b : Usize)
    (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have h1 : (Std.Usize.wrapping_sub a b).val = (a.bv - b.bv).toNat := rfl
  rw [h1, BitVec.toNat_sub_of_le (by change b.val ≤ a.val; exact h)]
  rfl

theorem glue_usize_wrapping_mul_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 1000000) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b (by omega)

theorem glue_usize_xor_val (a b : Usize) :
    (a ^^^ b).val = a.val ^^^ b.val := by
  have h1 : (a ^^^ b).val = (a.bv ^^^ b.bv).toNat := rfl
  rw [h1, BitVec.toNat_xor]
  rfl

theorem glue_usize_div_ok (a b : Usize) (hb : b.val ≠ 0) :
    ∃ c : Usize, a / b = ok c ∧ c.val = a.val / b.val := by
  have hne : b.bv ≠ 0#System.Platform.numBits := by
    intro h; apply hb; change b.bv.toNat = 0; rw [h]; simp
  refine ⟨⟨a.bv / b.bv⟩, ?_, ?_⟩
  · simp [HDiv.hDiv, UScalar.div, hne]
  · change (a.bv / b.bv).toNat = a.val / b.val
    rw [BitVec.toNat_udiv]; rfl

theorem glue_usize_rem_ok (a b : Usize) (hb : b.val ≠ 0) :
    ∃ c : Usize, a % b = ok c ∧ c.val = a.val % b.val := by
  refine ⟨⟨a.bv % b.bv⟩, ?_, ?_⟩
  · simp [HMod.hMod, UScalar.rem, hb]
  · change (a.bv % b.bv).toNat = a.val % b.val
    rw [BitVec.toNat_umod]; rfl

def glueMkUsize (n : Nat) : Usize :=
  ⟨BitVec.ofNat System.Platform.numBits n⟩

theorem glueMkUsize_val (_platform : I1.PlatformWord64) (n : Nat) (hn : n < 1000000) :
    (glueMkUsize n).val = n := by
  change (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by omega)

theorem glue_range_next_lt (platform : I1.PlatformWord64)
    (s e : Usize) (hlt : s.val < e.val) (he : e.val < 1000000) :
    ∃ s' : Usize, s'.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        ok (some s, { start := s', «end» := e }) := by
  have hm := glue_usize_max_ge platform
  have hmax : s.val < UScalar.max .Usize := by omega
  let s' := glueMkUsize (s.val + 1)
  have hs'v : s'.val = s.val + 1 := glueMkUsize_val platform (s.val + 1) (by omega)
  refine ⟨s', hs'v, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, hlt, bind_tc_eq, bind_ok]
  apply UScalar.eq_of_val_eq
  rw [hs'v]
  exact Usize.ofNatCore_val_eq _

theorem glue_range_next_ge (s e : Usize) (hge : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hnotlt : ¬ (s.val < e.val) := by omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, hnotlt]

theorem glue_const_trace_rows (_platform : I1.PlatformWord64) :
    POOL_V1_PAIR_TRACE_ROWS = ok 1024#usize := by
  unfold POOL_V1_PAIR_TRACE_ROWS
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 10#i32
    (by decide) (by decide) (by decide) 1024#usize (by decide)

private theorem usize_add_lit (_platform : I1.PlatformWord64) (a b c : Usize)
    (h : a.val + b.val = c.val) (hc : c.val < 1000000) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := PlatformWord.usize_add_ok a b (by omega)
  have hzc : z = c := UScalar.eq_of_val_eq (hzv.trans h)
  rwa [← hzc]

private theorem usize_mul_lit (_platform : I1.PlatformWord64) (a b c : Usize)
    (h : a.val * b.val = c.val) (hc : c.val < 1000000) : a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := PlatformWord.usize_mul_ok a b (by omega)
  have hzc : z = c := UScalar.eq_of_val_eq (hzv.trans h)
  rwa [← hzc]

private theorem const_poseidon_blocks (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_POSEIDON_BLOCKS = ok 54#usize := by
  unfold POOL_V1_PAIR_POSEIDON_BLOCKS POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS
    POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS
  exact usize_add_lit platform 34#usize 20#usize 54#usize rfl (by simp)

private theorem const_poseidon_row_end (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_POSEIDON_ROW_END = ok 864#usize := by
  unfold POOL_V1_PAIR_POSEIDON_ROW_END POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [const_poseidon_blocks platform]
  simp only [bind_tc_eq, bind_ok]
  exact usize_mul_lit platform 54#usize 16#usize 864#usize rfl (by simp)

private theorem const_path_aux_row_start (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_PATH_AUX_ROW_START = ok 864#usize := by
  unfold POOL_V1_PAIR_PATH_AUX_ROW_START; exact const_poseidon_row_end platform

private theorem const_path_aux_row_end (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_PATH_AUX_ROW_END = ok 960#usize := by
  unfold POOL_V1_PAIR_PATH_AUX_ROW_END POOL_V1_PAIR_PATH_AUX_BLOCKS POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [usize_mul_lit platform 6#usize 16#usize 96#usize rfl (by simp),
    const_path_aux_row_start platform]
  simp only [bind_tc_eq, bind_ok]
  exact usize_add_lit platform 864#usize 96#usize 960#usize rfl (by simp)

private theorem const_value_aux_row_start (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_VALUE_AUX_ROW_START = ok 960#usize := by
  unfold POOL_V1_PAIR_VALUE_AUX_ROW_START; exact const_path_aux_row_end platform

private theorem const_input_occ_row (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = ok 969#usize := by
  unfold POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW
  rw [const_value_aux_row_start platform]
  simp only [bind_tc_eq, bind_ok]
  exact usize_add_lit platform 960#usize 9#usize 969#usize rfl (by simp)

private theorem const_output_occ_row (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = ok 970#usize := by
  unfold POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW
  rw [const_value_aux_row_start platform]
  simp only [bind_tc_eq, bind_ok]
  exact usize_add_lit platform 960#usize 10#usize 970#usize rfl (by simp)

private theorem const_occ_col_end (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok 10#usize := by
  unfold POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START
  exact usize_add_lit platform 2#usize 8#usize 10#usize rfl (by simp)

private theorem const_input_side_col (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN = ok 10#usize := by
  unfold POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN; exact const_occ_col_end platform

private theorem const_forest_path_aux_start (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = ok 912#usize := by
  unfold POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
  exact usize_mul_lit platform 57#usize 16#usize 912#usize rfl (by simp)

private theorem const_forest_value_aux_start (platform : I1.PlatformWord64) :
    POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
  unfold POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  exact usize_mul_lit platform 63#usize 16#usize 1008#usize rfl (by simp)

/-! ### Closed-form cell predicate -/

def partialBitCell1008 (r c : Nat) : Bool :=
  (r == 1014 && 3 ≤ c && c < 13) ||
  (r == 1015 && 2 ≤ c && c < 16) ||
  (r == 1018 && 10 ≤ c && c < 16)

def forestPathAuxUsedNat (r c : Nat) : Bool :=
  let m := r % 16
  ((m == 1 || m == 5 || m == 9 || m == 13) && c ≤ 8) ||
  (m == 2 || m == 6 || m == 10 || m == 14)

def valueFeeAuxUsedNat (r c : Nat) : Bool :=
  let k := r - 1008
  if k < 6 then decide (c ≤ 10)
  else if k == 6 then decide (c < 13)
  else if k == 7 then true
  else if k == 8 then decide (c ≤ 10)
  else if k == 9 then decide (c ≤ 10)
  else if k == 10 then true
  else if k == 12 then decide (c ≤ 10)
  else if k == 14 then decide (c ≤ 10)
  else false

def forestCellFreeNat (r c : Nat) : Bool :=
  if r < 912 then decide (r % 16 ≥ 13)
  else if r < 1008 then !forestPathAuxUsedNat r c
  else !valueFeeAuxUsedNat r c

/-! ### Equivalence with `ProverAspis` -/

private theorem if_eq_pair_ok {α : Type} (a row b col : Usize) (c : α) :
    (let (cell_row, cell_column) := (a, b)
     if cell_row = row then ok (decide (cell_column = col), c) else ok (false, c)) =
    ok (decide ((a, b) = (row, col)), c) := by
  dsimp only
  by_cases h : a = row
  · subst h; simp
  · simp [h]

private theorem is_partial_bit_cell_1008_eq (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (row col : Usize) (hr : row.val < 1024) (hc : col.val < 16) :
    is_partial_bit_cell 1008#usize row col = ok (partialBitCell1008 row.val col.val) := by
  unfold is_partial_bit_cell
  let pred : Nat → Bool := fun b =>
    if b < 10 then (row.val == 1014 && col.val == 3 + b)
    else if b < 24 then (row.val == 1015 && col.val == 2 + b - 10)
    else (row.val == 1018 && col.val == 10 + b - 24)
  have hcall : ∀ i : Usize, (0#usize).val ≤ i.val → i.val < (30#usize).val →
      is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        (1008#usize, row, col) i = ok (pred i.val, (1008#usize, row, col)) := by
    intro i _ hi
    unfold is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
    simp only [uncurry_apply_pair, partial_bit_cell, bind_tc_eq, bind_ok, lift]
    have hi30 : i.val < 30 := hi
    by_cases h10 : i.val < 10
    · have h10' : i < 10#usize := h10
      simp only [h10', ↓reduceIte, bind_tc_eq, bind_ok, lift]
      refine (if_eq_pair_ok _ row _ col _).trans ?_; congr 2
      have ha1 := glue_usize_wrapping_add_val platform 1008#usize 6#usize (by simp)
      have ha2 := glue_usize_wrapping_add_val platform 3#usize i (by simp; omega)
      simp only [pred, h10, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h1, ha1]; simp, by rw [← h2, ha2]; simp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨UScalar.eq_of_val_eq (by rw [ha1]; simp; omega),
               UScalar.eq_of_val_eq (by rw [ha2]; simp; omega)⟩
    · have h10' : ¬ (i < 10#usize) := h10
      simp only [h10', ↓reduceIte]
      by_cases h24 : i.val < 24
      · have h24' : i < 24#usize := h24
        simp only [h24', ↓reduceIte, bind_tc_eq, bind_ok, lift]
        refine (if_eq_pair_ok _ row _ col _).trans ?_; congr 2
        have ha1 := glue_usize_wrapping_add_val platform 1008#usize 7#usize (by simp)
        have ha2 := glue_usize_wrapping_add_val platform 2#usize i (by simp; omega)
        have hs2 := glue_usize_wrapping_sub_val (Std.Usize.wrapping_add 2#usize i) 10#usize
          (by rw [ha2]; simp; omega)
        simp only [pred, h10, h24, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [← h1, ha1]; simp, by rw [← h2, hs2, ha2]; simp⟩
        · rintro ⟨h1, h2⟩
          exact ⟨UScalar.eq_of_val_eq (by rw [ha1]; simp; omega),
                 UScalar.eq_of_val_eq (by rw [hs2, ha2]; simp; omega)⟩
      · have h24' : ¬ (i < 24#usize) := h24
        simp only [h24', ↓reduceIte, bind_tc_eq, bind_ok, lift]
        refine (if_eq_pair_ok _ row _ col _).trans ?_; congr 2
        have ha1 := glue_usize_wrapping_add_val platform 1008#usize 10#usize (by simp)
        have ha2 := glue_usize_wrapping_add_val platform 10#usize i (by simp; omega)
        have hs2 := glue_usize_wrapping_sub_val (Std.Usize.wrapping_add 10#usize i) 24#usize
          (by rw [ha2]; simp; omega)
        simp only [pred, h10, h24, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [← h1, ha1]; simp, by rw [← h2, hs2, ha2]; simp⟩
        · rintro ⟨h1, h2⟩
          exact ⟨UScalar.eq_of_val_eq (by rw [ha1]; simp; omega),
                 UScalar.eq_of_val_eq (by rw [hs2, ha2]; simp; omega)⟩
  obtain ⟨_, hany⟩ := anyR
    is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
    (1008#usize, row, col) 0#usize 30#usize pred hcall
  rw [hany]
  simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  simp only [partialBitCell1008, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb_mem, hpb⟩
    rw [List.mem_range'] at hb_mem
    rcases hb_mem with ⟨k, hk, rfl⟩
    simp only [show (0#usize).val = 0 from rfl, show (30#usize).val = 30 from rfl] at hk ⊢
    simp only [pred] at hpb
    split_ifs at hpb with h10 h24
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpb
      left; left; exact ⟨⟨hpb.1, by omega⟩, by omega⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpb
      left; right; exact ⟨⟨hpb.1, by omega⟩, by omega⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpb
      right; exact ⟨⟨hpb.1, by omega⟩, by omega⟩
  · rintro ((⟨⟨hr14, h1⟩, h2⟩ | ⟨⟨hr15, h1⟩, h2⟩) | ⟨⟨hr18, h1⟩, h2⟩)
    · refine ⟨col.val - 3, List.mem_range'.mpr ⟨col.val - 3, by simp; omega, by simp⟩, ?_⟩
      simp [pred, hr14, show col.val - 3 < 10 by omega]; omega
    · refine ⟨col.val + 8, List.mem_range'.mpr ⟨col.val + 8, by simp; omega, by simp⟩, ?_⟩
      simp [pred, hr15, show ¬ (col.val + 8 < 10) by omega, show col.val + 8 < 24 by omega]; omega
    · refine ⟨col.val + 14, List.mem_range'.mpr ⟨col.val + 14, by simp; omega, by simp⟩, ?_⟩
      simp [pred, hr18, show ¬ (col.val + 14 < 10) by omega, show ¬ (col.val + 14 < 24) by omega]; omega

private theorem forest_path_base_row_val (platform : I1.PlatformWord64)
    (level : Usize) (hl : level.val < 24) :
    ∃ base : Usize,
      pool_v1_pair_forest_path_base_row_v1 level = ok (some base) ∧
      base.val = 912 + 16 * (level.val / 4) + (1 + 4 * (level.val % 4)) := by
  unfold pool_v1_pair_forest_path_base_row_v1 POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
    POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK POOL_V1_PAIR_TRACE_BLOCK_ROWS
  have hnotge : ¬ (level ≥ 24#usize) := by change ¬ (24 ≤ level.val); omega
  simp only [hnotge, ↓reduceIte]
  obtain ⟨q, hq, hqv⟩ := glue_usize_div_ok level 4#usize (by decide)
  obtain ⟨r, hr, hrv⟩ := glue_usize_rem_ok level 4#usize (by decide)
  rw [show (4#usize).val = 4 from rfl] at hqv hrv
  rw [hq, const_forest_path_aux_start platform]
  simp only [bind_tc_eq, bind_ok, lift]
  rw [hr]; simp only [bind_tc_eq, bind_ok]
  have hq6 : q.val < 6 := by omega
  have hr4 : r.val < 4 := by omega
  have ha1 : Array.index_usize POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 q =
      ok (Array.make 4#usize [1#usize, 5#usize, 9#usize, 13#usize]) := by
    have : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 := by omega
    rcases this with h | h | h | h | h | h <;>
    · unfold Array.index_usize POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1
      simp [Array.getElem?_Usize_eq, h]
  rw [ha1]; simp only [bind_tc_eq, bind_ok]
  have ha2 : ∃ off : Usize,
      Array.index_usize (Array.make 4#usize [1#usize, 5#usize, 9#usize, 13#usize]) r = ok off ∧
      off.val = 1 + 4 * r.val := by
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
    rcases this with h | h | h | h
    · refine ⟨1#usize, ?_, by rw [h]; rfl⟩
      unfold Array.index_usize; simp [Array.getElem?_Usize_eq, h]
    · refine ⟨5#usize, ?_, by rw [h]; rfl⟩
      unfold Array.index_usize; simp [Array.getElem?_Usize_eq, h]
    · refine ⟨9#usize, ?_, by rw [h]; rfl⟩
      unfold Array.index_usize; simp [Array.getElem?_Usize_eq, h]
    · refine ⟨13#usize, ?_, by rw [h]; rfl⟩
      unfold Array.index_usize; simp [Array.getElem?_Usize_eq, h]
  obtain ⟨off, hoff, hoffv⟩ := ha2
  rw [hoff]; simp only [bind_tc_eq, bind_ok, lift]
  refine ⟨_, rfl, ?_⟩
  have hm := glue_usize_wrapping_mul_val platform q 16#usize (by simp; omega)
  have ha3 := glue_usize_wrapping_add_val platform 912#usize (Std.Usize.wrapping_mul q 16#usize)
    (by rw [hm]; simp; omega)
  have ha4 := glue_usize_wrapping_add_val platform
    (Std.Usize.wrapping_add 912#usize (Std.Usize.wrapping_mul q 16#usize)) off
    (by rw [ha3, hm]; simp; omega)
  rw [ha4, ha3, hm, hoffv]
  simp only [show (912#usize).val = 912 from rfl, show (16#usize).val = 16 from rfl]
  omega

private theorem forest_path_aux_loop_eq (platform : I1.PlatformWord64)
    (row col : Usize) (hr1 : 912 ≤ row.val) (hr2 : row.val < 1008) (hc : col.val < 16) :
    ∀ n (s : Usize), s.val + n = 24 →
      forest_path_aux_cell_is_used_loop { start := s, «end» := 24#usize } row col =
        ok (decide (∃ l, s.val ≤ l ∧ l < 24 ∧
          let base := 912 + 16 * (l / 4) + (1 + 4 * (l % 4))
          (row.val = base ∧ col.val ≤ 8) ∨ row.val = base + 1)) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hbody : forest_path_aux_cell_is_used_loop.body row col { start := s, «end» := 24#usize } =
        ok (ControlFlow.done false) := by
      unfold forest_path_aux_cell_is_used_loop.body
      rw [glue_range_next_ge s 24#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    unfold forest_path_aux_cell_is_used_loop
    rw [loop, hbody]; simp only [bind_tc_eq, bind_ok]
    congr 1; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, not_exists]
    intro l ⟨h1, h2, _⟩; omega
  | succ m ih =>
    intro s hs
    obtain ⟨s', hs'v, hnext⟩ := glue_range_next_lt platform s 24#usize (by simp; omega) (by simp)
    obtain ⟨base, hbase, hbasev⟩ := forest_path_base_row_val platform s (by omega)
    have hadd1 := glue_usize_wrapping_add_val platform base 1#usize (by simp; omega)
    let it' : core.ops.range.Range Usize := { start := s', «end» := 24#usize }
    have hhit : ((row.val = base.val ∧ col.val ≤ 8) ∨ row.val = base.val + 1) ↔
        ((row = base ∧ col ≤ 8#usize) ∨ row = Std.Usize.wrapping_add base 1#usize) := by
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · left; exact ⟨UScalar.eq_of_val_eq h1, h2⟩
        · right; exact UScalar.eq_of_val_eq (by rw [hadd1]; simp; omega)
      · rintro (⟨h1, h2⟩ | h1)
        · left; exact ⟨by rw [h1], h2⟩
        · right; rw [h1, hadd1]; simp
    by_cases hcur : (row.val = base.val ∧ col.val ≤ 8) ∨ row.val = base.val + 1
    · have hcur' := hhit.mp hcur
      have hbody : forest_path_aux_cell_is_used_loop.body row col { start := s, «end» := 24#usize } =
          ok (ControlFlow.done true) := by
        unfold forest_path_aux_cell_is_used_loop.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hbase]; simp only [bind_tc_eq, bind_ok, lift]
        rcases hcur' with ⟨h1, h2⟩ | h1
        · rw [if_pos h1, if_pos h2]
        · by_cases hb : row = base
          · rw [if_pos hb]
            by_cases hc8 : col ≤ 8#usize
            · rw [if_pos hc8]
            · rw [if_neg hc8, if_pos h1]
          · rw [if_neg hb, if_pos h1]
      unfold forest_path_aux_cell_is_used_loop
      rw [loop, hbody]; simp only [bind_tc_eq, bind_ok]
      congr 1; symm; rw [decide_eq_true_eq]
      exact ⟨s.val, le_refl _, by omega, by rwa [← hbasev]⟩
    · have hnot : ¬ ((row = base ∧ col ≤ 8#usize) ∨ row = Std.Usize.wrapping_add base 1#usize) :=
        fun h => hcur (hhit.mpr h)
      have hbody : forest_path_aux_cell_is_used_loop.body row col { start := s, «end» := 24#usize } =
          ok (ControlFlow.cont it') := by
        unfold forest_path_aux_cell_is_used_loop.body
        rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
        rw [hbase]; simp only [bind_tc_eq, bind_ok, lift]
        have hb1 : row ≠ Std.Usize.wrapping_add base 1#usize := fun h => hnot (Or.inr h)
        by_cases hb : row = base
        · have hc8 : ¬ (col ≤ 8#usize) := fun h => hnot (Or.inl ⟨hb, h⟩)
          rw [if_pos hb, if_neg hc8, if_neg hb1]
        · rw [if_neg hb, if_neg hb1]
      unfold forest_path_aux_cell_is_used_loop
      rw [loop, hbody]; simp only [bind_tc_eq, bind_ok]
      have hrec := ih s' (by omega)
      unfold forest_path_aux_cell_is_used_loop at hrec
      rw [hrec]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨l, hl1, hl2, hl3⟩; exact ⟨l, by omega, hl2, hl3⟩
      · rintro ⟨l, hl1, hl2, hl3⟩
        by_cases hls : l = s.val
        · subst hls; rw [← hbasev] at hl3; exact absurd hl3 hcur
        · exact ⟨l, by omega, hl2, hl3⟩

private theorem forest_path_aux_cell_is_used_eq (platform : I1.PlatformWord64)
    (row col : Usize) (hr1 : 912 ≤ row.val) (hr2 : row.val < 1008) (hc : col.val < 16) :
    forest_path_aux_cell_is_used row col = ok (forestPathAuxUsedNat row.val col.val) := by
  unfold forest_path_aux_cell_is_used POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
  rw [forest_path_aux_loop_eq platform row col hr1 hr2 hc 24 0#usize (by simp)]
  congr 1; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, forestPathAuxUsedNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨l, _, hl, h⟩
    rcases h with ⟨h1, h2⟩ | h1
    · left; refine ⟨?_, h2⟩
      have : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
      rcases this with hm | hm | hm | hm <;> omega
    · right
      have : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
      rcases this with hm | hm | hm | hm <;> omega
  · intro h
    let blk := (row.val - 912) / 16
    have hblk : blk < 6 := by omega
    rcases h with ⟨hm, hc8⟩ | hm
    · rcases hm with ((hm | hm) | hm) | hm
      · exact ⟨4 * blk + 0, Nat.zero_le _, by omega, Or.inl ⟨by omega, hc8⟩⟩
      · exact ⟨4 * blk + 1, Nat.zero_le _, by omega, Or.inl ⟨by omega, hc8⟩⟩
      · exact ⟨4 * blk + 2, Nat.zero_le _, by omega, Or.inl ⟨by omega, hc8⟩⟩
      · exact ⟨4 * blk + 3, Nat.zero_le _, by omega, Or.inl ⟨by omega, hc8⟩⟩
    · rcases hm with ((hm | hm) | hm) | hm
      · exact ⟨4 * blk + 0, Nat.zero_le _, by omega, Or.inr (by omega)⟩
      · exact ⟨4 * blk + 1, Nat.zero_le _, by omega, Or.inr (by omega)⟩
      · exact ⟨4 * blk + 2, Nat.zero_le _, by omega, Or.inr (by omega)⟩
      · exact ⟨4 * blk + 3, Nat.zero_le _, by omega, Or.inr (by omega)⟩

private theorem pair_path_base_row_lt_960 (platform : I1.PlatformWord64)
    (level : Usize) (hl : level.val < 21) :
    ∃ base : Usize,
      pool_v1_pair_path_base_row_v1 level = ok (some base) ∧
      base.val < 959 ∧ (base.val ^^^ 12) < 960 := by
  unfold pool_v1_pair_path_base_row_v1 POOL_V1_PAIR_PRIVATE_DIRECTIONS
    POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK POOL_V1_PAIR_TRACE_BLOCK_ROWS
    POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET
  have hnotge : ¬ (level ≥ 21#usize) := by change ¬ (21 ≤ level.val); omega
  simp only [hnotge, ↓reduceIte]
  obtain ⟨q, hq, hqv⟩ := glue_usize_div_ok level 4#usize (by decide)
  obtain ⟨r, hr, hrv⟩ := glue_usize_rem_ok level 4#usize (by decide)
  rw [show (4#usize).val = 4 from rfl] at hqv hrv
  rw [hq, const_path_aux_row_start platform]; simp only [bind_tc_eq, bind_ok, lift]
  rw [hr]; simp only [bind_tc_eq, bind_ok, lift]
  have hm1 := glue_usize_wrapping_mul_val platform q 16#usize (by simp; omega)
  have ha1 := glue_usize_wrapping_add_val platform 864#usize (Std.Usize.wrapping_mul q 16#usize)
    (by rw [hm1]; simp; omega)
  have ha2 := glue_usize_wrapping_add_val platform
    (Std.Usize.wrapping_add 864#usize (Std.Usize.wrapping_mul q 16#usize)) 1#usize
    (by rw [ha1, hm1]; simp; omega)
  have hm2 := glue_usize_wrapping_mul_val platform 2#usize r (by simp; omega)
  have ha3 := glue_usize_wrapping_add_val platform
    (Std.Usize.wrapping_add (Std.Usize.wrapping_add 864#usize (Std.Usize.wrapping_mul q 16#usize)) 1#usize)
    (Std.Usize.wrapping_mul 2#usize r) (by rw [ha2, ha1, hm1, hm2]; simp; omega)
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [ha3, ha2, ha1, hm1, hm2]
    simp only [show (864#usize).val = 864 from rfl, show (16#usize).val = 16 from rfl,
      show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl]
    omega
  · rw [ha3, ha2, ha1, hm1, hm2]
    simp only [show (864#usize).val = 864 from rfl, show (16#usize).val = 16 from rfl,
      show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl]
    have hval : 864 + q.val * 16 + 1 + 2 * r.val = 16 * (54 + q.val) + (1 + 2 * r.val) := by omega
    rw [hval]
    have hxor : ∀ (a : Fin 60) (b : Fin 16), (16 * a.val + b.val) ^^^ 12 < 960 := by decide
    exact hxor ⟨54 + q.val, by omega⟩ ⟨1 + 2 * r.val, by omega⟩

private theorem path_aux_cell_is_used_ge_960 (platform : I1.PlatformWord64)
    (row col : Usize) (hr1 : 960 ≤ row.val) (hr2 : row.val < 1024) :
    path_aux_cell_is_used row col = ok false := by
  unfold path_aux_cell_is_used POOL_V1_PAIR_PRIVATE_DIRECTIONS
  suffices ∀ n (s : Usize), s.val + n = 21 →
      path_aux_cell_is_used_loop { start := s, «end» := 21#usize } row col = ok false from
    this 21 0#usize (by simp)
  intro n
  induction n with
  | zero =>
    intro s hs
    have hbody : path_aux_cell_is_used_loop.body row col { start := s, «end» := 21#usize } =
        ok (ControlFlow.done false) := by
      unfold path_aux_cell_is_used_loop.body
      rw [glue_range_next_ge s 21#usize (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    unfold path_aux_cell_is_used_loop
    rw [loop, hbody]; simp only [bind_tc_eq, bind_ok]
  | succ m ih =>
    intro s hs
    obtain ⟨s', hs'v, hnext⟩ := glue_range_next_lt platform s 21#usize (by simp; omega) (by simp)
    obtain ⟨base, hbase, hblt, hbxor⟩ := pair_path_base_row_lt_960 platform s (by omega)
    have hadd1 := glue_usize_wrapping_add_val platform base 1#usize (by simp; omega)
    have hxor1 := glue_usize_xor_val base 12#usize
    have hne0 : row ≠ base := fun h => by rw [h] at hr1; omega
    have hne1 : row ≠ Std.Usize.wrapping_add base 1#usize := fun h => by
      rw [h, hadd1] at hr1; simp at hr1; omega
    have hne2 : row ≠ base ^^^ 12#usize := fun h => by
      rw [h, hxor1] at hr1; simp only [show (12#usize).val = 12 from rfl] at hr1; omega
    have hbody : path_aux_cell_is_used_loop.body row col { start := s, «end» := 21#usize } =
        ok (ControlFlow.cont { start := s', «end» := 21#usize }) := by
      unfold path_aux_cell_is_used_loop.body
      rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      rw [hbase]; simp only [bind_tc_eq, bind_ok, lift, hne0, hne1, hne2, ↓reduceIte]
    unfold path_aux_cell_is_used_loop
    rw [loop, hbody]; simp only [bind_tc_eq, bind_ok]
    exact ih s' (by omega)

private theorem value_aux_cell_is_used_eq (platform : I1.PlatformWord64)
    (row col : Usize) (hr1 : 960 ≤ row.val) (hr2 : row.val < 976) (hc : col.val < 16) :
    value_aux_cell_is_used row col =
      ok (let k := row.val - 960
          if k < 6 then decide (col.val ≤ 10)
          else if k == 6 then decide (col.val < 3)
          else if k == 7 then decide (col.val < 2)
          else if k == 8 || k == 12 || k == 14 then decide (col.val ≤ 10)
          else false) := by
  unfold value_aux_cell_is_used
  have hstep : ∀ (v : Usize) (hv : v.val < 3),
      let base := 960 + 2 * v.val
      let xbase := base ^^^ 12
      value_aux_cell_is_used_loop.body row col { start := v, «end» := 3#usize } =
        if (row.val = base ∨ row.val = base + 1 ∨ row.val = xbase) ∧ col.val ≤ 10 then
          ok (ControlFlow.done true)
        else
          ok (ControlFlow.cont { start := glueMkUsize (v.val + 1), «end» := 3#usize }) := by
    intro v hv
    obtain ⟨v', hv'v, hnext⟩ := glue_range_next_lt platform v 3#usize (by simp; omega) (by simp)
    have hv'eq : v' = glueMkUsize (v.val + 1) :=
      UScalar.eq_of_val_eq (by rw [hv'v, glueMkUsize_val platform (v.val + 1) (by omega)])
    rw [hv'eq] at hnext
    unfold value_aux_cell_is_used_loop.body
    rw [hnext]; simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    rw [const_value_aux_row_start platform]; simp only [bind_tc_eq, bind_ok, lift]
    have hm := glue_usize_wrapping_mul_val platform 2#usize v (by simp; omega)
    have hb := glue_usize_wrapping_add_val platform 960#usize (Std.Usize.wrapping_mul 2#usize v)
      (by rw [hm]; simp; omega)
    have hb1 := glue_usize_wrapping_add_val platform
      (Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v)) 1#usize
      (by rw [hb, hm]; simp; omega)
    have hbx := glue_usize_xor_val
      (Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v)) 12#usize
    have heq0 : (row = Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v)) ↔
        row.val = 960 + 2 * v.val := by
      constructor
      · intro h; rw [h, hb, hm]; simp
      · intro h; exact UScalar.eq_of_val_eq (by rw [hb, hm]; simp; omega)
    have heq1 : (row = Std.Usize.wrapping_add
        (Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v)) 1#usize) ↔
        row.val = 960 + 2 * v.val + 1 := by
      constructor
      · intro h; rw [h, hb1, hb, hm]; simp
      · intro h; exact UScalar.eq_of_val_eq (by rw [hb1, hb, hm]; simp; omega)
    have heqx : (row = Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v) ^^^ 12#usize) ↔
        row.val = (960 + 2 * v.val) ^^^ 12 := by
      constructor
      · intro h; rw [h, hbx, hb, hm]; simp
      · intro h; exact UScalar.eq_of_val_eq (by rw [hbx, hb, hm]; simp; omega)
    by_cases hc10 : col.val ≤ 10
    · have hc10' : col ≤ 10#usize := hc10
      by_cases h0 : row.val = 960 + 2 * v.val
      · rw [if_pos (heq0.mpr h0), if_pos hc10', if_pos ⟨Or.inl h0, hc10⟩]
      · have h0' : row ≠ Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v) :=
          fun h => h0 (heq0.mp h)
        rw [if_neg h0']
        by_cases h1 : row.val = 960 + 2 * v.val + 1
        · rw [if_pos (heq1.mpr h1), if_pos hc10', if_pos ⟨Or.inr (Or.inl h1), hc10⟩]
        · have h1' : row ≠ Std.Usize.wrapping_add
              (Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v)) 1#usize :=
            fun h => h1 (heq1.mp h)
          rw [if_neg h1']
          by_cases hx : row.val = (960 + 2 * v.val) ^^^ 12
          · rw [if_pos (heqx.mpr hx), if_pos hc10', if_pos ⟨Or.inr (Or.inr hx), hc10⟩]
          · have hx' : row ≠ Std.Usize.wrapping_add 960#usize (Std.Usize.wrapping_mul 2#usize v) ^^^ 12#usize :=
              fun h => hx (heqx.mp h)
            rw [if_neg hx', if_neg (by rintro ⟨h | h | h, _⟩ <;> contradiction)]
    · have hc10' : ¬ (col ≤ 10#usize) := hc10
      have hneg : ¬ ((row.val = 960 + 2 * v.val ∨ row.val = 960 + 2 * v.val + 1 ∨
          row.val = (960 + 2 * v.val) ^^^ 12) ∧ col.val ≤ 10) := fun h => hc10 h.2
      simp only [hc10', hneg, ↓reduceIte]
      split_ifs <;> rfl
  have hdone : value_aux_cell_is_used_loop.body row col { start := 3#usize, «end» := 3#usize } =
      ok (ControlFlow.done (if row.val = 966 then decide (col.val < 3)
        else if row.val = 967 then decide (col.val < 2) else false)) := by
    unfold value_aux_cell_is_used_loop.body
    rw [glue_range_next_ge 3#usize 3#usize (by simp)]
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    rw [const_value_aux_row_start platform]; simp only [bind_tc_eq, bind_ok, lift]
    have ha6 := glue_usize_wrapping_add_val platform 960#usize 6#usize (by simp)
    have ha7 := glue_usize_wrapping_add_val platform 960#usize 7#usize (by simp)
    have heq6 : (row = Std.Usize.wrapping_add 960#usize 6#usize) ↔ row.val = 966 := by
      constructor
      · intro h; rw [h, ha6]; simp
      · intro h; exact UScalar.eq_of_val_eq (by rw [ha6]; simp; omega)
    have heq7 : (row = Std.Usize.wrapping_add 960#usize 7#usize) ↔ row.val = 967 := by
      constructor
      · intro h; rw [h, ha7]; simp
      · intro h; exact UScalar.eq_of_val_eq (by rw [ha7]; simp; omega)
    by_cases h6 : row.val = 966
    · have h6' := heq6.mpr h6
      have h7' : row ≠ Std.Usize.wrapping_add 960#usize 7#usize := fun h => by
        have := heq7.mp h; omega
      rw [if_pos h6', if_pos h6]
      by_cases hc3 : col.val < 3
      · have hc3' : col < 3#usize := hc3
        rw [if_pos hc3']; simp [hc3]
      · have hc3' : ¬ (col < 3#usize) := hc3
        rw [if_neg hc3', if_neg h7']; simp [hc3]
    · have h6' : row ≠ Std.Usize.wrapping_add 960#usize 6#usize := fun h => h6 (heq6.mp h)
      rw [if_neg h6', if_neg h6]
      by_cases h7 : row.val = 967
      · have h7' := heq7.mpr h7
        rw [if_pos h7', if_pos h7]
        by_cases hc2 : col.val < 2
        · have hc2' : col < 2#usize := hc2; simp [hc2, hc2']
        · have hc2' : ¬ (col < 2#usize) := hc2; simp [hc2, hc2']
      · have h7' : row ≠ Std.Usize.wrapping_add 960#usize 7#usize := fun h => h7 (heq7.mp h)
        rw [if_neg h7', if_neg h7]
  have hloop_cont : ∀ it1 it2,
      value_aux_cell_is_used_loop.body row col it1 = ok (ControlFlow.cont it2) →
      value_aux_cell_is_used_loop it1 row col = value_aux_cell_is_used_loop it2 row col := by
    intro it1 it2 hb
    unfold value_aux_cell_is_used_loop; rw [loop, hb]; simp only [bind_tc_eq, bind_ok]
  have hloop_done : ∀ it1 b,
      value_aux_cell_is_used_loop.body row col it1 = ok (ControlFlow.done b) →
      value_aux_cell_is_used_loop it1 row col = ok b := by
    intro it1 b hb
    unfold value_aux_cell_is_used_loop; rw [loop, hb]; simp only [bind_tc_eq, bind_ok]
  have hx0 : (960 + 2 * (0#usize).val) ^^^ 12 = 972 := by decide
  have hx1 : (960 + 2 * (1#usize).val) ^^^ 12 = 974 := by decide
  have hx2 : (960 + 2 * (2#usize).val) ^^^ 12 = 968 := by decide
  by_cases h0 : (row.val = 960 + 2 * (0#usize).val ∨ row.val = 960 + 2 * (0#usize).val + 1 ∨
      row.val = (960 + 2 * (0#usize).val) ^^^ 12) ∧ col.val ≤ 10
  · rw [hloop_done _ true (by rw [hstep 0#usize (by simp), if_pos h0])]
    rw [hx0] at h0; congr 1; symm
    rcases h0 with ⟨h0r, h0c⟩; rcases h0r with h | h | h <;> simp [h, h0c]
  · have h1eq : glueMkUsize ((0#usize).val + 1) = 1#usize :=
      UScalar.eq_of_val_eq (by rw [glueMkUsize_val platform _ (by simp)]; simp)
    rw [hloop_cont _ { start := 1#usize, «end» := 3#usize }
      (by rw [hstep 0#usize (by simp), if_neg h0, h1eq])]
    by_cases h1 : (row.val = 960 + 2 * (1#usize).val ∨ row.val = 960 + 2 * (1#usize).val + 1 ∨
        row.val = (960 + 2 * (1#usize).val) ^^^ 12) ∧ col.val ≤ 10
    · rw [hloop_done _ true (by rw [hstep 1#usize (by simp), if_pos h1])]
      rw [hx1] at h1; congr 1; symm
      rcases h1 with ⟨h1r, h1c⟩; rcases h1r with h | h | h <;> simp [h, h1c]
    · have h2eq : glueMkUsize ((1#usize).val + 1) = 2#usize :=
        UScalar.eq_of_val_eq (by rw [glueMkUsize_val platform _ (by simp)]; simp)
      rw [hloop_cont _ { start := 2#usize, «end» := 3#usize }
        (by rw [hstep 1#usize (by simp), if_neg h1, h2eq])]
      by_cases h2 : (row.val = 960 + 2 * (2#usize).val ∨ row.val = 960 + 2 * (2#usize).val + 1 ∨
          row.val = (960 + 2 * (2#usize).val) ^^^ 12) ∧ col.val ≤ 10
      · rw [hloop_done _ true (by rw [hstep 2#usize (by simp), if_pos h2])]
        rw [hx2] at h2; congr 1; symm
        rcases h2 with ⟨h2r, h2c⟩; rcases h2r with h | h | h <;> simp [h, h2c]
      · have h3eq : glueMkUsize ((2#usize).val + 1) = 3#usize :=
          UScalar.eq_of_val_eq (by rw [glueMkUsize_val platform _ (by simp)]; simp)
        rw [hloop_cont _ { start := 3#usize, «end» := 3#usize }
          (by rw [hstep 2#usize (by simp), if_neg h2, h3eq]), hloop_done _ _ hdone]
        rw [hx0] at h0; rw [hx1] at h1; rw [hx2] at h2
        congr 1
        by_cases hc10 : col.val ≤ 10
        · have hne : row.val ≠ 960 ∧ row.val ≠ 961 ∧ row.val ≠ 962 ∧ row.val ≠ 963 ∧
              row.val ≠ 964 ∧ row.val ≠ 965 ∧ row.val ≠ 968 ∧ row.val ≠ 972 ∧ row.val ≠ 974 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
              first | exact h0 ⟨Or.inl heq, hc10⟩ | exact h0 ⟨Or.inr (Or.inl heq), hc10⟩
                    | exact h0 ⟨Or.inr (Or.inr heq), hc10⟩ | exact h1 ⟨Or.inl heq, hc10⟩
                    | exact h1 ⟨Or.inr (Or.inl heq), hc10⟩ | exact h1 ⟨Or.inr (Or.inr heq), hc10⟩
                    | exact h2 ⟨Or.inl heq, hc10⟩ | exact h2 ⟨Or.inr (Or.inl heq), hc10⟩
                    | exact h2 ⟨Or.inr (Or.inr heq), hc10⟩
          by_cases h6 : row.val = 966
          · simp [h6]
          · by_cases h7 : row.val = 967
            · simp [h7]
            · simp [h6, h7, show ¬ (row.val - 960 < 6) by omega,
                show ¬ (row.val - 960 == 6) by simp; omega,
                show ¬ (row.val - 960 == 7) by simp; omega,
                show ¬ (row.val - 960 == 8) by simp; omega,
                show ¬ (row.val - 960 == 12) by simp; omega,
                show ¬ (row.val - 960 == 14) by simp; omega]
        · have hc3 : ¬ (col.val < 3) := by omega
          have hc2 : ¬ (col.val < 2) := by omega
          simp [hc10, hc3, hc2]

private theorem occupancy_aux_cell_is_used_eq (platform : I1.PlatformWord64)
    (row col : Usize) (hr1 : 960 ≤ row.val) (hr2 : row.val < 976) (hc : col.val < 16) :
    occupancy_aux_cell_is_used row col =
      ok (if row.val = 969 then decide (col.val ≤ 10)
          else if row.val = 970 then decide (col.val < 10)
          else false) := by
  unfold occupancy_aux_cell_is_used
  rw [const_input_occ_row platform, const_output_occ_row platform,
    const_input_side_col platform, const_occ_col_end platform]
  simp only [bind_tc_eq, bind_ok]
  by_cases h969 : row.val = 969
  · have h969' : row = 969#usize := UScalar.eq_of_val_eq h969
    have h970' : row ≠ 970#usize := by rw [h969']; decide
    by_cases hc10 : col.val ≤ 10
    · have hc10' : col ≤ 10#usize := hc10; simp [h969, h969', hc10, hc10']
    · have hc10' : ¬ (col ≤ 10#usize) := hc10; simp [h969, h969', h970', hc10, hc10']
  · have h969' : row ≠ 969#usize := fun h => h969 (by rw [h]; rfl)
    by_cases h970 : row.val = 970
    · have h970' : row = 970#usize := UScalar.eq_of_val_eq h970
      simp only [h969, h969', h970, h970', ↓reduceIte]
      by_cases hc10lt : col.val < 10
      · have hc10lt' : col < 10#usize := hc10lt; simp [hc10lt, hc10lt']
      · have hc10lt' : ¬ (col < 10#usize) := hc10lt; simp [hc10lt, hc10lt']
    · have h970' : row ≠ 970#usize := fun h => h970 (by rw [h]; rfl)
      simp [h969, h969', h970, h970']

/-- Frozen `pin3` `pool_v1_pair_forest_relation_free_mask_cell_v1` equals `forestCellFreeNat`
for every `(row, col)` in `0..1024 × 0..16`. -/
theorem pool_v1_pair_forest_relation_free_mask_cell_v1_eq (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (row col : Usize) (hr : row.val < 1024) (hc : col.val < 16) :
    pool_v1_pair_forest_relation_free_mask_cell_v1 row col =
      ok (forestCellFreeNat row.val col.val) := by
  unfold pool_v1_pair_forest_relation_free_mask_cell_v1 POOL_V1_PAIR_TRACE_COLUMNS
    POOL_V1_PAIR_TRACE_BLOCK_ROWS POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1
  rw [glue_const_trace_rows platform]
  have hnotr : ¬ (row ≥ 1024#usize) := by change ¬ (1024 ≤ row.val); omega
  have hnotc : ¬ (col ≥ 16#usize) := by change ¬ (16 ≤ col.val); omega
  simp only [bind_tc_eq, bind_ok, hnotr, hnotc, ↓reduceIte]
  unfold forest_poseidon_row POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 POOL_V1_PAIR_TRACE_BLOCK_ROWS
  have hm912 : Std.Usize.wrapping_mul 57#usize 16#usize = 912#usize :=
    UScalar.eq_of_val_eq (by rw [glue_usize_wrapping_mul_val platform 57#usize 16#usize (by simp)]; simp)
  rw [hm912]; simp only [bind_tc_eq, bind_ok, lift]
  by_cases h912 : row.val < 912
  · have h912' : row < 912#usize := h912
    simp only [h912', ↓reduceIte]
    obtain ⟨rem, hrem, hremv⟩ := glue_usize_rem_ok row 16#usize (by decide)
    rw [show (16#usize).val = 16 from rfl] at hremv
    rw [hrem]
    simp only [bind_tc_eq, bind_ok, forestCellFreeNat, h912, ↓reduceIte]
    congr 1
    by_cases h13 : 13 ≤ row.val % 16
    · have h13' : rem ≥ 13#usize := by change 13 ≤ rem.val; omega
      simp [h13, h13']
    · have h13' : ¬ (rem ≥ 13#usize) := by change ¬ (13 ≤ rem.val); omega
      simp [h13, h13']
  · have h912' : ¬ (row < 912#usize) := h912
    simp only [h912', decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold forest_aux_cell_is_used
    rw [const_forest_value_aux_start platform]; simp only [bind_tc_eq, bind_ok]
    rw [is_partial_bit_cell_1008_eq platform anyR row col hr hc]
    simp only [bind_tc_eq, bind_ok]
    by_cases h1008 : row.val < 1008
    · have hpbf : partialBitCell1008 row.val col.val = false := by
        simp only [partialBitCell1008]
        have h1 : row.val ≠ 1014 := by omega
        have h2 : row.val ≠ 1015 := by omega
        have h3 : row.val ≠ 1018 := by omega
        simp [h1, h2, h3]
      rw [hpbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [const_forest_path_aux_start platform]
      have h1008' : row < 1008#usize := h1008
      simp only [bind_tc_eq, bind_ok, h912', h1008', ↓reduceIte]
      rw [forest_path_aux_cell_is_used_eq platform row col (by omega) h1008 hc]
      simp only [bind_tc_eq, bind_ok, forestCellFreeNat, h912, h1008, ↓reduceIte]
      rfl
    · have h1008' : ¬ (row < 1008#usize) := h1008
      by_cases hpb : partialBitCell1008 row.val col.val = true
      · rw [hpb]
        simp only [↓reduceIte, bind_tc_eq, bind_ok, forestCellFreeNat, h912, h1008]
        congr 1
        simp only [partialBitCell1008, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hpb
        simp only [valueFeeAuxUsedNat]
        rcases hpb with (⟨⟨hr14, _⟩, _⟩ | ⟨⟨hr15, _⟩, _⟩) | ⟨⟨hr18, _⟩, _⟩
        · rw [hr14]; simp; omega
        · rw [hr15]; simp
        · rw [hr18]; simp
      · have hpbf : partialBitCell1008 row.val col.val = false := Bool.eq_false_iff.mpr hpb
        rw [hpbf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [const_forest_path_aux_start platform]
        simp only [bind_tc_eq, bind_ok, h912', h1008', ↓reduceIte, lift]
        have hm48 : Std.Usize.wrapping_mul 3#usize POOL_V1_PAIR_TRACE_BLOCK_ROWS = 48#usize :=
          UScalar.eq_of_val_eq (by
            unfold POOL_V1_PAIR_TRACE_BLOCK_ROWS
            rw [glue_usize_wrapping_mul_val platform 3#usize 16#usize (by simp)]; simp)
        rw [hm48]
        let tr := Std.Usize.wrapping_sub row 48#usize
        have htrv : tr.val = row.val - 48 :=
          glue_usize_wrapping_sub_val row 48#usize (by simp; omega)
        have htr1 : 960 ≤ tr.val := by omega
        have htr2 : tr.val < 976 := by omega
        unfold pool_v1_pair_aux_cell_is_relation_used_v1 POOL_V1_PAIR_TRACE_COLUMNS
        rw [const_poseidon_row_end platform, glue_const_trace_rows platform]
        have htr_ge : ¬ (Std.Usize.wrapping_sub row 48#usize < 864#usize) := by
          change ¬ (tr.val < 864); omega
        have htr_lt : ¬ (Std.Usize.wrapping_sub row 48#usize ≥ 1024#usize) := by
          change ¬ (1024 ≤ tr.val); omega
        simp only [bind_tc_eq, bind_ok, htr_ge, htr_lt, hnotc, ↓reduceIte]
        rw [path_aux_cell_is_used_ge_960 platform tr col htr1 (by omega)]
        simp only [bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [value_aux_cell_is_used_eq platform tr col htr1 htr2 hc]
        simp only [bind_tc_eq, bind_ok]
        rw [occupancy_aux_cell_is_used_eq platform tr col htr1 htr2 hc]
        simp only [bind_tc_eq, bind_ok, forestCellFreeNat, h912, h1008, ↓reduceIte]
        have hsub : tr.val - 960 = row.val - 1008 := by omega
        have htable : ∀ (k c : Fin 16),
            partialBitCell1008 (1008 + k.val) c.val = false →
            (let bv := if k.val < 6 then decide (c.val ≤ 10)
                       else if k.val == 6 then decide (c.val < 3)
                       else if k.val == 7 then decide (c.val < 2)
                       else if k.val == 8 || k.val == 12 || k.val == 14 then decide (c.val ≤ 10)
                       else false
             let bo := if 960 + k.val = 969 then decide (c.val ≤ 10)
                       else if 960 + k.val = 970 then decide (c.val < 10)
                       else false
             !(if bv = true then true else bo)) = !valueFeeAuxUsedNat (1008 + k.val) c.val := by
          decide
        have hrew : row.val = 1008 + (row.val - 1008) := by omega
        have htr_eq : tr.val = 960 + (row.val - 1008) := by omega
        have hres := htable ⟨row.val - 1008, by omega⟩ ⟨col.val, hc⟩ (by rw [← hrew]; exact hpbf)
        rw [← hrew] at hres
        rw [hsub, htr_eq]
        dsimp only at hres
        by_cases hbv : (if row.val - 1008 < 6 then decide (col.val ≤ 10)
            else if (row.val - 1008 == 6) = true then decide (col.val < 3)
            else if (row.val - 1008 == 7) = true then decide (col.val < 2)
            else if ((row.val - 1008 == 8) || (row.val - 1008 == 12) || (row.val - 1008 == 14)) = true then
              decide (col.val ≤ 10)
            else false) = true
        · rw [hbv] at hres ⊢
          simp only [↓reduceIte, bind_tc_eq, bind_ok] at hres ⊢
          rw [← hres]; rfl
        · have hbvf : (if row.val - 1008 < 6 then decide (col.val ≤ 10)
              else if (row.val - 1008 == 6) = true then decide (col.val < 3)
              else if (row.val - 1008 == 7) = true then decide (col.val < 2)
              else if ((row.val - 1008 == 8) || (row.val - 1008 == 12) || (row.val - 1008 == 14)) = true then
                decide (col.val ≤ 10)
              else false) = false := Bool.eq_false_iff.mpr hbv
          rw [hbvf] at hres ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok] at hres ⊢
          rw [← hres]
          cases (if 960 + (row.val - 1008) = 969 then decide (col.val ≤ 10)
            else if 960 + (row.val - 1008) = 970 then decide (col.val < 10) else false) <;> rfl

#print axioms pool_v1_pair_forest_relation_free_mask_cell_v1_eq

end PTOP.R2L.Glue
