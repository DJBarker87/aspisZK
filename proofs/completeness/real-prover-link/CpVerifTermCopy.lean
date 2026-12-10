import CpVerifTermField
import CompilerRowInactive26a
import AspisSemBEvaluateNative
import AspisSemBMaskRegistry
import AspisSemBCopyLinks

/-! # Cross-Emission Copy Terminal Equivalence (`CpVerifTermCopy`)

Proves that `ProverAspis`'s native literal copy terminal
(`pair_forest_copy_terminal.evaluate_with_selectors`, using `active_literal`,
`pattern_values_literal`, and `accumulate_endpoint`) is total on canonical inputs and computes
the exact same `QM31` residual and active value as `AspisX1`'s `solana-sbf` copy terminal
(using `active_mask_basis`, `pattern_values_windowed`, and tensor finish), by proving
`ProverAspis` against `R0P.copyEvaluateWithSelectors` / `R0P.copyActiveLiteral` and equating
via `AspisRefine.Semantic.SemBFact_evaluate_with_selectors_native`.

Only standard Rust stdlib contracts are used:
- `hco : I3.StdU16CountOnesAdopted16Nov` (`u16::count_ones` in `selector_mask_sum_16`)
- `htz : I3.StdU16TrailingZerosAdopted16Nov` (`u16::trailing_zeros` in `selector_mask_sum_16`)
- `hMapX1 : AspisContracts.CoreArraySliceOps.arrayMap` (used by X1's `pattern_values_windowed`)

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpVerif

open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open CpLink.VerifyBridge

namespace CopyBridge

private abbrev PA_ActiveMasks :=
  ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS
private abbrev PA_CopyLinks :=
  ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS
private abbrev PA_CopyPatterns :=
  ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS

/-! ## 1. Frozen Constant Registry Identities (PA ↔ X1 ↔ `R0P`) -/

private theorem pa_active_mask_info (block : Fin 64) :
    let m := PA_ActiveMasks.val[block.val]'(by rw [PA_ActiveMasks.property]; exact block.isLt)
    m.val = R0P.copyActiveRowMasks block ∧ m ≠ 0#u16 ∧
      (List.range 16).countP (fun i => m.val.testBit i) ≤ 8 := by
  revert block; decide +kernel

private theorem pa_copy_link_eq_x1 (i : Fin 136) :
    let l1 := PA_CopyLinks.val[i.val]'(by rw [PA_CopyLinks.property]; exact i.isLt)
    let l2 := AspisRefine.Semantic.semBNativeLink i
    l1.tag = l2.tag ∧ l1.weight_kind = l2.weight_kind ∧ l1.weight_level = l2.weight_level ∧
    l1.producer.row = l2.producer.row ∧ l1.producer.slot = l2.producer.slot ∧
    l1.producer.pattern = l2.producer.pattern ∧
    l1.consumer.row = l2.consumer.row ∧ l1.consumer.slot = l2.consumer.slot ∧
    l1.consumer.pattern = l2.consumer.pattern := by
  revert i; decide +kernel

private theorem pa_copy_pattern_registry (p : Fin 14) (l : Fin 16) :
    let pat := PA_CopyPatterns.val[p.val]'(by rw [PA_CopyPatterns.property]; exact p.isLt)
    let rpat := R0P.copyPatterns p
    (pat.kinds.val[l.val]'(by rw [pat.kinds.property]; exact l.isLt)).val = rpat.kinds l ∧
    (pat.columns.val[l.val]'(by rw [pat.columns.property]; exact l.isLt)).val = (rpat.columns l).val ∧
    (pat.offsets.val[l.val]'(by rw [pat.offsets.property]; exact l.isLt)).val = rpat.offsets l ∧
    PVQM31.CanonM31 (pat.offsets.val[l.val]'(by rw [pat.offsets.property]; exact l.isLt)) := by
  unfold PVQM31.CanonM31 AspisV8R15.ExactTowerBase.P
  revert p l; decide +kernel

-- Keep all large concrete `R0P` tables opaque in subsequent symbolic proofs.
attribute [local irreducible] R0P.copyActiveRowMasks R0P.copyLinks R0P.copyPatterns

/-! ## 2. `selector_mask_sum_16` and `Selectors.active_literal` → `R0P.copyActiveLiteral` -/

private theorem uscalar_eq_of_val {ty : UScalarTy} {a b : UScalar ty} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

private theorem usize_wrapping_add_one_val (x : Usize) (hx : x.val + 1 < 2 ^ 32) :
    (Usize.wrapping_add x 1#usize).val = x.val + 1 := by
  have hsz := PlatformWord.usize_size_ge
  unfold Usize.wrapping_add
  rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
  simp

private theorem u16_wrapping_sub_one_val (m : U16) (hm : m.val ≠ 0) :
    (U16.wrapping_sub m 1#u16).val = m.val - 1 := by
  have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm
  change (m.bv - 1#16).toNat = m.val - 1
  rw [BitVec.toNat_sub]
  have hlt : m.val < 65536 := m.bv.isLt
  have : (1#16 : BitVec 16).toNat = 1 := rfl
  rw [this]
  change (65536 - 1 + m.val) % 65536 = m.val - 1
  omega

private theorem u16_clear_lsb_val (m : U16) (hm : m.val ≠ 0) :
    (m &&& U16.wrapping_sub m 1#u16).val = m.val &&& (m.val - 1) := by
  change (m.bv &&& (U16.wrapping_sub m 1#u16).bv).toNat = m.val &&& (m.val - 1)
  rw [BitVec.toNat_and]
  have hsub := u16_wrapping_sub_one_val m hm
  change m.val &&& (U16.wrapping_sub m 1#u16).val = m.val &&& (m.val - 1)
  rw [hsub]

private theorem clear_lsb_lt (m : Nat) (k : Nat)
    (hk : m.testBit k = true) (hmin : ∀ j < k, m.testBit j = false) :
    (m &&& (m - 1)) < m := by
  have hle : (m &&& (m - 1)) ≤ m := Nat.and_le_left
  have hne : (m &&& (m - 1)) ≠ m := by
    intro heq
    have hbit := congrArg (fun x => x.testBit k) heq
    rw [I3.tail_bit26 k m hk hmin k] at hbit
    simp [hk] at hbit
  omega

private theorem filter_list_clear_lsb (m k : Nat) (hk16 : k < 16)
    (hk : m.testBit k = true) (hmin : ∀ j < k, m.testBit j = false) :
    ∀ (l : List (Fin 16)), l.Pairwise (· < ·) →
      (⟨k, hk16⟩ ∈ l →
        l.filter (fun i => m.testBit i.val) =
          ⟨k, hk16⟩ :: l.filter (fun i => (m &&& (m - 1)).testBit i.val)) ∧
      (⟨k, hk16⟩ ∉ l →
        l.filter (fun i => m.testBit i.val) =
          l.filter (fun i => (m &&& (m - 1)).testBit i.val)) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
  | cons a t ih =>
    intro hpw
    have hpw' := List.pairwise_cons.mp hpw
    have ha_lt := hpw'.1
    have ht_pw := hpw'.2
    have hih := ih ht_pw
    have ih_in := hih.1
    have ih_out := hih.2
    constructor
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | ht_mem
      · have hnot : ⟨k, hk16⟩ ∉ t := fun hm => absurd (ha_lt _ hm) (by simp)
        have hclear_k : (m &&& (m - 1)).testBit k = false := by
          rw [I3.tail_bit26 k m hk hmin k]; simp
        simp only [List.filter_cons, hk, hclear_k, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (List.cons _) (ih_out hnot)
      · have halt : a.val < k := ha_lt ⟨k, hk16⟩ ht_mem
        have ha_f : m.testBit a.val = false := hmin a.val halt
        have ha_c : (m &&& (m - 1)).testBit a.val = false := by
          rw [I3.tail_bit26 k m hk hmin a.val, ha_f]; rfl
        simp only [List.filter_cons, ha_f, ha_c, Bool.false_eq_true, ↓reduceIte]
        exact ih_in ht_mem
    · intro hnot
      have hne : a.val ≠ k := fun h => hnot (List.mem_cons.mpr (Or.inl (Fin.ext h.symm)))
      have hnot_t : ⟨k, hk16⟩ ∉ t := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
      have ha_eq : (m &&& (m - 1)).testBit a.val = m.testBit a.val := by
        rw [I3.tail_bit26 k m hk hmin a.val]; simp [hne]
      simp only [List.filter_cons, ha_eq]
      split_ifs
      · exact congrArg (List.cons a) (ih_out hnot_t)
      · exact ih_out hnot_t

private theorem filter_fin16_clear_lsb (m k : Nat) (hk16 : k < 16)
    (hk : m.testBit k = true) (hmin : ∀ j < k, m.testBit j = false) :
    (List.ofFn (fun i : Fin 16 => i)).filter (fun i => m.testBit i.val) =
      ⟨k, hk16⟩ :: (List.ofFn (fun i : Fin 16 => i)).filter (fun i => (m &&& (m - 1)).testBit i.val) := by
  apply (filter_list_clear_lsb m k hk16 hk hmin (List.ofFn (fun i : Fin 16 => i)) (by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hij)).1
  rw [List.mem_iff_getElem]
  exact ⟨k, by rw [List.length_ofFn]; exact hk16, by rw [List.getElem_ofFn]⟩

private theorem selector_mask_sum_16_loop_false_refines
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (values : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hvals : ∀ j : Fin 16, PVQM31.CanonQM31 (values.val[j.val]'(by rw [values.property]; exact j.isLt))) :
    ∀ (n : Nat) (mask : U16), mask.val = n →
    ∀ (sum : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 sum →
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
        values mask false sum = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out =
        ((List.ofFn (fun i : Fin 16 => i)).filter (fun i => mask.val.testBit i.val)).foldl
          (fun acc i => acc + PVQM31.absQM31 (values.val[i.val]'(by rw [values.property]; exact i.isLt)))
          (PVQM31.absQM31 sum) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro mask hmn sum hsum
    by_cases hm0 : mask = 0#u16
    · subst hm0
      have hbody :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
            values false 0#u16 sum = ok (ControlFlow.done sum) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
        have hne : (0#u16 != 0#u16) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hloop :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
            values 0#u16 false sum = ok sum := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
        rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
      have hfilt : (List.ofFn (fun i : Fin 16 => i)).filter (fun i => (0#u16).val.testBit i.val) = [] := by
        decide
      rw [hfilt]
      exact ⟨sum, hloop, hsum, rfl⟩
    · have hm_val_ne : mask.val ≠ 0 := fun h => hm0 (uscalar_eq_of_val h)
      have hne : (mask != 0#u16) = true := by simp [bne_iff_ne, hm0]
      obtain ⟨tz, htz_ok, _, htz_nz⟩ := htz mask
      obtain ⟨htz_lt, htz_bit, htz_min⟩ := htz_nz hm_val_ne
      have hcast : (UScalar.cast .Usize tz).val = tz.val := PlatformWord.cast_u32_to_usize_val tz
      have hidx : Array.index_usize values (UScalar.cast .Usize tz) =
          ok (values.val[tz.val]'(by rw [values.property]; simpa using htz_lt)) := by
        simp [Array.index_usize, hcast, htz_lt]
      obtain ⟨sum1, hsum1, csum1, esum1⟩ := pa_qm31_add_refines sum
        (values.val[tz.val]'(by rw [values.property]; simpa using htz_lt)) hsum (hvals ⟨tz.val, htz_lt⟩)
      set mask1 : U16 := mask &&& U16.wrapping_sub mask 1#u16
      have hbody :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
            values false mask sum = ok (ControlFlow.cont (mask1, sum1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
        simp only [hne, ↓reduceIte, Bool.false_eq_true, htz_ok, lift, bind_ok, hidx, hsum1, mask1]
      have hmask1_val : mask1.val = mask.val &&& (mask.val - 1) := u16_clear_lsb_val mask hm_val_ne
      have hlt : mask1.val < n := by
        rw [hmask1_val, ← hmn]
        exact clear_lsb_lt mask.val tz.val htz_bit htz_min
      obtain ⟨out, hout, cout, eout⟩ := ih mask1.val hlt mask1 rfl sum1 csum1
      have hloop :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
            values mask false sum = ok out := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
        rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
        exact hout
      refine ⟨out, hloop, cout, ?_⟩
      rw [filter_fin16_clear_lsb mask.val tz.val htz_lt htz_bit htz_min, List.foldl_cons, ← esum1, ← hmask1_val]
      exact eout

private theorem pa_selector_mask_sum_16_noncomp_refines
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (values : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hvals : ∀ j : Fin 16, PVQM31.CanonQM31 (values.val[j.val]'(by rw [values.property]; exact j.isLt)))
    (mask : U16)
    (hle : (List.range 16).countP (fun i => mask.val.testBit i) ≤ 8) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16 values mask = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out =
        R0P.copySelectorMaskSum16
          (fun i => PVQM31.absQM31 (values.val[i.val]'(by rw [values.property]; exact i.isLt))) mask.val := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16
  obtain ⟨cnt, hcnt_ok, hcnt_val⟩ := hco mask
  have hgt : ¬ (cnt > 8#u32) := by change ¬ (cnt.val > 8); omega
  simp only [hcnt_ok, bind_ok, hgt, ↓reduceIte, decide_false]
  obtain ⟨out, hout, cout, eout⟩ := selector_mask_sum_16_loop_false_refines htz values hvals
    mask.val mask rfl ProverAspis.aspis_core.field.QM31.ZERO canon_qm31_zero
  refine ⟨out, hout, cout, ?_⟩
  have hcomp_model : ¬ (((List.ofFn (fun i : Fin 16 => i)).filter (fun i => mask.val.testBit i.val)).length > 8) := by
    have hlen_eq : ((List.ofFn (fun i : Fin 16 => i)).filter (fun i => mask.val.testBit i.val)).length =
        (List.range 16).countP (fun i => mask.val.testBit i) := by
      rw [List.countP_eq_length_filter]
      have hmap : (List.ofFn (fun i : Fin 16 => i)).map Fin.val = List.range 16 := by decide
      rw [← hmap, List.filter_map, List.length_map]
      rfl
    omega
  unfold R0P.copySelectorMaskSum16
  simp only [hcomp_model, ↓reduceIte]
  have hz0 : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
    rw [← absQM31_tr, trQM31_zero_l, AspisRefine.absQM31_zero]
  rw [hz0] at eout
  exact eout

private theorem pa_active_literal_loop_refines
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hs : CanonSelectors s) :
    ∀ (rem : Nat) (block : Usize), block.val + rem = 64 →
    ∀ (sum : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 sum →
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
        s sum block = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out =
        ((List.ofFn (fun b : Fin 64 => b)).drop block.val).foldl (fun acc b =>
          let mask := R0P.copyActiveRowMasks b
          if mask ≠ 0 then
            acc + (AspisRefine.Semantic.absSelectors (trSelectors s)).high b *
              R0P.copySelectorMaskSum16 (AspisRefine.Semantic.absSelectors (trSelectors s)).low mask
          else acc) (PVQM31.absQM31 sum) := by
  intro rem
  induction rem with
  | zero =>
    intro block hblk sum hsum
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
          s sum block = ok (ControlFlow.done sum) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
      have hge : ¬ (block < 64#usize) := by change ¬ (block.val < 64); omega
      simp only [hge, ↓reduceIte]
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
          s sum block = ok sum := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    have hdrop : (List.ofFn (fun b : Fin 64 => b)).drop block.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_ofFn]; omega)
    rw [hdrop]
    exact ⟨sum, hloop, hsum, rfl⟩
  | succ rem ih =>
    intro block hblk sum hsum
    have hlt : block.val < 64 := by omega
    have hlt_u : block < 64#usize := hlt
    let bfin : Fin 64 := ⟨block.val, hlt⟩
    have hmask_idx : Array.index_usize PA_ActiveMasks block =
        ok (PA_ActiveMasks.val[block.val]'(by rw [PA_ActiveMasks.property]; exact hlt)) := by
      simp [Array.index_usize, hlt]
    obtain ⟨hm_eq, hm_ne, hm_cnt⟩ := pa_active_mask_info bfin
    have hm_bne : (PA_ActiveMasks.val[block.val]'(by rw [PA_ActiveMasks.property]; exact hlt) != 0#u16) = true := by
      have hne0 : (PA_ActiveMasks.val[block.val]'(by rw [PA_ActiveMasks.property]; exact hlt)) ≠ 0#u16 := hm_ne
      simp [bne_iff_ne, hne0]
    have hhi_idx : Array.index_usize s.high block =
        ok (s.high.val[block.val]'(by rw [s.high.property]; exact hlt)) := by
      simp [Array.index_usize, hlt]
    obtain ⟨msum, hmsum, cmsum, emsum⟩ := pa_selector_mask_sum_16_noncomp_refines hco htz s.low hs.2 _ hm_cnt
    obtain ⟨prod, hprod, cprod, eprod⟩ := pa_qm31_mul_refines _ msum (hs.1 bfin) cmsum
    obtain ⟨sum2, hsum2, csum2, esum2⟩ := pa_qm31_add_refines sum prod hsum cprod
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
          s sum block = ok (ControlFlow.cont (s, sum2, Usize.wrapping_add block 1#usize)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
      dsimp only [bfin] at hmsum hprod
      rw [if_pos hlt_u, hmask_idx, bind_ok, if_pos hm_bne, hhi_idx, bind_ok, hmsum, bind_ok, hprod, bind_ok, hsum2, bind_ok]
      simp only [lift, bind_ok]
      rfl
    have hnext_val : (Usize.wrapping_add block 1#usize).val = block.val + 1 :=
      usize_wrapping_add_one_val block (by omega)
    obtain ⟨out, hout, cout, eout⟩ := ih (Usize.wrapping_add block 1#usize) (by omega) sum2 csum2
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
          s sum block = ok out := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
      exact hout
    refine ⟨out, hloop, cout, ?_⟩
    have hdrop_step : (List.ofFn (fun b : Fin 64 => b)).drop block.val =
        bfin :: (List.ofFn (fun b : Fin 64 => b)).drop (block.val + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    rw [hdrop_step, List.foldl_cons, ← hnext_val]
    have hm_r0p_ne : R0P.copyActiveRowMasks bfin ≠ 0 := by
      rw [← hm_eq]; exact fun h => hm_ne (uscalar_eq_of_val h)
    simp only [hm_r0p_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    have hlow_fn : (fun i : Fin 16 => PVQM31.absQM31 (s.low.val[i.val]'(by rw [s.low.property]; exact i.isLt))) =
        (AspisRefine.Semantic.absSelectors (trSelectors s)).low := by
      funext i; exact (absSelectors_tr_low s i).symm
    rw [esum2, eprod, emsum, hm_eq, hlow_fn, ← absSelectors_tr_high s bfin] at eout
    exact eout

theorem pa_active_literal_refines
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hs : CanonSelectors s) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active s = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out = R0P.copyActiveLiteral (AspisRefine.Semantic.absSelectors (trSelectors s)) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active
    ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal
  obtain ⟨out, hout, cout, eout⟩ := pa_active_literal_loop_refines hco htz s hs 64 0#usize rfl
    ProverAspis.aspis_core.field.QM31.ZERO canon_qm31_zero
  refine ⟨out, hout, cout, ?_⟩
  have hz0 : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
    rw [← absQM31_tr, trQM31_zero_l, AspisRefine.absQM31_zero]
  rw [hz0] at eout
  have hdz : (List.ofFn (fun b : Fin 64 => b)).drop (0#usize).val = List.ofFn (fun b : Fin 64 => b) :=
    List.drop_zero
  rw [hdz] at eout
  exact eout

/-! ## 3. `pattern_values_literal` → `R0P.copyPatternValuesLiteral` -/

private theorem pa_pattern_powers_loop_refines
    (lambda : ProverAspis.aspis_core.field.QM31) (hlam : PVQM31.CanonQM31 lambda) :
    ∀ (rem : Nat) (limb : Usize), limb.val + rem = 16 →
    ∀ (powers : Array ProverAspis.aspis_core.field.QM31 16#usize)
      (power : ProverAspis.aspis_core.field.QM31),
    PVQM31.CanonQM31 power →
    PVQM31.absQM31 power = (List.range limb.val).foldl (fun acc _ => acc * PVQM31.absQM31 lambda) (PVQM31.absQM31 lambda) →
    (∀ j : Fin 16, j.val < limb.val →
      PVQM31.CanonQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) ∧
      PVQM31.absQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) =
        R0P.copyPowers (PVQM31.absQM31 lambda) j) →
    ∃ (out : Array ProverAspis.aspis_core.field.QM31 16#usize) (last : Usize),
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
        lambda powers power limb = ok (out, last) ∧
      (∀ j : Fin 16,
        PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.copyPowers (PVQM31.absQM31 lambda) j) := by
  intro rem
  induction rem with
  | zero =>
    intro limb hlimb powers power _ _ hprev
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
          lambda powers power limb = ok (ControlFlow.done (powers, limb)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
        ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      have hge : ¬ (limb < 16#usize) := by change ¬ (limb.val < 16); omega
      simp only [hge, ↓reduceIte]
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
          lambda powers power limb = ok (powers, limb) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    exact ⟨powers, limb, hloop, fun j => hprev j (by omega)⟩
  | succ rem ih =>
    intro limb hlimb powers power cpow epow hprev
    have hlt : limb.val < 16 := by omega
    have hlt_u : limb < 16#usize := hlt
    obtain ⟨powers1, hupd, hget⟩ := array_update_eq powers limb power (by simpa using hlt)
    obtain ⟨power1, hmul, cpow1, epow1⟩ := pa_qm31_mul_refines power lambda cpow hlam
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
          lambda powers power limb = ok (ControlFlow.cont (powers1, power1, Usize.wrapping_add limb 1#usize)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
        ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      simp only [hlt_u, ↓reduceIte, hupd, hmul, lift, bind_ok]
    have hnext_val : (Usize.wrapping_add limb 1#usize).val = limb.val + 1 :=
      usize_wrapping_add_one_val limb (by omega)
    obtain ⟨out, last, hrec, hout_spec⟩ := ih (Usize.wrapping_add limb 1#usize) (by omega) powers1 power1 cpow1
      (by rw [hnext_val, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, epow1, epow])
      (fun j hj => by
        rw [hget j]
        by_cases hjeq : j.val = limb.val
        · simp only [hjeq, ↓reduceIte]
          refine ⟨cpow, ?_⟩
          rw [epow]; unfold R0P.copyPowers; rw [hjeq]
        · simp only [hjeq, ↓reduceIte]
          exact hprev j (by omega))
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
          lambda powers power limb = ok (out, last) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
      exact hrec
    exact ⟨out, last, hloop, hout_spec⟩

private theorem pa_pattern_inner_loop_refines
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hopen : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
    (powers : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (lam : QM31Exact)
    (hpow : ∀ j : Fin 16,
      PVQM31.CanonQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) ∧
      PVQM31.absQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) = R0P.copyPowers lam j)
    (p : Fin 14) :
    let pat := PA_CopyPatterns.val[p.val]'(by rw [PA_CopyPatterns.property]; exact p.isLt)
    let rpat := R0P.copyPatterns p
    ∀ (rem : Nat) (limb : Usize), limb.val + rem = 16 →
    ∀ (val : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 val →
    ∃ (last : Usize) (out : ProverAspis.aspis_core.field.QM31),
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
        openings powers limb pat val = ok (last, out) ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out =
        ((List.ofFn (fun l : Fin 16 => l)).drop limb.val).foldl (fun acc l =>
          if rpat.kinds l = 1 then
            acc + R0P.copyPowers lam l *
              (PVQM31.absQM31 (openings.val[(rpat.columns l).val]'(by rw [openings.property]; exact (rpat.columns l).isLt)) +
                (rpat.offsets l : QM31Exact))
          else acc) (PVQM31.absQM31 val) := by
  intro pat rpat rem
  induction rem with
  | zero =>
    intro limb hlimb val cval
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
          openings powers pat limb val = ok (ControlFlow.done (limb, val)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
        ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      have hge : ¬ (limb < 16#usize) := by change ¬ (limb.val < 16); omega
      simp only [hge, ↓reduceIte]
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
          openings powers limb pat val = ok (limb, val) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    have hdrop : (List.ofFn (fun l : Fin 16 => l)).drop limb.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_ofFn]; omega)
    rw [hdrop]
    exact ⟨limb, val, hloop, cval, rfl⟩
  | succ rem ih =>
    intro limb hlimb val cval
    have hlt : limb.val < 16 := by omega
    have hlt_u : limb < 16#usize := hlt
    let lfin : Fin 16 := ⟨limb.val, hlt⟩
    obtain ⟨hk_eq, hcol_eq, hoff_eq, hoff_canon⟩ := pa_copy_pattern_registry p lfin
    have hkind_idx : Array.index_usize pat.kinds limb =
        ok (pat.kinds.val[limb.val]'(by rw [pat.kinds.property]; exact hlt)) := by
      simp [Array.index_usize, hlt]
    have hnext_val : (Usize.wrapping_add limb 1#usize).val = limb.val + 1 :=
      usize_wrapping_add_one_val limb (by omega)
    have hdrop_step : (List.ofFn (fun l : Fin 16 => l)).drop limb.val =
        lfin :: (List.ofFn (fun l : Fin 16 => l)).drop (limb.val + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    by_cases hkeq : pat.kinds.val[limb.val]'(by rw [pat.kinds.property]; exact hlt) = 1#u8
    · have hrk : rpat.kinds lfin = 1 := by
        rw [← hk_eq]; exact congrArg UScalar.val hkeq
      have hcol_idx : Array.index_usize pat.columns limb =
          ok (pat.columns.val[limb.val]'(by rw [pat.columns.property]; exact hlt)) := by
        simp [Array.index_usize, hlt]
      have hcast_col : (core.convert.num.FromUsizeU8.from
          (pat.columns.val[limb.val]'(by rw [pat.columns.property]; exact hlt))).val =
          (rpat.columns lfin).val := by
        change (UScalar.cast .Usize _).val = _
        rw [PlatformWord.cast_u8_to_usize_val]; exact hcol_eq
      have hopen_idx : Array.index_usize openings
          (core.convert.num.FromUsizeU8.from
            (pat.columns.val[limb.val]'(by rw [pat.columns.property]; exact hlt))) =
          ok (openings.val[(rpat.columns lfin).val]'(by rw [openings.property]; exact (rpat.columns lfin).isLt)) := by
        simp [Array.index_usize, hcast_col, (rpat.columns lfin).isLt]
      have hoff_idx : Array.index_usize pat.offsets limb =
          ok (pat.offsets.val[limb.val]'(by rw [pat.offsets.property]; exact hlt)) := by
        simp [Array.index_usize, hlt]
      obtain ⟨qlift, hlift, cqlift, eqlift⟩ := pa_copy_lift_m31_refines _ hoff_canon
      obtain ⟨src, hsrc, csrc, esrc⟩ := pa_qm31_add_refines _ qlift (hopen (rpat.columns lfin)) cqlift
      have hpow_idx : Array.index_usize powers limb =
          ok (powers.val[limb.val]'(by rw [powers.property]; exact hlt)) := by
        simp [Array.index_usize, hlt]
      obtain ⟨prod, hprod, cprod, eprod⟩ := pa_qm31_mul_refines _ src (hpow lfin).1 csrc
      obtain ⟨val1, hval1, cval1, eval1⟩ := pa_qm31_add_refines val prod cval cprod
      have hbody :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
            openings powers pat limb val = ok (ControlFlow.cont (Usize.wrapping_add limb 1#usize, val1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
          ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
        rw [if_pos hlt_u, hkind_idx, bind_ok, if_pos hkeq, hcol_idx, bind_ok]
        simp only [lift, bind_ok]
        rw [hopen_idx, bind_ok, hoff_idx, bind_ok, hlift, bind_ok, hsrc, bind_ok, hpow_idx, bind_ok, hprod, bind_ok, hval1, bind_ok]
      obtain ⟨last, out, hout, cout, eout⟩ := ih (Usize.wrapping_add limb 1#usize) (by omega) val1 cval1
      have hloop :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
            openings powers limb pat val = ok (last, out) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
        rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
        exact hout
      refine ⟨last, out, hloop, cout, ?_⟩
      rw [hdrop_step, List.foldl_cons, if_pos hrk, ← hnext_val]
      rw [eval1, eprod, (hpow lfin).2, esrc, eqlift, semanticBase_eq_natCast, hoff_eq] at eout
      exact eout
    · have hrk : rpat.kinds lfin ≠ 1 := by
        rw [← hk_eq]; intro h1; exact hkeq (uscalar_eq_of_val h1)
      have hbody :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
            openings powers pat limb val = ok (ControlFlow.cont (Usize.wrapping_add limb 1#usize, val)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
          ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
        simp only [hlt_u, ↓reduceIte, hkind_idx, bind_ok, hkeq, lift]
      obtain ⟨last, out, hout, cout, eout⟩ := ih (Usize.wrapping_add limb 1#usize) (by omega) val cval
      have hloop :
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
            openings powers limb pat val = ok (last, out) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
        rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
        exact hout
      refine ⟨last, out, hloop, cout, ?_⟩
      rw [hdrop_step, List.foldl_cons, if_neg hrk, ← hnext_val]
      exact eout

private theorem pa_pattern_outer_loop_refines
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hopen : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
    (powers : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (lam : QM31Exact)
    (hpow : ∀ j : Fin 16,
      PVQM31.CanonQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) ∧
      PVQM31.absQM31 (powers.val[j.val]'(by rw [powers.property]; exact j.isLt)) = R0P.copyPowers lam j) :
    ∀ (rem : Nat) (pidx : Usize), pidx.val + rem = 14 →
    ∀ (limb : Usize) (res : Array ProverAspis.aspis_core.field.QM31 14#usize),
    (∀ j : Fin 14, j.val < pidx.val →
      PVQM31.CanonQM31 (res.val[j.val]'(by rw [res.property]; exact j.isLt)) ∧
      PVQM31.absQM31 (res.val[j.val]'(by rw [res.property]; exact j.isLt)) =
        R0P.copyPatternValuesLiteral
          (fun c => PVQM31.absQM31 (openings.val[c.val]'(by rw [openings.property]; exact c.isLt))) lam j) →
    ∃ out : Array ProverAspis.aspis_core.field.QM31 14#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
        openings powers limb res pidx = ok out ∧
      ∀ j : Fin 14,
        PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.copyPatternValuesLiteral
            (fun c => PVQM31.absQM31 (openings.val[c.val]'(by rw [openings.property]; exact c.isLt))) lam j := by
  intro rem
  induction rem with
  | zero =>
    intro pidx hpidx limb res hprev
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
          openings powers limb res pidx = ok (ControlFlow.done res) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1
      have hge : ¬ (pidx < 14#usize) := by change ¬ (pidx.val < 14); omega
      simp only [hge, ↓reduceIte]
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
          openings powers limb res pidx = ok res := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    exact ⟨res, hloop, fun j => hprev j (by omega)⟩
  | succ rem ih =>
    intro pidx hpidx limb res hprev
    have hlt : pidx.val < 14 := by omega
    have hlt_u : pidx < 14#usize := hlt
    let pfin : Fin 14 := ⟨pidx.val, hlt⟩
    have hpat_idx : Array.index_usize PA_CopyPatterns pidx =
        ok (PA_CopyPatterns.val[pidx.val]'(by rw [PA_CopyPatterns.property]; exact hlt)) := by
      simp [Array.index_usize, hlt]
    obtain ⟨limb1, pval, hpval, cpval, epval⟩ :=
      pa_pattern_inner_loop_refines openings hopen powers lam hpow pfin 16 0#usize rfl
        ProverAspis.aspis_core.field.QM31.ZERO canon_qm31_zero
    obtain ⟨res1, hupd, hget⟩ := array_update_eq res pidx pval (by simpa using hlt)
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
          openings powers limb res pidx = ok (ControlFlow.cont (limb1, res1, Usize.wrapping_add pidx 1#usize)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1
      dsimp only [pfin] at hpval
      rw [if_pos hlt_u, hpat_idx, bind_ok, hpval, bind_ok]
      change (do let a ← res.update pidx pval; let pattern_index1 ← lift (pidx.wrapping_add 1#usize); ok (ControlFlow.cont (limb1, a, pattern_index1))) = _
      rw [hupd]
      simp only [lift]
      exact (bind_ok res1 _).trans (bind_ok (pidx.wrapping_add 1#usize) _)
    have hnext_val : (Usize.wrapping_add pidx 1#usize).val = pidx.val + 1 :=
      usize_wrapping_add_one_val pidx (by omega)
    obtain ⟨out, hrec, hout_spec⟩ := ih (Usize.wrapping_add pidx 1#usize) (by omega) limb1 res1 (fun j hj => by
      rw [hget j]
      by_cases hjeq : j.val = pidx.val
      · simp only [hjeq, ↓reduceIte]
        have hjfin : j = pfin := Fin.ext hjeq
        subst hjfin
        refine ⟨cpval, ?_⟩
        have hz0 : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
          rw [← absQM31_tr, trQM31_zero_l, AspisRefine.absQM31_zero]
        have hdz : (List.ofFn (fun l : Fin 16 => l)).drop (0#usize).val = List.ofFn (fun l : Fin 16 => l) :=
          List.drop_zero
        rw [hz0, hdz] at epval
        exact epval
      · simp only [hjeq, ↓reduceIte]
        exact hprev j (by omega))
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
          openings powers limb res pidx = ok out := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
      exact hrec
    exact ⟨out, hloop, hout_spec⟩

theorem pa_pattern_values_refines
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (lambda : ProverAspis.aspis_core.field.QM31)
    (hopen : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
    (hlam : PVQM31.CanonQM31 lambda) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 14#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values openings lambda = ok out ∧
      ∀ j : Fin 14,
        PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.copyPatternValuesLiteral
            (fun c => PVQM31.absQM31 (openings.val[c.val]'(by rw [openings.property]; exact c.isLt)))
            (PVQM31.absQM31 lambda) j := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values
    ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal
  obtain ⟨powers1, limb, hpow_ok, hpow_spec⟩ :=
    pa_pattern_powers_loop_refines lambda hlam 16 0#usize rfl
      (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO) lambda hlam rfl
      (fun j hj => by simp at hj)
  simp only [hpow_ok, bind_ok]
  exact pa_pattern_outer_loop_refines openings hopen powers1 (PVQM31.absQM31 lambda) hpow_spec
    14 0#usize rfl limb (Array.repeat 14#usize ProverAspis.aspis_core.field.QM31.ZERO)
    (fun j hj => by simp at hj)

/-! ## 4. `link_weight`, `accumulate_endpoint`, `evaluate_with_selectors_loop`, `copy_residual` -/

private theorem pa_link_weight_refines (i : Fin 136) (append_index : U64)
    (variant : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1) :
    let link := PA_CopyLinks.val[i.val]'(by rw [PA_CopyLinks.property]; exact i.isLt)
    let mlink := AspisRefine.Semantic.semBModelLink i
    let mvar := AspisRefine.Semantic.semBCopyVariant (trCopyVariant variant)
    ∃ w : U32,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight link append_index variant = ok w ∧
      PVQM31.CanonM31 w ∧
      AspisRefine.Semantic.semanticBase w = R0P.copyLinkWeight mlink append_index.val mvar := by
  intro link mlink mvar
  have heq := pa_copy_link_eq_x1 i
  have hreg := AspisRefine.Semantic.semB_copy_link_registry i
  have hbnd := AspisRefine.Semantic.semB_copy_link_bounds i
  have hwk_eq : link.weight_kind.val = mlink.weightKind.val := by
    rw [heq.2.1]; exact hreg.2.1
  have hwl_eq : link.weight_level.val = mlink.weightLevel := by
    rw [heq.2.2.1]; exact hreg.2.2.1
  have hwl_lt : link.weight_level.val < 64 := by
    rw [heq.2.2.1]; exact hbnd.2.2.1
  have hwk_lt : link.weight_kind.val < 5 := by
    rw [heq.2.1]; exact hbnd.2.1
  have hbit_val : ∀ (sh : U8), sh.val < 64 →
      (UScalar.cast .U32 ((U64.wrapping_shr append_index (core.convert.num.FromU32U8.from sh)) &&& 1#u64)).val =
        (append_index.val >>> sh.val) &&& 1 := by
    intro sh hsh
    have hsh32 : (core.convert.num.FromU32U8.from sh).val = sh.val := by
      change (UScalar.cast .U32 sh).val = sh.val
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change sh.val < 2 ^ 32; omega)
    have hshr : (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from sh)).val =
        append_index.val >>> sh.val := by
      change (append_index.bv.ushiftRight ((core.convert.num.FromU32U8.from sh).val % 64)).toNat = _
      rw [hsh32, Nat.mod_eq_of_lt hsh, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight]
      rfl
    have hand : ((U64.wrapping_shr append_index (core.convert.num.FromU32U8.from sh)) &&& 1#u64).val =
        (append_index.val >>> sh.val) &&& 1 := by
      let one64 : U64 := 1#u64
      change ((U64.wrapping_shr append_index (core.convert.num.FromU32U8.from sh)).bv &&& one64.bv).toNat = _
      rw [BitVec.toNat_and]
      change (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from sh)).val &&& 1 = _
      rw [hshr]
    rw [UScalar.cast_val_eq, hand]
    have hle1 : ((append_index.val >>> sh.val) &&& 1) ≤ 1 := Nat.and_le_right
    exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)
  have hwk_cases : link.weight_kind = (0#uscalar : U8) ∨ link.weight_kind = (1#uscalar : U8) ∨
      link.weight_kind = (2#uscalar : U8) ∨ link.weight_kind = (3#uscalar : U8) ∨
      link.weight_kind = (4#uscalar : U8) := by
    have hv := hwk_lt
    rcases (by omega : link.weight_kind.val = 0 ∨ link.weight_kind.val = 1 ∨
        link.weight_kind.val = 2 ∨ link.weight_kind.val = 3 ∨ link.weight_kind.val = 4) with h | h | h | h | h
    · exact Or.inl (uscalar_eq_of_val h)
    · exact Or.inr (Or.inl (uscalar_eq_of_val h))
    · exact Or.inr (Or.inr (Or.inl (uscalar_eq_of_val h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (uscalar_eq_of_val h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (uscalar_eq_of_val h))))
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
  unfold R0P.copyLinkWeight
  rw [← hwk_eq]
  rcases hwk_cases with hwk | hwk | hwk | hwk | hwk
  · rw [hwk]
    refine ⟨ProverAspis.aspis_core.field.M31.ONE, rfl, ?_, ?_⟩
    · simp [ProverAspis.aspis_core.field.M31.ONE, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
    · simp [ProverAspis.aspis_core.field.M31.ONE, semanticBase_eq_natCast]; rfl
  · rw [hwk]
    cases variant
    · refine ⟨1#u32, ?_, ?_, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
          core.convert.num.FromU32Bool.from, lift]
      · simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
      · simp [mvar, trCopyVariant, AspisRefine.Semantic.semBCopyVariant, semanticBase_eq_natCast]; rfl
    · refine ⟨0#u32, ?_, ?_, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.read_discriminant,
          core.convert.num.FromU32Bool.from, lift]
      · simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
      · simp [mvar, trCopyVariant, AspisRefine.Semantic.semBCopyVariant, semanticBase_eq_natCast]; rfl
  · rw [hwk]
    cases variant
    · refine ⟨0#u32, ?_, ?_, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
          ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.read_discriminant,
          core.convert.num.FromU32Bool.from, lift]
      · simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
      · simp [mvar, trCopyVariant, AspisRefine.Semantic.semBCopyVariant, semanticBase_eq_natCast]; rfl
    · refine ⟨1#u32, ?_, ?_, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
          core.convert.num.FromU32Bool.from, lift]
      · simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
      · simp [mvar, trCopyVariant, AspisRefine.Semantic.semBCopyVariant, semanticBase_eq_natCast]; rfl
  · rw [hwk]
    simp only [lift, bind_ok]
    set bit32 : U32 := UScalar.cast .U32 ((U64.wrapping_shr append_index (core.convert.num.FromU32U8.from link.weight_level)) &&& 1#u64)
    have hbv : bit32.val = (append_index.val >>> link.weight_level.val) &&& 1 := hbit_val link.weight_level hwl_lt
    have hble1 : bit32.val ≤ 1 := by rw [hbv]; exact Nat.and_le_right
    have hsub : (U32.wrapping_sub 1#u32 bit32).val = 1 - bit32.val := by
      let one32 : U32 := 1#u32
      change (one32.bv - bit32.bv).toNat = 1 - bit32.val
      rw [BitVec.toNat_sub]
      have h1 : one32.bv.toNat = 1 := rfl
      rw [h1]
      change (2 ^ 32 - bit32.val + 1) % 2 ^ 32 = 1 - bit32.val
      omega
    refine ⟨U32.wrapping_sub 1#u32 bit32, rfl, ?_, ?_⟩
    · simp only [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]; omega
    · rw [semanticBase_eq_natCast, hsub, hbv, hwl_eq]; rfl
  · rw [hwk]
    simp only [lift, bind_ok]
    set bit32 : U32 := UScalar.cast .U32 ((U64.wrapping_shr append_index (core.convert.num.FromU32U8.from link.weight_level)) &&& 1#u64)
    have hbv : bit32.val = (append_index.val >>> link.weight_level.val) &&& 1 := hbit_val link.weight_level hwl_lt
    have hble1 : bit32.val ≤ 1 := by rw [hbv]; exact Nat.and_le_right
    refine ⟨bit32, rfl, ?_, ?_⟩
    · simp only [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]; omega
    · rw [semanticBase_eq_natCast, hbv, hwl_eq]; rfl

private theorem pa_accumulate_endpoint_refines
    (values weights : Array ProverAspis.aspis_core.field.QM31 2#usize)
    (hvals : ∀ j : Fin 2, PVQM31.CanonQM31 (values.val[j.val]'(by rw [values.property]; exact j.isLt)))
    (hwts : ∀ j : Fin 2, PVQM31.CanonQM31 (weights.val[j.val]'(by rw [weights.property]; exact j.isLt)))
    (ep : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestEndpoint)
    (mep : R0P.CopyEndpoint)
    (hrow_eq : ep.row.val = mep.row.val)
    (hslot_eq : ep.slot.val = mep.slot.val)
    (hpat_eq : ep.pattern.val = mep.pattern.val)
    (tag : U32) (htag_c : PVQM31.CanonM31 tag)
    (weight : U32) (hwt_c : PVQM31.CanonM31 weight)
    (patterns : Array ProverAspis.aspis_core.field.QM31 14#usize)
    (hpats : ∀ j : Fin 14, PVQM31.CanonQM31 (patterns.val[j.val]'(by rw [patterns.property]; exact j.isLt)))
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hs : CanonSelectors s) :
    ∃ (values1 weights1 : Array ProverAspis.aspis_core.field.QM31 2#usize),
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint
        values weights ep tag weight patterns s = ok (values1, weights1) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (values1.val[j.val]'(by rw [values1.property]; exact j.isLt))) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (weights1.val[j.val]'(by rw [weights1.property]; exact j.isLt))) ∧
      (let res := R0P.copyAccumulateEndpoint
          (fun j => PVQM31.absQM31 (values.val[j.val]'(by rw [values.property]; exact j.isLt)))
          (fun j => PVQM31.absQM31 (weights.val[j.val]'(by rw [weights.property]; exact j.isLt)))
          mep tag.val (AspisRefine.Semantic.semanticBase weight)
          (fun j => PVQM31.absQM31 (patterns.val[j.val]'(by rw [patterns.property]; exact j.isLt)))
          (AspisRefine.Semantic.absSelectors (trSelectors s))
       (∀ j : Fin 2, PVQM31.absQM31 (values1.val[j.val]'(by rw [values1.property]; exact j.isLt)) = res.1 j) ∧
       (∀ j : Fin 2, PVQM31.absQM31 (weights1.val[j.val]'(by rw [weights1.property]; exact j.isLt)) = res.2 j)) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint
  have hrow_cast : (core.convert.num.FromUsizeU16.from ep.row).val = mep.row.val := by
    change (UScalar.cast .Usize ep.row).val = _
    rw [PlatformWord.cast_u16_to_usize_val, hrow_eq]
  have hslot_cast : (core.convert.num.FromUsizeU8.from ep.slot).val = mep.slot.val := by
    change (UScalar.cast .Usize ep.slot).val = _
    rw [PlatformWord.cast_u8_to_usize_val, hslot_eq]
  have hpat_cast : (core.convert.num.FromUsizeU8.from ep.pattern).val = mep.pattern.val := by
    change (UScalar.cast .Usize ep.pattern).val = _
    rw [PlatformWord.cast_u8_to_usize_val, hpat_eq]
  obtain ⟨sel, hsel, csel, esel⟩ := pa_selectors_row_refines s hs
    (core.convert.num.FromUsizeU16.from ep.row) (by rw [hrow_cast]; exact mep.row.isLt)
  have hsel_row : PVQM31.absQM31 sel = R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) mep.row := by
    rw [esel]; congr 1; exact Fin.ext hrow_cast
  have hwt_idx : Array.index_usize weights (core.convert.num.FromUsizeU8.from ep.slot) =
      ok (weights.val[mep.slot.val]'(by rw [weights.property]; exact mep.slot.isLt)) := by
    simp [Array.index_usize, hslot_cast, mep.slot.isLt]
  obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_mul_m31_refines sel weight csel hwt_c
  obtain ⟨q2, hq2, cq2, eq2⟩ := pa_qm31_add_refines _ q1 (hwts mep.slot) cq1
  obtain ⟨weights1, hwupd, hwget⟩ := array_update_eq weights (core.convert.num.FromUsizeU8.from ep.slot) q2
    (by simpa [hslot_cast] using mep.slot.isLt)
  obtain ⟨q3, hq3, cq3, eq3⟩ := pa_copy_lift_m31_refines tag htag_c
  have hpat_idx : Array.index_usize patterns (core.convert.num.FromUsizeU8.from ep.pattern) =
      ok (patterns.val[mep.pattern.val]'(by rw [patterns.property]; exact mep.pattern.isLt)) := by
    simp [Array.index_usize, hpat_cast, mep.pattern.isLt]
  obtain ⟨comp, hcomp, ccomp, ecomp⟩ := pa_qm31_add_refines q3 _ cq3 (hpats mep.pattern)
  have hval_idx : Array.index_usize values (core.convert.num.FromUsizeU8.from ep.slot) =
      ok (values.val[mep.slot.val]'(by rw [values.property]; exact mep.slot.isLt)) := by
    simp [Array.index_usize, hslot_cast, mep.slot.isLt]
  obtain ⟨q6, hq6, cq6, eq6⟩ := pa_qm31_mul_refines sel comp csel ccomp
  obtain ⟨q7, hq7, cq7, eq7⟩ := pa_qm31_add_refines _ q6 (hvals mep.slot) cq6
  obtain ⟨values1, hvupd, hvget⟩ := array_update_eq values (core.convert.num.FromUsizeU8.from ep.slot) q7
    (by simpa [hslot_cast] using mep.slot.isLt)
  simp only [lift, bind_ok, hsel, hwt_idx, hq1, hq2, hwupd, hq3, hpat_idx, hcomp, hval_idx, hq6, hq7, hvupd]
  refine ⟨values1, weights1, rfl, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hvget j]; split_ifs <;> [exact cq7; exact hvals j]
  · intro j; rw [hwget j]; split_ifs <;> [exact cq2; exact hwts j]
  · intro j
    rw [hvget j, hslot_cast]
    unfold R0P.copyAccumulateEndpoint
    by_cases hjs : j = mep.slot
    · subst hjs
      simp only [↓reduceIte, Function.update_self]
      rw [eq7, eq6, ecomp, eq3, semanticBase_eq_natCast, hsel_row]
    · have hjne : j.val ≠ mep.slot.val := fun h => hjs (Fin.ext h)
      simp only [hjne, ↓reduceIte, Function.update_of_ne hjs]
  · intro j
    rw [hwget j, hslot_cast]
    unfold R0P.copyAccumulateEndpoint
    by_cases hjs : j = mep.slot
    · subst hjs
      simp only [↓reduceIte, Function.update_self]
      rw [eq2, eq1, hsel_row]
    · have hjne : j.val ≠ mep.slot.val := fun h => hjs (Fin.ext h)
      simp only [hjne, ↓reduceIte, Function.update_of_ne hjs]

private def absCopyRow
    (a0 a1 a2 a3 : Array ProverAspis.aspis_core.field.QM31 2#usize) : R0P.CopyRowExtension QM31Exact :=
  { producerValues := fun j => PVQM31.absQM31 (a0.val[j.val]'(by rw [a0.property]; exact j.isLt))
    producerWeights := fun j => PVQM31.absQM31 (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))
    consumerValues := fun j => PVQM31.absQM31 (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))
    consumerWeights := fun j => PVQM31.absQM31 (a3.val[j.val]'(by rw [a3.property]; exact j.isLt)) }

private theorem pa_eval_loop_refines
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (hs : CanonSelectors s)
    (append_index : U64)
    (variant : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
    (patterns : Array ProverAspis.aspis_core.field.QM31 14#usize)
    (hpats : ∀ j : Fin 14, PVQM31.CanonQM31 (patterns.val[j.val]'(by rw [patterns.property]; exact j.isLt))) :
    ∀ (rem : Nat) (lidx : Usize), lidx.val + rem = 136 →
    ∀ (a0 a1 a2 a3 : Array ProverAspis.aspis_core.field.QM31 2#usize),
    (∀ j : Fin 2, PVQM31.CanonQM31 (a0.val[j.val]'(by rw [a0.property]; exact j.isLt))) →
    (∀ j : Fin 2, PVQM31.CanonQM31 (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))) →
    (∀ j : Fin 2, PVQM31.CanonQM31 (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))) →
    (∀ j : Fin 2, PVQM31.CanonQM31 (a3.val[j.val]'(by rw [a3.property]; exact j.isLt))) →
    ∃ (b0 b1 b2 b3 : Array ProverAspis.aspis_core.field.QM31 2#usize),
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
        s append_index variant patterns a0 a1 a2 a3 lidx = ok (b0, b1, b2, b3) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (b0.val[j.val]'(by rw [b0.property]; exact j.isLt))) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (b1.val[j.val]'(by rw [b1.property]; exact j.isLt))) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (b2.val[j.val]'(by rw [b2.property]; exact j.isLt))) ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (b3.val[j.val]'(by rw [b3.property]; exact j.isLt))) ∧
      absCopyRow b0 b1 b2 b3 =
        (R0P.copyLinks.drop lidx.val).foldl (fun row link =>
          let weight := R0P.copyLinkWeight link append_index.val (AspisRefine.Semantic.semBCopyVariant (trCopyVariant variant))
          let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
            link.producer link.tag weight
            (fun j => PVQM31.absQM31 (patterns.val[j.val]'(by rw [patterns.property]; exact j.isLt)))
            (AspisRefine.Semantic.absSelectors (trSelectors s))
          let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
            link.consumer link.tag weight
            (fun j => PVQM31.absQM31 (patterns.val[j.val]'(by rw [patterns.property]; exact j.isLt)))
            (AspisRefine.Semantic.absSelectors (trSelectors s))
          ⟨producer.1, producer.2, consumer.1, consumer.2⟩) (absCopyRow a0 a1 a2 a3) := by
  intro rem
  induction rem with
  | zero =>
    intro lidx hlidx a0 a1 a2 a3 c0 c1 c2 c3
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
          s append_index variant patterns a0 a1 a2 a3 lidx = ok (ControlFlow.done (a0, a1, a2, a3)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1
      have hge : ¬ (lidx < 136#usize) := by change ¬ (lidx.val < 136); omega
      simp only [hge, ↓reduceIte]
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
          s append_index variant patterns a0 a1 a2 a3 lidx = ok (a0, a1, a2, a3) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    have hdrop : R0P.copyLinks.drop lidx.val = [] :=
      List.drop_eq_nil_of_le (by rw [AspisRefine.Semantic.semB_copy_links_length]; omega)
    rw [hdrop]
    exact ⟨a0, a1, a2, a3, hloop, c0, c1, c2, c3, rfl⟩
  | succ rem ih =>
    intro lidx hlidx a0 a1 a2 a3 c0 c1 c2 c3
    have hlt : lidx.val < 136 := by omega
    have hlt_u : lidx < 136#usize := hlt
    let ifin : Fin 136 := ⟨lidx.val, hlt⟩
    have hlink_idx : Array.index_usize PA_CopyLinks lidx =
        ok (PA_CopyLinks.val[lidx.val]'(by rw [PA_CopyLinks.property]; exact hlt)) := by
      simp [Array.index_usize, hlt]
    obtain ⟨w, hw, cw, ew⟩ := pa_link_weight_refines ifin append_index variant
    have heq := pa_copy_link_eq_x1 ifin
    have hreg := AspisRefine.Semantic.semB_copy_link_registry ifin
    have hbnd := AspisRefine.Semantic.semB_copy_link_bounds ifin
    have htag_c : PVQM31.CanonM31 (PA_CopyLinks.val[lidx.val]'(by rw [PA_CopyLinks.property]; exact hlt)).tag := by
      change PVQM31.CanonM31 (PA_CopyLinks.val[ifin.val]'(by rw [PA_CopyLinks.property]; exact ifin.isLt)).tag
      rw [heq.1]; exact hbnd.1
    have htag_eq : (PA_CopyLinks.val[ifin.val]'(by rw [PA_CopyLinks.property]; exact ifin.isLt)).tag.val =
        (AspisRefine.Semantic.semBModelLink ifin).tag := by
      rw [heq.1]; exact hreg.1
    obtain ⟨a4, a5, hprod, c4, c5, epv, epw⟩ := pa_accumulate_endpoint_refines a0 a1 c0 c1
      (PA_CopyLinks.val[ifin.val]'(by rw [PA_CopyLinks.property]; exact ifin.isLt)).producer
      (AspisRefine.Semantic.semBModelLink ifin).producer
      (by rw [heq.2.2.2.1]; exact hreg.2.2.2.1)
      (by rw [heq.2.2.2.2.1]; exact hreg.2.2.2.2.1)
      (by rw [heq.2.2.2.2.2.1]; exact hreg.2.2.2.2.2.1)
      _ htag_c w cw patterns hpats s hs
    obtain ⟨a6, a7, hcons, c6, c7, ecv, ecw⟩ := pa_accumulate_endpoint_refines a2 a3 c2 c3
      (PA_CopyLinks.val[ifin.val]'(by rw [PA_CopyLinks.property]; exact ifin.isLt)).consumer
      (AspisRefine.Semantic.semBModelLink ifin).consumer
      (by rw [heq.2.2.2.2.2.2.1]; exact hreg.2.2.2.2.2.2.1)
      (by rw [heq.2.2.2.2.2.2.2.1]; exact hreg.2.2.2.2.2.2.2.1)
      (by rw [heq.2.2.2.2.2.2.2.2]; exact hreg.2.2.2.2.2.2.2.2)
      _ htag_c w cw patterns hpats s hs
    have hbody :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
          s append_index variant patterns a0 a1 a2 a3 lidx =
          ok (ControlFlow.cont (a4, a5, a6, a7, Usize.wrapping_add lidx 1#usize)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1
      dsimp only [ifin] at hw hprod hcons
      rw [if_pos hlt_u, hlink_idx, bind_ok, hw, bind_ok, hprod, bind_ok]
      simp only [hcons, lift, bind_ok]
      rfl
    have hnext_val : (Usize.wrapping_add lidx 1#usize).val = lidx.val + 1 :=
      usize_wrapping_add_one_val lidx (by omega)
    obtain ⟨b0, b1, b2, b3, hrec, cb0, cb1, cb2, cb3, eabs⟩ :=
      ih (Usize.wrapping_add lidx 1#usize) (by omega) a4 a5 a6 a7 c4 c5 c6 c7
    have hloop :
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
          s append_index variant patterns a0 a1 a2 a3 lidx = ok (b0, b1, b2, b3) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
      exact hrec
    refine ⟨b0, b1, b2, b3, hloop, cb0, cb1, cb2, cb3, ?_⟩
    have hdrop_step : R0P.copyLinks.drop lidx.val =
        AspisRefine.Semantic.semBModelLink ifin :: R0P.copyLinks.drop (lidx.val + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [AspisRefine.Semantic.semB_copy_links_length]; omega)]
      rfl
    rw [hdrop_step, List.foldl_cons, ← hnext_val, eabs]
    congr 1
    unfold absCopyRow
    congr 1 <;> funext j
    · rw [← htag_eq, ← ew]; exact epv j
    · rw [← htag_eq, ← ew]; exact epw j
    · rw [← htag_eq, ← ew]; exact ecv j
    · rw [← htag_eq, ← ew]; exact ecw j

private theorem pa_copy_residual_refines
    (a0 a1 a2 a3 : Array ProverAspis.aspis_core.field.QM31 2#usize)
    (c0 : ∀ j : Fin 2, PVQM31.CanonQM31 (a0.val[j.val]'(by rw [a0.property]; exact j.isLt)))
    (c1 : ∀ j : Fin 2, PVQM31.CanonQM31 (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (c2 : ∀ j : Fin 2, PVQM31.CanonQM31 (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)))
    (c3 : ∀ j : Fin 2, PVQM31.CanonQM31 (a3.val[j.val]'(by rw [a3.property]; exact j.isLt)))
    (helper chi : ProverAspis.aspis_core.field.QM31)
    (ch : PVQM31.CanonQM31 helper) (cchi : PVQM31.CanonQM31 chi) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual
        { producer_values := a0, producer_weights := a1, consumer_values := a2, consumer_weights := a3 }
        helper chi = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out = R0P.copyResidual (absCopyRow a0 a1 a2 a3) (PVQM31.absQM31 helper) (PVQM31.absQM31 chi) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual
  have hi0 : ∀ (a : Array ProverAspis.aspis_core.field.QM31 2#usize),
      Array.index_usize a 0#usize = ok (a.val[0]'(by rw [a.property]; decide)) := fun a => by simp [Array.index_usize]
  have hi1 : ∀ (a : Array ProverAspis.aspis_core.field.QM31 2#usize),
      Array.index_usize a 1#usize = ok (a.val[1]'(by rw [a.property]; decide)) := fun a => by simp [Array.index_usize]
  obtain ⟨d0, hd0, cd0, ed0⟩ := pa_qm31_sub_refines chi _ cchi (c0 ⟨0, by decide⟩)
  obtain ⟨d1, hd1, cd1, ed1⟩ := pa_qm31_sub_refines chi _ cchi (c0 ⟨1, by decide⟩)
  obtain ⟨d2, hd2, cd2, ed2⟩ := pa_qm31_sub_refines chi _ cchi (c2 ⟨0, by decide⟩)
  obtain ⟨d3, hd3, cd3, ed3⟩ := pa_qm31_sub_refines chi _ cchi (c2 ⟨1, by decide⟩)
  obtain ⟨pden, hpden, cpden, epden⟩ := pa_qm31_mul_refines d0 d1 cd0 cd1
  obtain ⟨cden, hcden, ccden, ecden⟩ := pa_qm31_mul_refines d2 d3 cd2 cd3
  obtain ⟨pn0, hpn0, cpn0, epn0⟩ := pa_qm31_mul_refines _ d1 (c1 ⟨0, by decide⟩) cd1
  obtain ⟨pn1, hpn1, cpn1, epn1⟩ := pa_qm31_mul_refines _ d0 (c1 ⟨1, by decide⟩) cd0
  obtain ⟨pnum, hpnum, cpnum, epnum⟩ := pa_qm31_add_refines pn0 pn1 cpn0 cpn1
  obtain ⟨cn0, hcn0, ccn0, ecn0⟩ := pa_qm31_mul_refines _ d3 (c3 ⟨0, by decide⟩) cd3
  obtain ⟨cn1, hcn1, ccn1, ecn1⟩ := pa_qm31_mul_refines _ d2 (c3 ⟨1, by decide⟩) cd2
  obtain ⟨cnum, hcnum, ccnum, ecnum⟩ := pa_qm31_add_refines cn0 cn1 ccn0 ccn1
  obtain ⟨q20, hq20, cq20, eq20⟩ := pa_qm31_mul_refines helper cden ch ccden
  obtain ⟨q21, hq21, cq21, eq21⟩ := pa_qm31_add_refines q20 cnum cq20 ccnum
  obtain ⟨q22, hq22, cq22, eq22⟩ := pa_qm31_mul_refines pden q21 cpden cq21
  obtain ⟨q23, hq23, cq23, eq23⟩ := pa_qm31_mul_refines cden pnum ccden cpnum
  obtain ⟨unmuted, hunmuted, cunmuted, eunmuted⟩ := pa_qm31_sub_refines q22 q23 cq22 cq23
  obtain ⟨q24, hq24, cq24, eq24⟩ := pa_qm31_mul_refines pden cden cpden ccden
  obtain ⟨out, hout, cout, eout⟩ := pa_qm31_mul_refines q24 unmuted cq24 cunmuted
  have hd_arr0 : Array.index_usize (Array.make 4#usize [d0, d1, d2, d3]) 0#usize = ok d0 := by simp [Array.index_usize, Array.make]
  have hd_arr1 : Array.index_usize (Array.make 4#usize [d0, d1, d2, d3]) 1#usize = ok d1 := by simp [Array.index_usize, Array.make]
  have hd_arr2 : Array.index_usize (Array.make 4#usize [d0, d1, d2, d3]) 2#usize = ok d2 := by simp [Array.index_usize, Array.make]
  have hd_arr3 : Array.index_usize (Array.make 4#usize [d0, d1, d2, d3]) 3#usize = ok d3 := by simp [Array.index_usize, Array.make]
  simp only [hi0, hi1, hd0, hd1, hd2, hd3, hd_arr0, hd_arr1, hd_arr2, hd_arr3,
    hpden, hcden, hpn0, hpn1, hpnum, hcn0, hcn1, hcnum, hq20, hq21, hq22, hq23, hunmuted, hq24, hout, bind_ok]
  refine ⟨out, rfl, cout, ?_⟩
  rw [eout, eq24, eunmuted, eq22, eq23, eq21, eq20, epden, ecden, epnum, ecnum, epn0, epn1, ecn0, ecn1, ed0, ed1, ed2, ed3]
  unfold R0P.copyResidual R0P.copyDenomProd R0P.copyResidualUnmuted
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rfl

/-! ## 5. Main Copy Terminal Equivalence (`ProverAspis` ↔ `AspisX1`) -/

/-- `ProverAspis` `pair_forest_copy_terminal.evaluate_with_selectors` refines `R0P.copyEvaluateWithSelectors`
and `R0P.copyActiveLiteral` unconditionally on all canonical inputs (under adopted `u16::count_ones` and
`u16::trailing_zeros` contracts). -/
theorem pa_evaluate_with_selectors_refines
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (h1_z : ProverAspis.aspis_core.field.QM31)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (lambda chi : ProverAspis.aspis_core.field.QM31)
    (append_index : U64)
    (variant : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
    (hopen : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
    (hh1 : PVQM31.CanonQM31 h1_z) (hs : CanonSelectors s)
    (hlam : PVQM31.CanonQM31 lambda) (hchi : PVQM31.CanonQM31 chi) :
    ∃ out : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledCopyTerminalV1,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
        openings h1_z s lambda chi append_index variant = ok out ∧
      PVQM31.CanonQM31 out.residual ∧ PVQM31.CanonQM31 out.active ∧
      PVQM31.absQM31 out.residual =
        (R0P.copyEvaluateWithSelectors
          (fun j => PVQM31.absQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
          (PVQM31.absQM31 h1_z) (AspisRefine.Semantic.absSelectors (trSelectors s))
          (PVQM31.absQM31 lambda) (PVQM31.absQM31 chi)
          append_index.val (AspisRefine.Semantic.semBCopyVariant (trCopyVariant variant))).1 ∧
      PVQM31.absQM31 out.active = R0P.copyActiveLiteral (AspisRefine.Semantic.absSelectors (trSelectors s)) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
  obtain ⟨pats, hpats_ok, hpats_spec⟩ := pa_pattern_values_refines openings lambda hopen hlam
  have cz : ∀ j : Fin 2, PVQM31.CanonQM31
      ((Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO).val[j.val]'(by
        rw [(Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; exact j.isLt)) := by
    intro j
    have : (Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO).val[j.val]'(by
        rw [(Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; exact j.isLt) =
        ProverAspis.aspis_core.field.QM31.ZERO := by
      fin_cases j <;> rfl
    rw [this]; exact canon_qm31_zero
  obtain ⟨b0, b1, b2, b3, hloop, cb0, cb1, cb2, cb3, eabs⟩ :=
    pa_eval_loop_refines s hs append_index variant pats (fun j => (hpats_spec j).1)
      136 0#usize rfl _ _ _ _ cz cz cz cz
  obtain ⟨act, hact, cact, eact⟩ := pa_active_literal_refines hco htz s hs
  obtain ⟨res, hres, cres, eres⟩ := pa_copy_residual_refines b0 b1 b2 b3 cb0 cb1 cb2 cb3 h1_z chi hh1 hchi
  obtain ⟨out_r, houtr, coutr, eoutr⟩ := pa_qm31_mul_refines act res cact cres
  simp only [hpats_ok, hloop, hact, hres, houtr, bind_ok, uncurry]
  refine ⟨⟨out_r, act⟩, rfl, coutr, cact, ?_, eact⟩
  rw [eoutr, eact, eres, eabs]
  unfold R0P.copyEvaluateWithSelectors
  have hpat_fn : (fun j : Fin 14 => PVQM31.absQM31 (pats.val[j.val]'(by rw [pats.property]; exact j.isLt))) =
      R0P.copyPatternValuesLiteral
        (fun c => PVQM31.absQM31 (openings.val[c.val]'(by rw [openings.property]; exact c.isLt)))
        (PVQM31.absQM31 lambda) := by
    funext j; exact (hpats_spec j).2
  have hinit : absCopyRow
      (Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO)
      (Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO)
      (Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO)
      (Array.repeat 2#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ := by
    have hz0 : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
      rw [← absQM31_tr, trQM31_zero_l, AspisRefine.absQM31_zero]
    unfold absCopyRow
    congr 1 <;> (funext j; fin_cases j <;> exact hz0)
  have hdz : R0P.copyLinks.drop (0#usize).val = R0P.copyLinks := List.drop_zero
  simp only [hdz, hpat_fn, hinit]

/-- **Copy Terminal Cross-Emission Equivalence (`ProverAspis` ↔ `AspisX1`)**:
On all canonical inputs, both `ProverAspis` (`*_literal`) and `AspisX1` (`*_mask_basis` /
`*_windowed`) return `ok` with the exact same canonical `(residual, active)` pair. -/
theorem pa_evaluate_with_selectors_eq_x1
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (h1_z : ProverAspis.aspis_core.field.QM31)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (lambda chi : ProverAspis.aspis_core.field.QM31)
    (append_index : U64)
    (variant : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
    (hopen : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt)))
    (hh1 : PVQM31.CanonQM31 h1_z) (hs : CanonSelectors s)
    (hlam : PVQM31.CanonQM31 lambda) (hchi : PVQM31.CanonQM31 chi) :
    ∃ out_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledCopyTerminalV1,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
        openings h1_z s lambda chi append_index variant = ok out_pa ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
        (mapArray trQM31 openings) (trQM31 h1_z) (trSelectors s) (trQM31 lambda) (trQM31 chi)
        append_index (trCopyVariant variant) = ok (trCopyResult out_pa) ∧
      PVQM31.CanonQM31 out_pa.residual ∧ PVQM31.CanonQM31 out_pa.active := by
  obtain ⟨out_pa, hpa, cr_pa, ca_pa, er_pa, ea_pa⟩ :=
    pa_evaluate_with_selectors_refines hco htz openings h1_z s lambda chi append_index variant
      hopen hh1 hs hlam hchi
  obtain ⟨out_x1, hx1, cr_x1, ca_x1, er_x1, ea_x1⟩ :=
    AspisRefine.Semantic.SemBFact_evaluate_with_selectors_native
      (mapArray trQM31 openings) (trQM31 h1_z) (trSelectors s) (trQM31 lambda) (trQM31 chi)
      append_index (trCopyVariant variant)
      (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hopen j))
      (canonQM31_tr _ hh1)
      (fun j => by simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.1 j))
      (fun j => by simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.2 j))
      (canonQM31_tr _ hlam) (canonQM31_tr _ hchi)
  have hopen_fn : (fun j : Fin 16 => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (mapArray trQM31 openings) j)) =
      (fun j : Fin 16 => PVQM31.absQM31 (openings.val[j.val]'(by rw [openings.property]; exact j.isLt))) := by
    funext j
    simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]
  have hres_eq : trQM31 out_pa.residual = out_x1.residual := by
    apply trQM31_eq_of_abs _ _ cr_pa cr_x1
    rw [er_pa, er_x1, hopen_fn, absQM31_tr, absQM31_tr, absQM31_tr]
  have hact_eq : trQM31 out_pa.active = out_x1.active := by
    apply trQM31_eq_of_abs _ _ ca_pa ca_x1
    rw [ea_pa, ea_x1]
  have hout_eq : trCopyResult out_pa = out_x1 := by
    cases out_x1
    simp only [trCopyResult] at *
    congr 1
  rw [← hout_eq] at hx1
  exact ⟨out_pa, hpa, hx1, cr_pa, ca_pa⟩

end CopyBridge

#print axioms CopyBridge.pa_evaluate_with_selectors_refines
#print axioms CopyBridge.pa_evaluate_with_selectors_eq_x1

end CpVerif
