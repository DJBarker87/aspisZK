import nkwallet.join.ProverBaseNK
import Priv3.P6.Free

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open AspisV2Prover.aspis_core.field AspisV2ProverPin8.aspis_core.field
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK
open V2.ZK.Hybrid.Lazy.PrivateDraws
noncomputable section

/-! ## Trace free-cell map and `TRACE-NOISE` M31 draw refinement

1. Proves that the Aeneas-emitted `is_free_base_cell_24` matches `V2.ZK.V2.ZK3.Concrete.width`
   (`P6/Free.lean`, post-Pass-15 trailing-column repair) across all `1,023 × 27` noise-loop
   cells (`row < 1023`), and returns `true` on all 27 cells of the deterministic balancing
   row `row = 1023 = TRACE_ROWS_24 - 1` (which `apply_hiding_noise_24` excludes from the
   `0..1023` random-noise loop and overwrites with `-inactive_sum`).
2. Proves that `apply_hiding_noise_24.draw_loop0_loop0` extracts the first low 31-bit
   little-endian word `< p` from a 32-byte block, matching `P6.Words.first` and `P6.Words.low`.
3. Proves that `apply_hiding_noise_24.draw` hashes
   `"UNPROVED:V2:F5W24:TRACE-NOISE" ++ octets (value seed) ++ le64 counter` (69 bytes),
   agrees identically with `P6.Words.baseWord` whenever at least one of the first two
   blocks contains a word `< p`, and explicitly characterizes the A2 departure on the
   `2^(-496)` double-rejection event where `baseWord = none`.
-/

/-! ### Part A: `is_free_base_cell_24` matches `P6/Free.lean` -/

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 1024) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (1024 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem base_cols_24_val : BASE_COLS_24 = Result.ok 27#usize := by
  unfold BASE_COLS_24 STATE_COLS_24 AUX_COLS_24
  change UScalar.tryMk .Usize ((24#usize).val + (3#usize).val) = Result.ok 27#usize
  have hlt : (24#usize).val + (3#usize).val < 2 ^ UScalarTy.Usize.numBits := by
    have h := usize_lt_pow 27 (by omega)
    change 24 + 3 < _; exact h
  have hle : (24#usize).val + (3#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max]; omega
  have hcb : UScalar.check_bounds .Usize ((24#usize).val + (3#usize).val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  rfl

private theorem b63_free_val (k : ℕ) (hk : k < 15) :
    ∃ v, Array.index_usize is_free_base_cell_24.B63_FREE
        (UScalar.ofNatCore k (usize_lt_pow k (by omega))) = Result.ok v ∧
      v.val = 27 - V2.ZK3.Concrete.width 63 k := by
  interval_cases k <;>
    refine ⟨_, by unfold is_free_base_cell_24.B63_FREE; rfl, by decide⟩

private theorem uscalar_and_val {ty : UScalarTy} (x y : UScalar ty) :
    (x &&& y).val = x.val &&& y.val := by
  change (x.bv &&& y.bv).toNat = x.bv.toNat &&& y.bv.toNat
  exact BitVec.toNat_and x.bv y.bv

private theorem is_free_nat (r c : ℕ) (hr : r < 1023) (hc : c < 27) :
    let ru : Usize := UScalar.ofNatCore r (usize_lt_pow r (by omega))
    let cu : Usize := UScalar.ofNatCore c (usize_lt_pow c (by omega))
    is_free_base_cell_24 ru cu =
      Result.ok (decide (27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ c)) := by
  intro ru cu
  have hcu_val : cu.val = c := rfl
  have hshr : (Usize.wrapping_shr ru 4#u32).val = r / 16 := by
    have hnb : (4 : ℕ) < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    change (ru.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = r / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hand : (ru &&& 15#usize).val = r % 16 := by
    rw [uscalar_and_val]
    exact Nat.and_two_pow_sub_one_eq_mod r 4
  have hrow_ge : ¬ (ru ≥ TRACE_ROWS_24) := by
    unfold TRACE_ROWS_24; change ¬ (1024 ≤ r); omega
  have hcol_ge : ¬ (cu ≥ 27#usize) := by
    change ¬ (27 ≤ c); omega
  unfold is_free_base_cell_24
  simp only [hrow_ge, ↓reduceIte, base_cols_24_val, bind_ok, hcol_ge, bind_lift]
  set blk := Usize.wrapping_shr ru 4#u32
  set loc := ru &&& 15#usize
  have hblk_val : blk.val = r / 16 := hshr
  have hloc_val : loc.val = r % 16 := hand
  have hloc_lt : loc.val < 16 := by omega
  by_cases hcs : cu < STATE_COLS_24
  · have hc24 : c < 24 := by unfold STATE_COLS_24 at hcs; exact hcs
    simp only [hcs, ↓reduceIte]
    by_cases h57 : blk < 57#usize
    · have hb57 : r / 16 < 57 := by change blk.val < 57 at h57; omega
      simp only [h57, ↓reduceIte]
      have hw : V2.ZK3.Concrete.width (r / 16) (r % 16) =
          if r % 16 ≥ 13 then 27 else if 2 ≤ r % 16 ∧ r % 16 < 6 then 0 else 3 := by
        unfold V2.ZK3.Concrete.width V2.ZK3.Concrete.early; simp only [hb57, ↓reduceIte]
      rw [hw]
      change Result.ok (decide (13 ≤ loc.val)) = _
      rw [hloc_val]
      split_ifs <;> simp <;> omega
    · have hb57 : ¬ (r / 16 < 57) := by change ¬ (blk.val < 57) at h57; omega
      simp only [h57, ↓reduceIte]
      by_cases h63 : blk < 63#usize
      · have hb63 : r / 16 < 63 := by change blk.val < 63 at h63; omega
        simp only [h63, ↓reduceIte]
        have hw : V2.ZK3.Concrete.width (r / 16) (r % 16) =
            if (r % 16) % 4 = 1 then 16 else if (r % 16) % 4 = 2 then 7 else 27 := by
          unfold V2.ZK3.Concrete.width V2.ZK3.Concrete.middle; simp only [hb57, hb63, ↓reduceIte]
        rw [hw, hloc_val]
        have hm : r % 16 < 16 := by omega
        interval_cases (r % 16) <;> simp [hcu_val]
      · have hb63 : r / 16 = 63 := by change ¬ (blk.val < 63) at h63; omega
        have hm15 : r % 16 < 15 := by omega
        simp only [h63, ↓reduceIte]
        have hidx : ∃ v, Array.index_usize is_free_base_cell_24.B63_FREE loc = Result.ok v ∧
            v.val = 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) := by
          have hloc_eq : loc = UScalar.ofNatCore (r % 16) (usize_lt_pow (r % 16) (by omega)) :=
            UScalar.val_eq_imp _ _ hloc_val
          rw [hloc_eq, hb63]
          exact b63_free_val (r % 16) hm15
        obtain ⟨v, hv_ok, hv_val⟩ := hidx
        rw [hv_ok, bind_ok]
        congr 1
        change decide (v.val ≤ c) = _
        rw [hv_val]
  · have hc24 : 24 ≤ c := by unfold STATE_COLS_24 at hcs; change ¬ (c < 24) at hcs; omega
    simp only [hcs, ↓reduceIte]
    by_cases h57 : blk < 57#usize
    · have hb57 : r / 16 < 57 := by change blk.val < 57 at h57; omega
      simp only [h57, ↓reduceIte]
      have hw : V2.ZK3.Concrete.width (r / 16) (r % 16) =
          if r % 16 ≥ 13 then 27 else if 2 ≤ r % 16 ∧ r % 16 < 6 then 0 else 3 := by
        unfold V2.ZK3.Concrete.width V2.ZK3.Concrete.early; simp only [hb57, ↓reduceIte]
      rw [hw]
      by_cases hge2 : loc ≥ 2#usize
      · have hr2 : 2 ≤ r % 16 := by change 2 ≤ loc.val at hge2; omega
        simp only [hge2, ↓reduceIte, bind_ok]
        congr 1
        change (!decide (loc.val ≤ 5)) = _
        rw [hloc_val]
        split_ifs <;> simp <;> omega
      · have hr2 : r % 16 < 2 := by change ¬ (2 ≤ loc.val) at hge2; omega
        simp only [hge2, ↓reduceIte, bind_ok]
        congr 1
        split_ifs <;> simp <;> omega
    · have hb57 : ¬ (r / 16 < 57) := by change ¬ (blk.val < 57) at h57; omega
      simp only [h57, ↓reduceIte, bind_ok]
      congr 1
      have hw : 3 ≤ V2.ZK3.Concrete.width (r / 16) (r % 16) := by
        unfold V2.ZK3.Concrete.width V2.ZK3.Concrete.middle V2.ZK3.Concrete.last
        simp only [hb57, ↓reduceIte]
        by_cases h63 : r / 16 < 63
        · simp only [h63, ↓reduceIte]; split_ifs <;> omega
        · simp only [h63, ↓reduceIte]
          have hm15 : r % 16 < 15 := by omega
          split_ifs <;> omega
      simp; omega

/-- Headline refinement for `is_free_base_cell_24` across all `1,023 × 27 = 27,621` noise-loop
cells (`row < 1023`): the Aeneas-emitted Rust predicate agrees identically with `P6/Free.lean`'s
trailing-column map (`27 - width ≤ c`), identifying the exact `8,250` free cells. -/
theorem is_free_base_cell_24_refines (row col : Usize)
    (hr : row.val < 1023) (hc : col.val < 27) :
    is_free_base_cell_24 row col =
      Result.ok (decide (27 - V2.ZK3.Concrete.width (row.val / 16) (row.val % 16) ≤ col.val)) := by
  have h := is_free_nat row.val col.val hr hc
  have hreq : row = UScalar.ofNatCore row.val (usize_lt_pow row.val (by omega)) :=
    UScalar.val_eq_imp _ _ rfl
  have hceq : col = UScalar.ofNatCore col.val (usize_lt_pow col.val (by omega)) :=
    UScalar.val_eq_imp _ _ rfl
  rw [hreq, hceq]
  exact h

/-- Balancing-row characterization for `is_free_base_cell_24`: on row `1023 = TRACE_ROWS_24 - 1`,
all 27 columns are marked free (`B63_FREE[15] = 0`, aux not blocked). In `apply_hiding_noise_24`,
the random-noise loop runs over `0..1023` (excluding row 1023), and row 1023 is then set to
`-inactive_sum` per column, matching `P6/Free.lean` (`last 15 = 0`). -/
theorem is_free_base_cell_24_balance_row (col : Usize) (hc : col.val < 27) :
    is_free_base_cell_24 1023#usize col = Result.ok true := by
  have hrow_ge : ¬ (1023#usize ≥ TRACE_ROWS_24) := by
    unfold TRACE_ROWS_24; change ¬ (1024 ≤ 1023); omega
  have hcol_ge : ¬ (col ≥ 27#usize) := by
    change ¬ (27 ≤ col.val); omega
  have hshr : Usize.wrapping_shr 1023#usize 4#u32 = 63#usize := by
    apply UScalar.val_eq_imp
    have hnb : (4 : ℕ) < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    change ((1023#usize).bv >>> (4 % UScalarTy.Usize.numBits)).toNat = 63
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hand : (1023#usize &&& 15#usize) = 15#usize := by
    apply UScalar.val_eq_imp
    rw [uscalar_and_val]; rfl
  unfold is_free_base_cell_24
  simp only [hrow_ge, ↓reduceIte, base_cols_24_val, bind_ok, hcol_ge, bind_lift, hshr, hand]
  by_cases hcs : col < STATE_COLS_24
  · simp only [hcs, ↓reduceIte]
    have h57 : ¬ (63#usize < 57#usize) := by decide
    have h63 : ¬ (63#usize < 63#usize) := by decide
    have hidx : Array.index_usize is_free_base_cell_24.B63_FREE 15#usize = Result.ok 0#usize := by
      unfold is_free_base_cell_24.B63_FREE; rfl
    simp only [h57, h63, ↓reduceIte, hidx, bind_ok]
    congr 1
  · simp only [hcs, ↓reduceIte]
    have h57 : ¬ (63#usize < 57#usize) := by decide
    simp only [h57, ↓reduceIte, bind_ok]
    rfl

/-! ### Part B: `TRACE-NOISE` block scan and two-block agreement (Assumption A2) -/

/-- The 8 low 31-bit words of a 32-byte block, matching `P6.Words.low`. -/
def blockLowWords (b : Block) : Fin 8 → Fin (2^31) :=
  fun j => ⟨Payload.word (bytes b.val) (4 * j.val) % 2^31, Nat.mod_lt _ (by decide)⟩

/-- Exact 69-byte `TRACE-NOISE` hash input, matching `P9.Expanders.blockKey`. -/
def traceNoiseDomain : Bytes := "UNPROVED:V2:F5W24:TRACE-NOISE".toUTF8.data.toList

def traceNoiseKey (seed : Block) (counter : ℕ) : Bytes :=
  traceNoiseDomain ++ octets (value seed) ++ le64 counter

private theorem u32_and_p (x : U32) : (x &&& 2147483647#u32).val = x.val % 2^31 := by
  rw [uscalar_and_val]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 31

private theorem draw_word_eq (x : Fin (2^31)) :
    V2.ZK.draw baseEquiv x =
      if x.val < p then some (x.val : M) else none := by
  unfold V2.ZK.draw
  have hlim : 2^31 - 2^31 % p = p := by decide
  rw [hlim]
  split_ifs with h
  · exact congrArg some (ZMod.val_injective p (by
      simp only [baseEquiv, Nat.mod_eq_of_lt h, ZMod.val_natCast]
      rfl))
  · rfl

private theorem scan_loop_refines (b : Block) :
    ∀ (k : ℕ) (i : Usize) (_ : i.val + k = 8) (w : U32) (_ : w.val ≤ p),
    ∃ r : U32,
      apply_hiding_noise_24.draw_loop0_loop0 b i w = Result.ok r ∧
      r.val ≤ p ∧
      (w.val < p → r = w) ∧
      (w.val = p →
        let tail : Fin k → Fin (2^31) := fun j => blockLowWords b ⟨i.val + j.val, by omega⟩
        (r.val < p ↔ (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) k tail).isSome) ∧
        (∀ _ : r.val < p,
          V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) k tail = some (absM31 r))) := by
  intro k
  induction k with
  | zero =>
    intro i hi w hw
    have h8 : (8#usize).val = 8 := rfl
    have hieq : i = 8#usize := UScalar.val_eq_imp _ _ (by omega)
    subst hieq
    refine ⟨w, ?_, hw, fun _ => rfl, ?_⟩
    · unfold apply_hiding_noise_24.draw_loop0_loop0
      rw [loop]
      simp [apply_hiding_noise_24.draw_loop0_loop0.body]
    · intro hwp
      simp only [V2.ZK.Hybrid.Lazy.PrivateDraws.first, Option.isSome_none, Bool.false_eq_true, iff_false]
      exact ⟨by omega, fun hlt => by omega⟩
  | succ k ih =>
    intro i hi w hw
    have hilt : i.val < 8 := by omega
    by_cases hwp : w = aspis_core.field.P
    · have hwval : w.val = p := by rw [hwp, emitted_P_val]
      have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        have hmax : (32 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow 32 (by omega)
        exact Nat.mod_eq_of_lt (by change 4 * i.val < _; omega)
      have h4i4 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 4#usize).val = 4 * i.val + 4 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
        have hmax : (36 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow 36 (by omega)
        exact Nat.mod_eq_of_lt (by change 4 * i.val + 4 < _; omega)
      let lo := Usize.wrapping_mul 4#usize i
      let hi' := Usize.wrapping_add lo 4#usize
      have hlo_val : lo.val = 4 * i.val := h4i
      have hhi_val : hi'.val = 4 * i.val + 4 := h4i4
      have h32 : (32#usize).val = 32 := rfl
      have h4 : (4#usize).val = 4 := rfl
      obtain ⟨a, ha_ok, ha_val⟩ := slice_range_try_from (m := 4#usize) b lo hi'
        (by omega) (by omega) (by omega)
      have ha_word : (core.num.U32.from_le_bytes a).val = Payload.word (bytes b.val) (4 * i.val) := by
        rw [codec_u32_from_le_bytes, ha_val, hlo_val, h4]
        have hba : bytes ((b.val.drop (4 * i.val)).take 4) = ((bytes b.val).drop (4 * i.val)).take 4 := by
          simp [bytes, List.map_take, List.map_drop]
        rw [hba]
        unfold Payload.word
        simp only [List.getElem?_take_of_lt (show 0 < 4 by omega),
          List.getElem?_take_of_lt (show 1 < 4 by omega),
          List.getElem?_take_of_lt (show 2 < 4 by omega),
          List.getElem?_take_of_lt (show 3 < 4 by omega),
          List.getElem?_drop, Nat.add_zero]
      let w1 : U32 := (core.num.U32.from_le_bytes a) &&& 2147483647#u32
      have hw1_val : w1.val = (blockLowWords b ⟨i.val, hilt⟩).val := by
        change ((core.num.U32.from_le_bytes a) &&& 2147483647#u32).val = _
        rw [u32_and_p, ha_word]; rfl
      have hw1_le : w1.val ≤ p := by
        rw [hw1_val]; have := (blockLowWords b ⟨i.val, hilt⟩).isLt
        simp only [p, Nat.reducePow, Nat.reduceSub]; omega
      let i1 := Usize.wrapping_add i 1#usize
      have hi1_val : i1.val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1 : (1#usize).val = 1 := rfl
        have hmax : (16 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow 16 (by omega)
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨r, hr_run, hr_le, hr_lt, hr_eq⟩ := ih i1 (by omega) w1 hw1_le
      have hbody : apply_hiding_noise_24.draw_loop0_loop0.body b i w =
          Result.ok (.cont (i1, w1)) := by
        unfold apply_hiding_noise_24.draw_loop0_loop0.body
        simp only [show i < 8#usize from hilt, ↓reduceIte, hwp, bind_lift]
        have h1 : (do
            let s ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
            let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
            let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) =
          (do
            let a ← (do
              let s ← core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
              let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
              core.result.Result.unwrap core.fmt.DebugTryFromSliceError r)
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) := by
          simp; rfl
        change (do
            let s ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
            let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
            let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) = _
        rw [h1, ha_ok, bind_ok]
      refine ⟨r, ?_, hr_le, fun h => by omega, fun _ => ?_⟩
      · unfold apply_hiding_noise_24.draw_loop0_loop0
        rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hr_run
      · dsimp only
        rw [V2.ZK.Hybrid.Lazy.PrivateDraws.first]
        have hhead : blockLowWords b ⟨i.val + (0 : Fin (k + 1)).val, by omega⟩ =
            blockLowWords b ⟨i.val, hilt⟩ := rfl
        have htail : Fin.tail (fun j : Fin (k + 1) => blockLowWords b ⟨i.val + j.val, by omega⟩) =
            (fun j : Fin k => blockLowWords b ⟨i1.val + j.val, by omega⟩) := by
          funext j; dsimp only [Fin.tail]; congr 1; apply Fin.ext; simp only [Fin.val_succ, hi1_val]; omega
        rw [hhead, htail, draw_word_eq]
        by_cases hw1lt : w1.val < p
        · have hblt : (blockLowWords b ⟨i.val, hilt⟩).val < p := by rwa [← hw1_val]
          have hreq := hr_lt hw1lt
          subst hreq
          simp only [hblt, ↓reduceIte, Option.isSome_some, hw1lt]
          refine ⟨trivial, fun _ => ?_⟩
          congr 1; unfold absM31; rw [hw1_val]
        · have hw1p : w1.val = p := by omega
          have hblt : ¬ (blockLowWords b ⟨i.val, hilt⟩).val < p := by rw [← hw1_val]; omega
          simp only [hblt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
          exact hr_eq hw1p
    · have hwlt : w.val < p := by
        have hne : w.val ≠ p := fun h => hwp (UScalar.val_eq_imp w aspis_core.field.P (by rw [emitted_P_val]; exact h))
        omega
      refine ⟨w, ?_, hw, fun _ => rfl, fun h => by omega⟩
      unfold apply_hiding_noise_24.draw_loop0_loop0
      rw [loop]
      simp [apply_hiding_noise_24.draw_loop0_loop0.body, show i < 8#usize from hilt, hwp]

private theorem traceNoiseDomain_eq :
    bytes (Array.make 29#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
      50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
      65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]).val = traceNoiseDomain := by
  unfold traceNoiseDomain; decide

private theorem draw_body_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (counter : U64) :
    let b := O (traceNoiseKey seed counter.val)
    let counter1 := U64.wrapping_add counter 1#u64
    ∃ w : U32,
      apply_hiding_noise_24.draw_loop0.body inst hash seed counter =
        Result.ok (if w < aspis_core.field.P then .done (counter1, w) else .cont counter1) ∧
      w.val ≤ p ∧
      (w.val < p ↔ (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b)).isSome) ∧
      (∀ _ : w.val < p,
        V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b) = some (absM31 w)) := by
  dsimp only
  let b := O (traceNoiseKey seed counter.val)
  have hkey : keyBytes (Array.to_slice (Array.make 3#usize [
      Array.to_slice (Array.make 29#usize [
        85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
        50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
        65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]),
      Array.to_slice seed,
      Array.to_slice (core.num.U64.to_le_bytes counter)])) = traceNoiseKey seed counter.val := by
    rw [key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
      traceNoiseDomain_eq, u64_word_bytes]
    unfold traceNoiseKey
    rw [octets_value]
  obtain ⟨w, hw_run, hw_le, _, hw_eq⟩ := scan_loop_refines b 8 0#usize rfl aspis_core.field.P
    (by rw [emitted_P_val])
  obtain ⟨hw_iff, hw_some⟩ := hw_eq emitted_P_val
  refine ⟨w, ?_, hw_le, ?_, ?_⟩
  · unfold apply_hiding_noise_24.draw_loop0.body
    simp only [bind_lift, hO.1, hkey, bind_ok]
    dsimp only [b] at hw_run
    rw [hw_run, bind_ok]
    split_ifs <;> rfl
  · simpa using hw_iff
  · intro hlt; simpa using hw_some hlt

private theorem first_append_8 (f : Fin (2^31) → Option M) (x : Fin 16 → Fin (2^31)) :
    V2.ZK.Hybrid.Lazy.PrivateDraws.first f 16 x =
      if (V2.ZK.Hybrid.Lazy.PrivateDraws.first f 8 (fun j : Fin 8 => x ⟨j.val, by omega⟩)).isSome
      then V2.ZK.Hybrid.Lazy.PrivateDraws.first f 8 (fun j : Fin 8 => x ⟨j.val, by omega⟩)
      else V2.ZK.Hybrid.Lazy.PrivateDraws.first f 8 (fun j : Fin 8 => x ⟨8 + j.val, by omega⟩) := by
  have aux : ∀ (m : ℕ) (y : Fin (m + 8) → Fin (2^31)),
      V2.ZK.Hybrid.Lazy.PrivateDraws.first f (m + 8) y =
        if (V2.ZK.Hybrid.Lazy.PrivateDraws.first f m (fun j : Fin m => y ⟨j.val, by omega⟩)).isSome
        then V2.ZK.Hybrid.Lazy.PrivateDraws.first f m (fun j : Fin m => y ⟨j.val, by omega⟩)
        else V2.ZK.Hybrid.Lazy.PrivateDraws.first f 8 (fun j : Fin 8 => y ⟨m + j.val, by omega⟩) := by
    intro m
    induction m with
    | zero => intro y; simp [V2.ZK.Hybrid.Lazy.PrivateDraws.first]
    | succ m ih =>
      intro y
      have hrhs : V2.ZK.Hybrid.Lazy.PrivateDraws.first f (m + 1) (fun j : Fin (m + 1) => y ⟨j.val, by omega⟩) =
          if (f (y 0)).isSome then f (y 0)
          else V2.ZK.Hybrid.Lazy.PrivateDraws.first f m (fun j : Fin m => Fin.tail y ⟨j.val, by omega⟩) := rfl
      have hlhs : V2.ZK.Hybrid.Lazy.PrivateDraws.first f (m + 1 + 8) y =
          if (f (y 0)).isSome then f (y 0)
          else V2.ZK.Hybrid.Lazy.PrivateDraws.first f (m + 8) (Fin.tail y) := rfl
      rw [hlhs, hrhs]
      by_cases hs : (f (y 0)).isSome
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [ih (Fin.tail y)]
        have htail8 : (fun j : Fin 8 => Fin.tail y ⟨m + j.val, by omega⟩) =
            (fun j : Fin 8 => y ⟨m + 1 + j.val, by omega⟩) := by
          funext j; dsimp only [Fin.tail]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [htail8]
  exact aux 8 x

private theorem limbs32_val (b : Block) (j : Fin 8) :
    ((limbs32 (value b)) j).val = Payload.word (bytes b.val) (4 * j.val) := by
  have h : (value b).val = ∑ i : Fin 8, (Payload.word (bytes b.val) (4 * i.val)) * (2^32) ^ i.val := by
    have hv : (value b).val = ∑ i : Fin 32, ((bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
      simp only [value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
    rw [hv]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Payload.word, add_zero]
    ring
  have hlt (i : Fin 8) : Payload.word (bytes b.val) (4 * i.val) < 2^32 := by
    unfold Payload.word
    have h0 := UInt8.toNat_lt ((bytes b.val)[4 * i.val]?.getD 0)
    have h1 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 1]?.getD 0)
    have h2 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 2]?.getD 0)
    have h3 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 3]?.getD 0)
    omega
  let v : Fin 8 → Fin (2^32) := fun i => ⟨Payload.word (bytes b.val) (4 * i.val), hlt i⟩
  have heq : (finFunctionFinEquiv (m := 2^32) (n := 8) v : Digest) = value b := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    exact h.symm
  have hsymm : limbs32 (value b) = v := by
    unfold limbs32
    rw [← heq]
    exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2^32) (n := 8)) v
  rw [hsymm]

private theorem unpack_pair_eq (b0 b1 : Block) :
    let pair : Pair := fun i => if i = 0 then value b0 else value b1
    (∀ j : Fin 8, (unpack pair).1 ⟨j.val, by omega⟩ = blockLowWords b0 j) ∧
    (∀ j : Fin 8, (unpack pair).1 ⟨8 + j.val, by omega⟩ = blockLowWords b1 j) := by
  intro pair
  constructor
  · intro j
    apply Fin.ext
    have h := V2.ZK.Hybrid.Lazy.PrivateDraws.low pair 0 j
    have hidx : finProdFinEquiv (m := 2) (n := 8) (0, j) = ⟨j.val, by omega⟩ := by
      apply Fin.ext; simp [finProdFinEquiv]
    rw [hidx] at h
    rw [h]
    change ((limbs32 (value b0)) j).val % 2^31 = _
    rw [limbs32_val b0 j]; rfl
  · intro j
    apply Fin.ext
    have h := V2.ZK.Hybrid.Lazy.PrivateDraws.low pair 1 j
    have hidx : finProdFinEquiv (m := 2) (n := 8) (1, j) = ⟨8 + j.val, by omega⟩ := by
      apply Fin.ext; simp [finProdFinEquiv]; omega
    rw [hidx] at h
    rw [h]
    change ((limbs32 (value b1)) j).val % 2^31 = _
    rw [limbs32_val b1 j]; rfl

/-- Headline A2 theorem for `apply_hiding_noise_24.draw`: whenever at least one of the 16
low-31-bit words in the first two `TRACE-NOISE` blocks is `< p` (i.e. `baseWord pair = some m`),
the Aeneas-emitted Rust draw terminates in 1 or 2 blocks and returns that exact `M31` element. -/
theorem trace_noise_draw_matches_baseWord {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (counter : U64) (hc : counter.val + 2 < 2^64) (m : M) :
    let b0 := O (traceNoiseKey seed counter.val)
    let b1 := O (traceNoiseKey seed (counter.val + 1))
    let pair : Pair := fun i => if i = 0 then value b0 else value b1
    baseWord pair = some m →
    ∃ (w : M31) (c' : U64),
      apply_hiding_noise_24.draw inst hash seed counter = Result.ok (w, c') ∧
      CanonM31 w ∧ absM31 w = m ∧
      (c'.val = counter.val + 1 ∨ c'.val = counter.val + 2) := by
  dsimp only
  intro hbw
  let b0 := O (traceNoiseKey seed counter.val)
  let b1 := O (traceNoiseKey seed (counter.val + 1))
  let pair : Pair := fun i => if i = 0 then value b0 else value b1
  let c1 := U64.wrapping_add counter 1#u64
  have hc1_val : c1.val = counter.val + 1 := by
    rw [U64.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (by change counter.val + 1 < 2^64; omega)
  let c2 := U64.wrapping_add c1 1#u64
  have hc2_val : c2.val = counter.val + 2 := by
    rw [U64.wrapping_add_val_eq, UScalar.size_def, hc1_val]
    exact Nat.mod_eq_of_lt (by change counter.val + 1 + 1 < 2^64; omega)
  obtain ⟨u0, u1⟩ := unpack_pair_eq b0 b1
  have hbw_split : baseWord pair =
      if (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome
      then V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)
      else V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b1) := by
    unfold baseWord
    rw [first_append_8]
    have e0 : (fun j : Fin 8 => (unpack pair).1 ⟨j.val, by omega⟩) = blockLowWords b0 := funext u0
    have e1 : (fun j : Fin 8 => (unpack pair).1 ⟨8 + j.val, by omega⟩) = blockLowWords b1 := funext u1
    rw [e0, e1]
  rw [hbw_split] at hbw
  obtain ⟨w0, hb0, hw0_le, hw0_iff, hw0_some⟩ := draw_body_refines inst hash O hO seed counter
  by_cases h0 : w0.val < p
  · have hlt0 : w0 < aspis_core.field.P := by change w0.val < aspis_core.field.P.val; rw [emitted_P_val]; exact h0
    have hs0 : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome = true :=
      hw0_iff.mp h0
    simp only [hs0, ↓reduceIte] at hbw
    rw [hw0_some h0] at hbw
    refine ⟨w0, c1, ?_, h0, Option.some.inj hbw, Or.inl hc1_val⟩
    unfold apply_hiding_noise_24.draw apply_hiding_noise_24.draw_loop0
    rw [loop, hb0]
    simp only [hlt0, ↓reduceIte, bind_ok]; rfl
  · have hlt0 : ¬ (w0 < aspis_core.field.P) := by
      change ¬ (w0.val < aspis_core.field.P.val); rw [emitted_P_val]; exact h0
    have hs0 : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome = false :=
      Bool.eq_false_iff.mpr (mt hw0_iff.mpr h0)
    simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hbw
    obtain ⟨w1, hb1, hw1_le, hw1_iff, hw1_some⟩ := draw_body_refines inst hash O hO seed c1
    rw [hc1_val] at hw1_iff hw1_some
    have hs1 : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b1)).isSome = true := by
      rw [hbw]; rfl
    have h1 : w1.val < p := hw1_iff.mpr hs1
    have hlt1 : w1 < aspis_core.field.P := by change w1.val < aspis_core.field.P.val; rw [emitted_P_val]; exact h1
    rw [hw1_some h1] at hbw
    refine ⟨w1, c2, ?_, h1, Option.some.inj hbw, Or.inr hc2_val⟩
    unfold apply_hiding_noise_24.draw apply_hiding_noise_24.draw_loop0
    rw [loop, hb0]
    simp only [hlt0, ↓reduceIte, bind_ok]
    rw [loop, hb1]
    simp only [hlt1, ↓reduceIte, bind_ok]; rfl

/-- Exact A2 departure theorem: when all 16 low-31-bit words of the first two blocks equal `p`
(`baseWord pair = none`, probability `2^(-496)` under uniform blocks), the model returns `none`
(`failedSeed`) whereas the prover advances to `counter + 2` and continues `draw_loop0`. -/
theorem trace_noise_draw_double_reject_continues {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (counter : U64) (hc : counter.val + 2 < 2^64) :
    let b0 := O (traceNoiseKey seed counter.val)
    let b1 := O (traceNoiseKey seed (counter.val + 1))
    let pair : Pair := fun i => if i = 0 then value b0 else value b1
    baseWord pair = none →
    apply_hiding_noise_24.draw_loop0 inst hash seed counter =
      apply_hiding_noise_24.draw_loop0 inst hash seed
        (U64.wrapping_add (U64.wrapping_add counter 1#u64) 1#u64) := by
  dsimp only
  intro hbw
  let b0 := O (traceNoiseKey seed counter.val)
  let b1 := O (traceNoiseKey seed (counter.val + 1))
  let pair : Pair := fun i => if i = 0 then value b0 else value b1
  let c1 := U64.wrapping_add counter 1#u64
  have hc1_val : c1.val = counter.val + 1 := by
    rw [U64.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (by change counter.val + 1 < 2^64; omega)
  obtain ⟨u0, u1⟩ := unpack_pair_eq b0 b1
  have hbw_split : baseWord pair =
      if (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome
      then V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)
      else V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b1) := by
    unfold baseWord
    rw [first_append_8]
    have e0 : (fun j : Fin 8 => (unpack pair).1 ⟨j.val, by omega⟩) = blockLowWords b0 := funext u0
    have e1 : (fun j : Fin 8 => (unpack pair).1 ⟨8 + j.val, by omega⟩) = blockLowWords b1 := funext u1
    rw [e0, e1]
  rw [hbw_split] at hbw
  have hnone0 : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome = false := by
    by_contra h
    have ht : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b0)).isSome = true :=
      Bool.eq_true_of_not_eq_false h
    simp only [ht, ↓reduceIte] at hbw
    simp [hbw] at ht
  simp only [hnone0, Bool.false_eq_true, ↓reduceIte] at hbw
  have hnone1 : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (blockLowWords b1)).isSome = false := by
    rw [hbw]; rfl
  obtain ⟨w0, hb0, _, hw0_iff, _⟩ := draw_body_refines inst hash O hO seed counter
  obtain ⟨w1, hb1, _, hw1_iff, _⟩ := draw_body_refines inst hash O hO seed c1
  rw [hc1_val] at hw1_iff
  have hlt0 : ¬ (w0 < aspis_core.field.P) := by
    change ¬ (w0.val < aspis_core.field.P.val); rw [emitted_P_val]
    intro h; have h1 := hw0_iff.mp h
    dsimp only [b0] at hnone0; rw [hnone0] at h1; exact Bool.false_ne_true h1
  have hlt1 : ¬ (w1 < aspis_core.field.P) := by
    change ¬ (w1.val < aspis_core.field.P.val); rw [emitted_P_val]
    intro h; have h1 := hw1_iff.mp h
    dsimp only [b1] at hnone1; rw [hnone1] at h1; exact Bool.false_ne_true h1
  unfold apply_hiding_noise_24.draw_loop0
  conv_lhs => rw [loop]
  rw [hb0]
  simp only [hlt0, ↓reduceIte, bind_ok]
  conv_lhs => rw [loop]
  rw [hb1]
  simp only [hlt1, ↓reduceIte, bind_ok]; rfl

#print axioms is_free_base_cell_24_refines
#print axioms is_free_base_cell_24_balance_row
#print axioms trace_noise_draw_matches_baseWord
#print axioms trace_noise_draw_double_reject_continues

end
end V2.ProverRefine2.NK
