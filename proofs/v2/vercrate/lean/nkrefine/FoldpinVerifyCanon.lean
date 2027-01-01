import nkrefine.FoldpinStatement
import nkrefine.FoldpinLaneVals
import nkrefine.Pin9VerifierLoops
import nkrefine.Pin9VerifierScan
import nkrefine.VerifierLeafNK

/-!
# V2-FOLDPIN Verifier Helper Equalities (`FoldpinVerifyHelpers`)

Proves canonical-input equalities (between `AspisV2Pin8` with FOLDPIN A+B+C and
V2-PIN-7 `AspisV2`) and canonical-output preservation for the remaining verifier
helpers unfolded in `ExplicitVerifierNK`:

1. Byte-word canonicality from `scan_words_canonical` / `canonical_scan_f5`,
   plus canonical outputs of `ordinary_sample_f`, `gamma_sample_f`,
   `Quintic.from_le_bytes`, `Decic.from_le_bytes`, `TranscriptF5.{scalar_f,
   scalar_g, sample_affine_g}`, `decode_f_slice`, `Quintic.mul`, and
   `terminal_f5w24`.
2. `wide_round_f5`, `read_row`, `read_rows` (unconditional equality + canonical
   outputs).
3. `circle_point_from_param_f`, `sample_ood_f_simul` (unconditional equality +
   canonical `QuinticCirclePoint` outputs).
4. `batch_parts_and_horner_g_commuted`, `projected_f5`, `joint_base_g`.
5. `line_sums_half_g`, `cubic_g`, `finish_relation_round_g`, `final_rounds_g`,
   `equality_tables_f5`, `final_message_at_g`, `query_weight_mle_pairs_f5`.
-/

namespace V2.NKRefine.FoldpinVerifyCanon

open Aeneas Aeneas.Std
open V2.NKRefine.Pin9VerifierArith
open V2.NKRefine.FoldpinWeights
open V2.NKRefine.FoldpinStatement
open V2.NKRefine.VerifierLeaf

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Q := AspisV2.aspis_core.field.quintic.Quintic
abbrev D := AspisV2.aspis_core.field.decic.Decic
abbrev M31 := AspisV2.aspis_core.field.M31
abbrev Prep := AspisV2.aspis_core.field.quintic.Prepared
abbrev QCP := AspisV2.aspis_core.field.quintic.QuinticCirclePoint
abbrev DD := AspisV2.aspis_core.field.quintic.DenseDot

/-! ## Section 1: Word-level canonicality, byte parsers, and samplers -/

/-- Every aligned 4-byte little-endian word in `s` is `< P = 2^31 - 1`. -/
def WordsCanon (s : Slice Std.U8) : Prop :=
  ∀ j, 4 * j + 3 < s.val.length →
    ∀ b0 b1 b2 b3,
      s.val[4 * j]? = some b0 → s.val[4 * j + 1]? = some b1 →
      s.val[4 * j + 2]? = some b2 → s.val[4 * j + 3]? = some b3 →
      (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647

private theorem result_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

private theorem lift_step_inv {α β : Type} (e : α) (f : α → Result β) (y : β)
    (h : (Aeneas.Std.lift e >>= f) = Result.ok y) :
    ∃ x, x = e ∧ f x = Result.ok y :=
  ⟨e, rfl, by simpa only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok] using h⟩

theorem wordsCanon_subslice {s sub : Slice Std.U8} {a b : Usize}
    (hs : WordsCanon s) (ha : a.val % 4 = 0)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } = Result.ok sub) :
    WordsCanon sub := by
  intro j hj b0 b1 b2 b3 h0 h1 h2 h3
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.subslice] at hsub
  split_ifs at hsub with hle
  · simp only [Result.ok.injEq] at hsub
    have hval : sub.val = (s.val.drop a.val).take (b.val - a.val) := by
      rw [← hsub, Slice.from_val]; simp [List.slice]
    have hle' : a.val ≤ b.val ∧ b.val ≤ s.val.length := by
      simpa [Slice.length] using hle
    have hlen : sub.val.length = b.val - a.val := by
      rw [hval, List.length_take, List.length_drop]; omega
    have hget : ∀ k < sub.val.length, sub.val[k]? = s.val[a.val + k]? := by
      intro k hk
      rw [hval, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [hget (4 * j) (by omega)] at h0
    rw [hget (4 * j + 1) (by omega)] at h1
    rw [hget (4 * j + 2) (by omega)] at h2
    rw [hget (4 * j + 3) (by omega)] at h3
    have h4 : a.val + 4 * j = 4 * (a.val / 4 + j) := by omega
    have h41 : a.val + (4 * j + 1) = 4 * (a.val / 4 + j) + 1 := by omega
    have h42 : a.val + (4 * j + 2) = 4 * (a.val / 4 + j) + 2 := by omega
    have h43 : a.val + (4 * j + 3) = 4 * (a.val / 4 + j) + 3 := by omega
    rw [h4] at h0; rw [h41] at h1; rw [h42] at h2; rw [h43] at h3
    exact hs (a.val / 4 + j) (by omega) b0 b1 b2 b3 h0 h1 h2 h3
  · exact absurd hsub (Ne.symm Aeneas.Std.ok_not_vis)

theorem wordsCanon_rangeTo {s sub : Slice Std.U8} {b : Usize}
    (hs : WordsCanon s)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := b } = Result.ok sub) :
    WordsCanon sub := by
  intro j hj b0 b1 b2 b3 h0 h1 h2 h3
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.subslice] at hsub
  split_ifs at hsub with hle
  · simp only [Result.ok.injEq] at hsub
    have hval : sub.val = s.val.take b.val := by
      rw [← hsub, Slice.from_val]; simp [List.slice]
    have hle' : b.val ≤ s.val.length := by simpa [Slice.length] using hle
    have hlen : sub.val.length = b.val := by rw [hval, List.length_take]; omega
    rw [hval, List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3
    exact hs j (by omega) b0 b1 b2 b3 h0 h1 h2 h3
  · exact absurd hsub (Ne.symm Aeneas.Std.ok_not_vis)

private theorem u32_or_add1_high_zero (x : Std.U32)
    (h : ((x ||| core.num.U32.wrapping_add x 1#u32) &&& 2147483648#u32) = 0#u32) :
    x.val < 2147483647 := by
  have hbv := congrArg UScalar.bv h
  have h31 := congrArg (fun b : BitVec 32 => b.getLsbD 31) hbv
  change (((x.bv ||| (x.bv + 1#32)) &&& (2147483648#32 : BitVec 32)).getLsbD 31) =
    (0#32 : BitVec 32).getLsbD 31 at h31
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h31
  have hm31 : (2147483648#32 : BitVec 32).getLsbD 31 = true := by decide
  rw [hm31, Bool.and_true, Bool.or_eq_false_iff] at h31
  have hbit : ∀ (v : BitVec 32), v.getLsbD 31 = false → (v.toNat / 2147483648) % 2 = 0 := by
    intro v hv
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, bne_eq_false_iff_eq] at hv
    exact hv
  have ha := hbit x.bv h31.1
  have hb := hbit (x.bv + 1#32) h31.2
  rw [BitVec.toNat_add] at hb
  change ((x.bv.toNat + 1) % 4294967296 / 2147483648) % 2 = 0 at hb
  have hxlt : x.bv.toNat < 4294967296 := x.bv.isLt
  have hxv : x.val = x.bv.toNat := rfl
  omega

private theorem u32_or_high_zero {a b : Std.U32}
    (h : ((a ||| b) &&& 2147483648#u32) = 0#u32) :
    (a &&& 2147483648#u32) = 0#u32 ∧ (b &&& 2147483648#u32) = 0#u32 := by
  have hbv := congrArg UScalar.bv h
  constructor <;> {
    apply UScalar.val_eq_imp; apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v : BitVec 32 => v.getLsbD i) hbv
    change ((a.bv ||| b.bv) &&& (2147483648#32 : BitVec 32)).getLsbD i = (0#32 : BitVec 32).getLsbD i at hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
    change (_ &&& (2147483648#32 : BitVec 32)).getLsbD i = (0#32 : BitVec 32).getLsbD i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (2147483648#32 : BitVec 32).getLsbD i
    · simp [hm]
    · simp [hm] at hi ⊢
      cases ha : a.bv.getLsbD i <;> cases hb : b.bv.getLsbD i <;> simp [ha, hb] at hi ⊢
  }

private theorem u64_or_highs_zero {a b : Std.U64}
    (h : ((a ||| b) &&& 9223372039002259456#u64) = 0#u64) :
    (a &&& 9223372039002259456#u64) = 0#u64 ∧ (b &&& 9223372039002259456#u64) = 0#u64 := by
  have hbv := congrArg UScalar.bv h
  constructor <;> {
    apply UScalar.val_eq_imp; apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) hbv
    change ((a.bv ||| b.bv) &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i at hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
    change (_ &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (9223372039002259456#64 : BitVec 64).getLsbD i
    · simp [hm]
    · simp [hm] at hi ⊢
      cases ha : a.bv.getLsbD i <;> cases hb : b.bv.getLsbD i <;> simp [ha, hb] at hi ⊢
  }

private theorem u64_word_pair_canon_local (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8)
    (h : let w := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
         ((w ||| core.num.U64.wrapping_add w 4294967297#u64) &&& 9223372039002259456#u64) = 0#u64) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 ∧
    (core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7])).val < 2147483647 := by
  dsimp only at h
  set w := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
  set lo32 := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
  set hi32 := core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7])
  have hw_bv : w.bv = hi32.bv ++ lo32.bv := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have h1 : w.bv[j]'hj = (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv])[j]! := by
      have h' : w.bv = BitVec.cast rfl (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv]) := rfl
      rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j < 8 * 8; omega)]
    rw [h1, BitVec.fromLEBytes_getElem!, BitVec.getElem_append]
    split_ifs with hlt
    · have h2 : lo32.bv[j]'hlt = (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv])[j]! := by
        have h' : lo32.bv = BitVec.cast rfl (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]) := rfl
        rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j < 4 * 8; omega)]
      rw [h2, BitVec.fromLEBytes_getElem!]
      have hd : j / 8 < 4 := by omega
      match hj8 : j / 8, hd with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · have hlt2 : j - 32 < 32 := by omega
      have h2 : hi32.bv[j - 32]'hlt2 = (BitVec.fromLEBytes [b4.bv, b5.bv, b6.bv, b7.bv])[j - 32]! := by
        have h' : hi32.bv = BitVec.cast rfl (BitVec.fromLEBytes [b4.bv, b5.bv, b6.bv, b7.bv]) := rfl
        rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j - 32 < 4 * 8; omega)]
      rw [h2, BitVec.fromLEBytes_getElem!]
      have hm : (j - 32) % 8 = j % 8 := by omega
      rw [hm]
      have hd : j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
      rcases hd with h4 | h5 | h6 | h7
      · rw [h4, show (j - 32) / 8 = 0 by omega]; rfl
      · rw [h5, show (j - 32) / 8 = 1 by omega]; rfl
      · rw [h6, show (j - 32) / 8 = 2 by omega]; rfl
      · rw [h7, show (j - 32) / 8 = 3 by omega]; rfl
  have hlo_lt : lo32.val < 4294967296 := lo32.hBounds
  have hhi_lt : hi32.val < 4294967296 := hi32.hBounds
  have hw_toNat : w.bv.toNat = lo32.val + 4294967296 * hi32.val := by
    rw [hw_bv, BitVec.toNat_append]
    change hi32.val <<< 32 ||| lo32.val = lo32.val + 4294967296 * hi32.val
    rw [Nat.shiftLeft_eq]
    have hdisj : hi32.val * 2 ^ 32 ||| lo32.val = hi32.val * 2 ^ 32 + lo32.val := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      by_cases hi32' : i < 32
      · have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by rw [← Nat.pow_add]; congr 1; omega
        have h2d : 2 ∣ 2 ^ (32 - i) := by
          have : 32 - i = (31 - i) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2d
        have hd1 : hi32.val * 2 ^ 32 / 2 ^ i = hi32.val * (2 * q) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm hi32.val (2 ^ i), Nat.mul_assoc,
            Nat.mul_div_right _ (Nat.two_pow_pos i), hq]
        have hd2 : (hi32.val * 2 ^ 32 + lo32.val) / 2 ^ i = hi32.val * (2 * q) + lo32.val / 2 ^ i := by
          have hmul : hi32.val * 2 ^ 32 = 2 ^ i * (hi32.val * (2 * q)) := by
            rw [hpow, hq, ← Nat.mul_assoc, Nat.mul_comm hi32.val (2 ^ i), Nat.mul_assoc]
          rw [hmul, Nat.mul_add_div (Nat.two_pow_pos i)]
        rw [hd1, hd2]
        have h2q : hi32.val * (2 * q) = 2 * (hi32.val * q) := by rw [← Nat.mul_assoc, Nat.mul_comm hi32.val 2, Nat.mul_assoc]
        have hm1 : hi32.val * (2 * q) % 2 = 0 := by rw [h2q]; omega
        have hm2 : (hi32.val * (2 * q) + lo32.val / 2 ^ i) % 2 = lo32.val / 2 ^ i % 2 := by rw [h2q]; omega
        rw [hm1, hm2]; simp
      · have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add]; congr 1; omega
        have hlo0 : lo32.val / 2 ^ i = 0 := by
          have h32 : lo32.val < 2 ^ 32 := hlo_lt
          exact Nat.div_eq_of_lt (lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
        have hd1 : hi32.val * 2 ^ 32 / 2 ^ i = hi32.val / 2 ^ (i - 32) := by
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi32.val (2 ^ 32), Nat.mul_div_cancel_left hi32.val (n := 2 ^ 32) (by decide)]
        have hd2 : (hi32.val * 2 ^ 32 + lo32.val) / 2 ^ i = hi32.val / 2 ^ (i - 32) := by
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hq : (hi32.val * 4294967296 + lo32.val) / 4294967296 = hi32.val := by
            rw [Nat.mul_comm, @Nat.mul_add_div 4294967296 (by decide) hi32.val lo32.val, Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
          exact congrArg (· / 2 ^ (i - 32)) hq
        rw [hlo0, hd1, hd2]; simp
    rw [hdisj]; omega
  have hbv : ((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64) = 0#64 := congrArg UScalar.bv h
  have hbit31 : (((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64).getLsbD 31) = false := by rw [hbv]; rfl
  have hbit63 : (((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64).getLsbD 63) = false := by rw [hbv]; rfl
  have h31 : w.bv.getLsbD 31 = false ∧ (w.bv + 4294967297#64).getLsbD 31 = false := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit31
    have hm31 : (9223372039002259456#64).getLsbD 31 = true := by decide
    rw [hm31, Bool.and_true, Bool.or_eq_false_iff] at hbit31; exact hbit31
  have h63 : w.bv.getLsbD 63 = false ∧ (w.bv + 4294967297#64).getLsbD 63 = false := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit63
    have hm63 : (9223372039002259456#64).getLsbD 63 = true := by decide
    rw [hm63, Bool.and_true, Bool.or_eq_false_iff] at hbit63; exact hbit63
  have hbit_to_mod : ∀ (bv : BitVec 64) (k : ℕ), k < 64 → bv.getLsbD k = false → (bv.toNat / 2 ^ k) % 2 = 0 := by
    intro bv k hk hb
    rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_comm, Nat.and_one_is_mod, bne_eq_false_iff_eq] at hb
    exact hb
  have h31_a : (w.bv.toNat / 2147483648) % 2 = 0 := hbit_to_mod w.bv 31 (by decide) h31.1
  have h31_b : ((w.bv.toNat + 4294967297) % 18446744073709551616 / 2147483648) % 2 = 0 := by
    have := hbit_to_mod (w.bv + 4294967297#64) 31 (by decide) h31.2
    rw [BitVec.toNat_add] at this; exact this
  have h63_a : (w.bv.toNat / 9223372036854775808) % 2 = 0 := hbit_to_mod w.bv 63 (by decide) h63.1
  have h63_b : ((w.bv.toNat + 4294967297) % 18446744073709551616 / 9223372036854775808) % 2 = 0 := by
    have := hbit_to_mod (w.bv + 4294967297#64) 63 (by decide) h63.2
    rw [BitVec.toNat_add] at this; exact this
  rw [hw_toNat] at h31_a h31_b h63_a h63_b
  omega

private theorem toChunksExact_mem (d : ℕ) (hd : 0 < d) (l : List Std.U8) (k : ℕ) (hk : d * k + d ≤ l.length) :
    ∃ c ∈ (List.toChunksExact d hd l).1,
      c.length = d ∧ ∀ m < d, c[m]? = l[d * k + m]? := by
  induction k generalizing l with
  | zero =>
    unfold List.toChunksExact
    have hnot : ¬ l.length < d := by omega
    simp only [hnot, ↓reduceDIte]
    refine ⟨l.take d, List.mem_cons_self, by rw [List.length_take]; omega, fun m hm => by simp [List.getElem?_take_of_lt hm]⟩
  | succ k' ih =>
    unfold List.toChunksExact
    have hnot : ¬ l.length < d := by omega
    simp only [hnot, ↓reduceDIte]
    have hmul : d * (k' + 1) = d * k' + d := Nat.mul_succ d k'
    obtain ⟨c, hmem, hclen, hget⟩ := ih (l.drop d) (by rw [List.length_drop]; omega)
    refine ⟨c, List.mem_cons_of_mem _ hmem, hclen, fun m hm => ?_⟩
    rw [hget m hm, List.getElem?_drop]
    congr 1; omega

/-- Full generality of `scan_words_canonical`: for ANY slice `s` on which
`scan_words_canonical s = Result.ok true`, every 4-byte little-endian word in `s` is `< P`. -/
theorem scan_words_canonical_ok (s : Slice Std.U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical s = Result.ok true) :
    WordsCanon s := by
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hmono0 : ∀ (chunks : List (Slice Std.U8)) (rem : Slice Std.U8) (b b' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 { chunks, remainder := rem } b = Result.ok b' →
      (b' &&& 9223372039002259456#u64) = 0#u64 → (b &&& 9223372039002259456#u64) = 0#u64 := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem b b' hr hb
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body
      have hn0 : core.slice.iter.IteratorChunksExact.next { chunks := ([] : List (Slice Std.U8)), remainder := rem } =
          Result.ok (none, { chunks := [], remainder := rem }) := rfl
      rw [hn0] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hr
      subst hr; exact hb
    | cons c cs ih =>
      intro rem b b' hr hb
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body at hcf
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := c :: cs, remainder := rem } =
          Result.ok (some c, { chunks := cs, remainder := rem }) := rfl
      rw [hn1] at hcf
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      simp only [Result.ok.injEq] at hcf; rw [← hcf] at hr_next; dsimp only at hr_next
      have hb1 := ih rem _ b' hr_next hb
      exact (u64_or_highs_zero hb1).1
  have hloop0_ok : ∀ (chunks : List (Slice Std.U8)) (rem : Slice Std.U8) (b b' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 { chunks, remainder := rem } b = Result.ok b' →
      (b' &&& 9223372039002259456#u64) = 0#u64 →
      ∀ c ∈ chunks, ∀ m < 8, ∀ b0 b1 b2 b3,
        c.val[4 * m]? = some b0 → c.val[4 * m + 1]? = some b1 →
        c.val[4 * m + 2]? = some b2 → c.val[4 * m + 3]? = some b3 →
        (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 := by
    intro chunks
    induction chunks with
    | nil => intro _ _ _ _ _ c hc; cases hc
    | cons c cs ih =>
      intro rem b b' hr hb c' hc'
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body at hcf
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := c :: cs, remainder := rem } =
          Result.ok (some c, { chunks := cs, remainder := rem }) := rfl
      rw [hn1] at hcf
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
      rcases hpeel _ _ _ hcf with ⟨x0, hx0, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x1, hx1, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x2, hx2, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x3, hx3, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x4, hx4, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x5, hx5, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x6, hx6, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x7, hx7, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x8, hx8, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x9, hx9, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x10, hx10, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x11, hx11, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x12, hx12, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x13, hx13, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x14, hx14, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x15, hx15, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x16, hx16, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x17, hx17, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x18, hx18, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x19, hx19, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x20, hx20, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x21, hx21, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x22, hx22, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x23, hx23, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x24, hx24, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x25, hx25, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x26, hx26, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x27, hx27, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x28, hx28, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x29, hx29, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x30, hx30, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x31, hx31, hcf⟩
      simp only [Result.ok.injEq] at hcf; rw [← hcf] at hr_next; dsimp only at hr_next
      rcases List.mem_cons.mp hc' with rfl | hmem
      · have hbad1 := hmono0 cs rem _ b' hr_next hb
        have hchunk := (u64_or_highs_zero hbad1).2
        have hones : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES = 4294967297#u64 := by unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES; rfl
        rw [hones] at hchunk
        have h1 := u64_or_highs_zero hchunk
        have h2 := u64_or_highs_zero h1.1
        have h3 := u64_or_highs_zero h2.1
        have h4 := u64_or_highs_zero h3.1
        have h5 := u64_or_highs_zero h4.1
        have h6 := u64_or_highs_zero h5.1
        have hjoin : ∀ (u v : Std.U64),
            (u &&& 9223372039002259456#u64) = 0#u64 → (v &&& 9223372039002259456#u64) = 0#u64 →
            ((u ||| v) &&& 9223372039002259456#u64) = 0#u64 := by
          intro u v hu hv
          apply UScalar.val_eq_imp; apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hua := congrArg (fun x : Std.U64 => x.bv.getLsbD idx) hu
          have hva := congrArg (fun x : Std.U64 => x.bv.getLsbD idx) hv
          change ((u.bv ||| v.bv) &&& (9223372039002259456#64 : BitVec 64)).getLsbD idx = (0#64 : BitVec 64).getLsbD idx
          change (u.bv &&& (9223372039002259456#64 : BitVec 64)).getLsbD idx = (0#64 : BitVec 64).getLsbD idx at hua
          change (v.bv &&& (9223372039002259456#64 : BitVec 64)).getLsbD idx = (0#64 : BitVec 64).getLsbD idx at hva
          rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
          rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hua hva
          cases hm : (9223372039002259456#64 : BitVec 64).getLsbD idx <;> simp_all
        have hp0 := h6.1
        have hp1 := hjoin _ _ h6.2 h5.2
        have hp2 := hjoin _ _ h4.2 h3.2
        have hp3 := hjoin _ _ h2.2 h1.2
        have hg : ∀ (idx : Usize) (v : Std.U8), Slice.index_usize c' idx = Result.ok v → c'.val[idx.val]? = some v := by
          intro idx v hv
          unfold Slice.index_usize at hv
          cases hget : c'.val[idx.val]? with
          | none => simp [hget] at hv
          | some u => simp [hget] at hv; subst hv; rfl
        have g0 := hg 0#usize x0 hx0; have g1 := hg 1#usize x1 hx1; have g2 := hg 2#usize x2 hx2; have g3 := hg 3#usize x3 hx3
        have g4 := hg 4#usize x4 hx4; have g5 := hg 5#usize x5 hx5; have g6 := hg 6#usize x6 hx6; have g7 := hg 7#usize x7 hx7
        have g8 := hg 8#usize x8 hx8; have g9 := hg 9#usize x9 hx9; have g10 := hg 10#usize x10 hx10; have g11 := hg 11#usize x11 hx11
        have g12 := hg 12#usize x12 hx12; have g13 := hg 13#usize x13 hx13; have g14 := hg 14#usize x14 hx14; have g15 := hg 15#usize x15 hx15
        have g16 := hg 16#usize x16 hx16; have g17 := hg 17#usize x17 hx17; have g18 := hg 18#usize x18 hx18; have g19 := hg 19#usize x19 hx19
        have g20 := hg 20#usize x20 hx20; have g21 := hg 21#usize x21 hx21; have g22 := hg 22#usize x22 hx22; have g23 := hg 23#usize x23 hx23
        have g24 := hg 24#usize x24 hx24; have g25 := hg 25#usize x25 hx25; have g26 := hg 26#usize x26 hx26; have g27 := hg 27#usize x27 hx27
        have g28 := hg 28#usize x28 hx28; have g29 := hg 29#usize x29 hx29; have g30 := hg 30#usize x30 hx30; have g31 := hg 31#usize x31 hx31
        simp only [UScalar.ofNatCore_val_eq] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
        intro m hm b0 b1 b2 b3 h0 h1 h2 h3
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
        · rw [g0] at h0; rw [g1] at h1; rw [g2] at h2; rw [g3] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp0).1
        · rw [g4] at h0; rw [g5] at h1; rw [g6] at h2; rw [g7] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp0).2
        · rw [g8] at h0; rw [g9] at h1; rw [g10] at h2; rw [g11] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp1).1
        · rw [g12] at h0; rw [g13] at h1; rw [g14] at h2; rw [g15] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp1).2
        · rw [g16] at h0; rw [g17] at h1; rw [g18] at h2; rw [g19] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp2).1
        · rw [g20] at h0; rw [g21] at h1; rw [g22] at h2; rw [g23] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp2).2
        · rw [g24] at h0; rw [g25] at h1; rw [g26] at h2; rw [g27] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp3).1
        · rw [g28] at h0; rw [g29] at h1; rw [g30] at h2; rw [g31] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp3).2
        · omega
      · exact ih rem _ b' hr_next hb c' hmem
  have hmono1 : ∀ (chunks : List (Slice Std.U8)) (rem : Slice Std.U8) (b b' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 { chunks, remainder := rem } b = Result.ok b' →
      (b' &&& 9223372039002259456#u64) = 0#u64 → (b &&& 9223372039002259456#u64) = 0#u64 := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem b b' hr hb
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body
      have hn0 : core.slice.iter.IteratorChunksExact.next { chunks := ([] : List (Slice Std.U8)), remainder := rem } =
          Result.ok (none, { chunks := [], remainder := rem }) := rfl
      rw [hn0] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hr
      subst hr; exact hb
    | cons c cs ih =>
      intro rem b b' hr hb
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body at hcf
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := c :: cs, remainder := rem } =
          Result.ok (some c, { chunks := cs, remainder := rem }) := rfl
      rw [hn1] at hcf
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩; rcases hpeel _ _ _ hcf with ⟨_, _, hcf⟩
      simp only [Result.ok.injEq] at hcf; rw [← hcf] at hr_next; dsimp only at hr_next
      exact (u64_or_highs_zero (ih rem _ b' hr_next hb)).1
  have hloop1_ok : ∀ (chunks : List (Slice Std.U8)) (rem : Slice Std.U8) (b b' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 { chunks, remainder := rem } b = Result.ok b' →
      (b' &&& 9223372039002259456#u64) = 0#u64 →
      ∀ c ∈ chunks, ∀ m < 2, ∀ b0 b1 b2 b3,
        c.val[4 * m]? = some b0 → c.val[4 * m + 1]? = some b1 →
        c.val[4 * m + 2]? = some b2 → c.val[4 * m + 3]? = some b3 →
        (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 := by
    intro chunks
    induction chunks with
    | nil => intro _ _ _ _ _ c hc; cases hc
    | cons c cs ih =>
      intro rem b b' hr hb c' hc'
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body at hcf
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := c :: cs, remainder := rem } =
          Result.ok (some c, { chunks := cs, remainder := rem }) := rfl
      rw [hn1] at hcf
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
      rcases hpeel _ _ _ hcf with ⟨x0, hx0, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x1, hx1, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x2, hx2, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x3, hx3, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x4, hx4, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x5, hx5, hcf⟩
      rcases hpeel _ _ _ hcf with ⟨x6, hx6, hcf⟩; rcases hpeel _ _ _ hcf with ⟨x7, hx7, hcf⟩
      simp only [Result.ok.injEq] at hcf; rw [← hcf] at hr_next; dsimp only at hr_next
      rcases List.mem_cons.mp hc' with rfl | hmem
      · have hbad1 := hmono1 cs rem _ b' hr_next hb
        have hp := (u64_or_highs_zero hbad1).2
        have hones : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES = 4294967297#u64 := by unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES; rfl
        rw [hones] at hp
        have hg : ∀ (idx : Usize) (v : Std.U8), Slice.index_usize c' idx = Result.ok v → c'.val[idx.val]? = some v := by
          intro idx v hv
          unfold Slice.index_usize at hv
          cases hget : c'.val[idx.val]? with
          | none => simp [hget] at hv
          | some u => simp [hget] at hv; subst hv; rfl
        have g0 := hg 0#usize x0 hx0; have g1 := hg 1#usize x1 hx1; have g2 := hg 2#usize x2 hx2; have g3 := hg 3#usize x3 hx3
        have g4 := hg 4#usize x4 hx4; have g5 := hg 5#usize x5 hx5; have g6 := hg 6#usize x6 hx6; have g7 := hg 7#usize x7 hx7
        simp only [UScalar.ofNatCore_val_eq] at g0 g1 g2 g3 g4 g5 g6 g7
        intro m hm b0 b1 b2 b3 h0 h1 h2 h3
        rcases m with _ | _ | m
        · rw [g0] at h0; rw [g1] at h1; rw [g2] at h2; rw [g3] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp).1
        · rw [g4] at h0; rw [g5] at h1; rw [g6] at h2; rw [g7] at h3; cases h0; cases h1; cases h2; cases h3; exact (u64_word_pair_canon_local _ _ _ _ _ _ _ _ hp).2
        · omega
      · exact ih rem _ b' hr_next hb c' hmem
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical at hscan
  rcases hpeel _ _ _ hscan with ⟨iter0, hiter0, hs1⟩
  rcases hpeel _ _ _ hs1 with ⟨bad0, hbad0, hs2⟩
  rcases hpeel _ _ _ hs2 with ⟨q32, hq32, hs3⟩
  rcases lift_step_inv _ _ _ hs3 with ⟨_, rfl, hs4⟩
  rcases hpeel _ _ _ hs4 with ⟨tail, htail, hs5⟩
  rcases hpeel _ _ _ hs5 with ⟨iter1, hiter1, hs6⟩
  rcases hpeel _ _ _ hs6 with ⟨bad1, hbad1, hs7⟩
  rcases lift_step_inv _ _ _ hs7 with ⟨_, rfl, hs8⟩
  have hhighs : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS = 9223372039002259456#u64 := by unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS; rfl
  rw [hhighs] at hs8
  by_cases hne : (bad1 &&& 9223372039002259456#u64) != 0#u64
  · simp [hne] at hs8
  · simp only [hne, ↓reduceIte] at hs8
    have hbad1_zero : (bad1 &&& 9223372039002259456#u64) = 0#u64 := by
      apply UScalar.val_eq_imp; simpa [bne_iff_ne] using hne
    rcases iter0 with ⟨chs0, rem0⟩
    rcases iter1 with ⟨chs1, rem1⟩
    have hbad0_zero : (bad0 &&& 9223372039002259456#u64) = 0#u64 :=
      hmono1 chs1 rem1 bad0 bad1 hbad1 hbad1_zero
    have hchs0_mem : ∀ c ∈ (List.toChunksExact 32 (by decide) s.val).1, ∃ blk ∈ chs0, blk.val = c := by
      simp only [core.slice.Slice.chunks_exact] at hiter0
      split_ifs at hiter0 with h0
      · rw [Result.ok.injEq] at hiter0
        have hch : chs0 = _ := (congrArg core.slice.iter.ChunksExact.chunks hiter0).symm
        intro c hc
        rw [hch]
        exact ⟨Slice.from c (le_trans (List.toChunksExact_chunk_length (by decide : 0 < 32) s.val c hc)
          (le_trans (by decide : 32 ≤ 4294967295) usize_max_ge_32)),
          List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, Slice.from_val _ _⟩
      · exact absurd hiter0 (Ne.symm Aeneas.Std.ok_not_vis)
    have hchs1_mem : ∀ c ∈ (List.toChunksExact 8 (by decide) tail.val).1, ∃ blk ∈ chs1, blk.val = c := by
      simp only [core.slice.Slice.chunks_exact] at hiter1
      split_ifs at hiter1 with h0
      · rw [Result.ok.injEq] at hiter1
        have hch : chs1 = _ := (congrArg core.slice.iter.ChunksExact.chunks hiter1).symm
        intro c hc
        rw [hch]
        exact ⟨Slice.from c (le_trans (List.toChunksExact_chunk_length (by decide : 0 < 8) tail.val c hc)
          (le_trans (by decide : 8 ≤ 4294967295) usize_max_ge_32)),
          List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, Slice.from_val _ _⟩
      · exact absurd hiter1 (Ne.symm Aeneas.Std.ok_not_vis)
    have hq32_v : q32.val = s.val.length / 32 := by
      simp only [HDiv.hDiv, Div.div, UScalar.div, Slice.len] at hq32
      split_ifs at hq32 with hnz
      · simp only [Result.ok.injEq] at hq32; rw [← hq32]
        exact BitVec.toNat_udiv
      · exact absurd hq32 (Ne.symm Aeneas.Std.ok_not_vis)
    have hmul32_v : (Std.Usize.wrapping_mul q32 32#usize).val = (s.val.length / 32) * 32 := by
      have hlen_le : s.val.length ≤ Usize.max := s.property
      rw [usize_mul_val_of_lt _ _ (by rw [hq32_v]; change (s.val.length / 32) * 32 ≤ Usize.max; omega), hq32_v]; rfl
    have htail_val : tail.val = s.val.drop ((s.val.length / 32) * 32) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at htail
      split_ifs at htail with hle
      · simp only [Result.ok.injEq] at htail
        rw [← htail, Slice.drop, Slice.from_val, hmul32_v]
      · exact absurd htail (Ne.symm Aeneas.Std.ok_not_vis)
    have htail_len : tail.val.length = s.val.length % 32 := by
      rw [htail_val, List.length_drop]; omega
    rcases hpeel _ _ _ hs8 with ⟨q8, hq8, hs9⟩
    rcases lift_step_inv _ _ _ hs9 with ⟨_, rfl, hs10⟩
    rcases hpeel _ _ _ hs10 with ⟨rem, hrem, hscan_rem⟩
    have hq8_v : q8.val = tail.val.length / 8 := by
      simp only [HDiv.hDiv, Div.div, UScalar.div, Slice.len] at hq8
      split_ifs at hq8 with hnz
      · simp only [Result.ok.injEq] at hq8; rw [← hq8]
        exact BitVec.toNat_udiv
      · exact absurd hq8 (Ne.symm Aeneas.Std.ok_not_vis)
    have hmul8_v : (Std.Usize.wrapping_mul q8 8#usize).val = (tail.val.length / 8) * 8 := by
      have hmax := usize_max_ge_32
      rw [usize_mul_val_of_lt _ _ (by rw [hq8_v]; change (tail.val.length / 8) * 8 ≤ Usize.max; omega), hq8_v]; rfl
    have hrem_val : rem.val = tail.val.drop ((tail.val.length / 8) * 8) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hrem
      split_ifs at hrem with hle
      · simp only [Result.ok.injEq] at hrem
        rw [← hrem, Slice.drop, Slice.from_val, hmul8_v]
      · exact absurd hrem (Ne.symm Aeneas.Std.ok_not_vis)
    have hrem_len : rem.val.length = tail.val.length % 8 := by
      rw [hrem_val, List.length_drop]; omega
    intro j hj b0 b1 b2 b3 h0 h1 h2 h3
    by_cases hlt32 : 4 * j + 3 < (s.val.length / 32) * 32
    · -- Falls inside a 32-byte chunk checked by `loop0`
      have hk : 32 * (j / 8) + 32 ≤ s.val.length := by omega
      obtain ⟨c, hcmem, hclen, hcget⟩ := toChunksExact_mem 32 (by decide) s.val (j / 8) hk
      obtain ⟨blk, hblk_mem, hblk_val⟩ := hchs0_mem c hcmem
      have hok := hloop0_ok chs0 rem0 0#u64 bad0 hbad0 hbad0_zero blk hblk_mem (j % 8) (by omega) b0 b1 b2 b3
      have hm0 : 32 * (j / 8) + 4 * (j % 8) = 4 * j := by omega
      have hm1 : 32 * (j / 8) + (4 * (j % 8) + 1) = 4 * j + 1 := by omega
      have hm2 : 32 * (j / 8) + (4 * (j % 8) + 2) = 4 * j + 2 := by omega
      have hm3 : 32 * (j / 8) + (4 * (j % 8) + 3) = 4 * j + 3 := by omega
      exact hok
        (by rw [hblk_val, hcget _ (by omega), hm0]; exact h0)
        (by rw [hblk_val, hcget _ (by omega), hm1]; exact h1)
        (by rw [hblk_val, hcget _ (by omega), hm2]; exact h2)
        (by rw [hblk_val, hcget _ (by omega), hm3]; exact h3)
    · -- Falls in `tail`
      set j1 := j - 8 * (s.val.length / 32)
      have hj1_eq : (s.val.length / 32) * 32 + 4 * j1 = 4 * j := by omega
      have ht0 : tail.val[4 * j1]? = some b0 := by rw [htail_val, List.getElem?_drop, hj1_eq]; exact h0
      have ht1 : tail.val[4 * j1 + 1]? = some b1 := by rw [htail_val, List.getElem?_drop, show (s.val.length / 32) * 32 + (4 * j1 + 1) = 4 * j + 1 by omega]; exact h1
      have ht2 : tail.val[4 * j1 + 2]? = some b2 := by rw [htail_val, List.getElem?_drop, show (s.val.length / 32) * 32 + (4 * j1 + 2) = 4 * j + 2 by omega]; exact h2
      have ht3 : tail.val[4 * j1 + 3]? = some b3 := by rw [htail_val, List.getElem?_drop, show (s.val.length / 32) * 32 + (4 * j1 + 3) = 4 * j + 3 by omega]; exact h3
      by_cases hlt8 : 4 * j1 + 3 < (tail.val.length / 8) * 8
      · -- Falls inside an 8-byte chunk checked by `loop1`
        have hk : 8 * (j1 / 2) + 8 ≤ tail.val.length := by omega
        obtain ⟨c, hcmem, hclen, hcget⟩ := toChunksExact_mem 8 (by decide) tail.val (j1 / 2) hk
        obtain ⟨blk, hblk_mem, hblk_val⟩ := hchs1_mem c hcmem
        have hok := hloop1_ok chs1 rem1 bad0 bad1 hbad1 hbad1_zero blk hblk_mem (j1 % 2) (by omega) b0 b1 b2 b3
        have hm0 : 8 * (j1 / 2) + 4 * (j1 % 2) = 4 * j1 := by omega
        have hm1 : 8 * (j1 / 2) + (4 * (j1 % 2) + 1) = 4 * j1 + 1 := by omega
        have hm2 : 8 * (j1 / 2) + (4 * (j1 % 2) + 2) = 4 * j1 + 2 := by omega
        have hm3 : 8 * (j1 / 2) + (4 * (j1 % 2) + 3) = 4 * j1 + 3 := by omega
        exact hok
          (by rw [hblk_val, hcget _ (by omega), hm0]; exact ht0)
          (by rw [hblk_val, hcget _ (by omega), hm1]; exact ht1)
          (by rw [hblk_val, hcget _ (by omega), hm2]; exact ht2)
          (by rw [hblk_val, hcget _ (by omega), hm3]; exact ht3)
      · -- Falls in `rem` (must have `rem.len == 4`, since `rem.val.length ≥ 4`!)
        have hrem_ge4 : 4 ≤ rem.val.length := by omega
        by_cases hrem4 : Slice.len rem = 4#usize
        · simp only [hrem4, ↓reduceIte] at hscan_rem
          have hr_eq : (tail.val.length / 8) * 8 = 4 * j1 := by omega
          have hr0 : rem.val[0]? = some b0 := by rw [hrem_val, List.getElem?_drop, hr_eq]; exact ht0
          have hr1 : rem.val[1]? = some b1 := by rw [hrem_val, List.getElem?_drop, show (tail.val.length / 8) * 8 + 1 = 4 * j1 + 1 by omega]; exact ht1
          have hr2 : rem.val[2]? = some b2 := by rw [hrem_val, List.getElem?_drop, show (tail.val.length / 8) * 8 + 2 = 4 * j1 + 2 by omega]; exact ht2
          have hr3 : rem.val[3]? = some b3 := by rw [hrem_val, List.getElem?_drop, show (tail.val.length / 8) * 8 + 3 = 4 * j1 + 3 by omega]; exact ht3
          have hsi : ∀ (k : Usize) (u : Std.U8), rem.val[k.val]? = some u → Slice.index_usize rem k = Result.ok u := by
            intro k u hu; unfold Slice.index_usize; simp [hu]
          simp only [hsi 0#usize b0 hr0, hsi 1#usize b1 hr1, hsi 2#usize b2 hr2, hsi 3#usize b3 hr3,
            Aeneas.Std.bind_ok, Aeneas.Std.lift] at hscan_rem
          have hp_eq : AspisV2.aspis_core.field.P = 2147483647#u32 := by unfold AspisV2.aspis_core.field.P; rfl
          rw [hp_eq] at hscan_rem
          split_ifs at hscan_rem with hge
          · simp at hscan_rem
          · exact Nat.lt_of_not_le hge
        · simp only [hrem4, ↓reduceIte] at hscan_rem
          have hne_empty : core.slice.Slice.is_empty rem = Result.ok false := by
            unfold core.slice.Slice.is_empty
            have hne0 : rem.length ≠ 0 := by rw [Slice.length]; omega
            simp [hne0]
          rw [hne_empty] at hscan_rem
          simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hscan_rem

theorem field_f_canon_of_words {bytes : Slice Std.U8} (hw : WordsCanon bytes) (i : Usize) :
    ∀ q, AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f bytes i = Result.ok q → CanonF q := by
  intro q hq
  unfold AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f at hq
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hq
  rcases result_bind_ok_inv hq with ⟨b, hsub, hq⟩
  have hmul4 : (Std.Usize.wrapping_mul 20#usize i).val % 4 = 0 := by
    have hmod : (Std.Usize.wrapping_mul 20#usize i).val = (20 * i.val) % (2 ^ UScalarTy.Usize.numBits) := by
      rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]; rfl
    rw [hmod]
    have h4div : 4 ∣ 2 ^ UScalarTy.Usize.numBits := by
      have h32 := usize_max_ge_32
      rw [usize_max_val] at h32
      have hge2 : 2 ≤ System.Platform.numBits := by
        by_contra hlt; push_neg at hlt
        have : 2 ^ System.Platform.numBits ≤ 2 := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : System.Platform.numBits ≤ 1)
          simpa using this
        omega
      change 4 ∣ 2 ^ System.Platform.numBits
      have : 2 ^ 2 ∣ 2 ^ System.Platform.numBits := Nat.pow_dvd_pow 2 hge2
      simpa using this
    rw [Nat.mod_mod_of_dvd _ h4div]; omega
  have hwb : WordsCanon b := wordsCanon_subslice hw hmul4 hsub
  have hget : ∀ (k : Usize) (u : Std.U8), Slice.index_usize b k = Result.ok u → b.val[k.val]? = some u := by
    intro k u hu; unfold Slice.index_usize at hu
    cases hg : b.val[k.val]? with
    | none => simp [hg] at hu
    | some v => simp [hg] at hu; subst hu; rfl
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  rcases hpeel _ _ _ hq with ⟨x0, hx0, hq⟩; rcases hpeel _ _ _ hq with ⟨x1, hx1, hq⟩
  rcases hpeel _ _ _ hq with ⟨x2, hx2, hq⟩; rcases hpeel _ _ _ hq with ⟨x3, hx3, hq⟩
  rcases hpeel _ _ _ hq with ⟨x4, hx4, hq⟩; rcases hpeel _ _ _ hq with ⟨x5, hx5, hq⟩
  rcases hpeel _ _ _ hq with ⟨x6, hx6, hq⟩; rcases hpeel _ _ _ hq with ⟨x7, hx7, hq⟩
  rcases hpeel _ _ _ hq with ⟨x8, hx8, hq⟩; rcases hpeel _ _ _ hq with ⟨x9, hx9, hq⟩
  rcases hpeel _ _ _ hq with ⟨x10, hx10, hq⟩; rcases hpeel _ _ _ hq with ⟨x11, hx11, hq⟩
  rcases hpeel _ _ _ hq with ⟨x12, hx12, hq⟩; rcases hpeel _ _ _ hq with ⟨x13, hx13, hq⟩
  rcases hpeel _ _ _ hq with ⟨x14, hx14, hq⟩; rcases hpeel _ _ _ hq with ⟨x15, hx15, hq⟩
  rcases hpeel _ _ _ hq with ⟨x16, hx16, hq⟩; rcases hpeel _ _ _ hq with ⟨x17, hx17, hq⟩
  rcases hpeel _ _ _ hq with ⟨x18, hx18, hq⟩; rcases hpeel _ _ _ hq with ⟨x19, hx19, hq⟩
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hq
  subst hq
  have hlt19 : 19 < b.val.length := by
    have g19 := hget 19#usize x19 hx19
    by_contra hge; rw [List.getElem?_eq_none (by simp only [UScalar.ofNatCore_val_eq]; omega)] at g19; cases g19
  intro k hk
  rcases k with _ | _ | _ | _ | _ | k
  · exact hwb 0 (by omega) x0 x1 x2 x3 (hget 0#usize x0 hx0) (hget 1#usize x1 hx1) (hget 2#usize x2 hx2) (hget 3#usize x3 hx3)
  · exact hwb 1 (by omega) x4 x5 x6 x7 (hget 4#usize x4 hx4) (hget 5#usize x5 hx5) (hget 6#usize x6 hx6) (hget 7#usize x7 hx7)
  · exact hwb 2 (by omega) x8 x9 x10 x11 (hget 8#usize x8 hx8) (hget 9#usize x9 hx9) (hget 10#usize x10 hx10) (hget 11#usize x11 hx11)
  · exact hwb 3 (by omega) x12 x13 x14 x15 (hget 12#usize x12 hx12) (hget 13#usize x13 hx13) (hget 14#usize x14 hx14) (hget 15#usize x15 hx15)
  · exact hwb 4 (by omega) x16 x17 x18 x19 (hget 16#usize x16 hx16) (hget 17#usize x17 hx17) (hget 18#usize x18 hx18) (hget 19#usize x19 hx19)
  · omega

theorem field_g_canon_of_words {bytes : Slice Std.U8} (hw : WordsCanon bytes) (i : Usize) :
    ∀ d, AspisV2.aspis_r1_cost_probe.f5w24_weights.field_g bytes i = Result.ok d → CanonG d := by
  intro d hd
  unfold AspisV2.aspis_r1_cost_probe.f5w24_weights.field_g at hd
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hd
  rcases result_bind_ok_inv hd with ⟨b, hsub, hd⟩
  have hmul4 : (Std.Usize.wrapping_mul 40#usize i).val % 4 = 0 := by
    have hmod : (Std.Usize.wrapping_mul 40#usize i).val = (40 * i.val) % (2 ^ UScalarTy.Usize.numBits) := by
      rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]; rfl
    rw [hmod]
    have h4div : 4 ∣ 2 ^ UScalarTy.Usize.numBits := by
      have h32 := usize_max_ge_32; rw [usize_max_val] at h32
      have hge2 : 2 ≤ System.Platform.numBits := by
        by_contra hlt; push_neg at hlt
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : System.Platform.numBits ≤ 1)
        simp at this; omega
      exact Nat.pow_dvd_pow 2 hge2
    rw [Nat.mod_mod_of_dvd _ h4div]; omega
  have hwb : WordsCanon b := wordsCanon_subslice hw hmul4 hsub
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  rcases hpeel _ _ _ hd with ⟨s0, hs0, hd⟩
  rcases hpeel _ _ _ hd with ⟨q0, hq0, hd⟩
  rcases hpeel _ _ _ hd with ⟨s1, hs1, hd⟩
  rcases hpeel _ _ _ hd with ⟨q1, hq1, hd⟩
  simp only [Result.ok.injEq] at hd; subst hd
  exact ⟨field_f_canon_of_words (wordsCanon_rangeTo hwb hs0) 0#usize q0 hq0,
    field_f_canon_of_words (wordsCanon_subslice hwb (by decide) hs1) 0#usize q1 hq1⟩

theorem Quintic_from_limbs_canon (limbs : Array Std.U32 5#usize) :
    ∀ q, AspisV2.aspis_core.field.quintic.Quintic.from_limbs limbs = Result.ok (some q) → CanonF q := by
  intro q hq
  unfold AspisV2.aspis_core.field.quintic.Quintic.from_limbs at hq
  have hp : AspisV2.aspis_core.field.quintic.P_U32 = 2147483647#u32 := by unfold AspisV2.aspis_core.field.quintic.P_U32; rfl
  rw [hp] at hq
  obtain ⟨x0, hx0, gx0⟩ := arr5_idx_ok limbs 0#usize (by decide)
  obtain ⟨x1, hx1, gx1⟩ := arr5_idx_ok limbs 1#usize (by decide)
  obtain ⟨x2, hx2, gx2⟩ := arr5_idx_ok limbs 2#usize (by decide)
  obtain ⟨x3, hx3, gx3⟩ := arr5_idx_ok limbs 3#usize (by decide)
  obtain ⟨x4, hx4, gx4⟩ := arr5_idx_ok limbs 4#usize (by decide)
  rw [hx0, Aeneas.Std.bind_ok] at hq
  split_ifs at hq with h0
  · rw [hx1, Aeneas.Std.bind_ok] at hq
    split_ifs at hq with h1
    · rw [hx2, Aeneas.Std.bind_ok] at hq
      split_ifs at hq with h2
      · rw [hx3, Aeneas.Std.bind_ok] at hq
        split_ifs at hq with h3
        · rw [hx4, Aeneas.Std.bind_ok] at hq
          split_ifs at hq with h4
          · simp only [Result.ok.injEq, Option.some.injEq] at hq; subst hq
            simp only [UScalar.ofNatCore_val_eq] at gx0 gx1 gx2 gx3 gx4
            intro i hi
            rcases i with _ | _ | _ | _ | _ | i
            · rw [gx0]; exact h0
            · rw [gx1]; exact h1
            · rw [gx2]; exact h2
            · rw [gx3]; exact h3
            · rw [gx4]; exact h4
            · omega
          · simp at hq
        · simp at hq
      · simp at hq
    · simp at hq
  · simp at hq

theorem Quintic_from_le_bytes_canon (b : Slice Std.U8) :
    ∀ q, AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes b = Result.ok (some q) → CanonF q := by
  intro q hq
  unfold AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes at hq
  dsimp only at hq; split_ifs at hq with hne
  · simp at hq
  · have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
        (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
      intro α β x f y hxy
      cases hx : x with
      | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
      | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
      | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hq
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    rcases hpeel _ _ _ hq with ⟨_, _, hq⟩; rcases hpeel _ _ _ hq with ⟨_, _, hq⟩
    exact Quintic_from_limbs_canon _ q hq

theorem Decic_from_le_bytes_canon (b : Slice Std.U8) :
    ∀ d, AspisV2.aspis_core.field.decic.Decic.from_le_bytes b = Result.ok (some d) → CanonG d := by
  intro d hd
  unfold AspisV2.aspis_core.field.decic.Decic.from_le_bytes at hd
  dsimp only at hd; split_ifs at hd with hne
  · simp at hd
  · rcases result_bind_ok_inv hd with ⟨s0, _, hd⟩
    rcases result_bind_ok_inv hd with ⟨o0, ho0, hd⟩
    rcases result_bind_ok_inv hd with ⟨cf0, hcf0, hd⟩
    cases o0 with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hcf0; subst hcf0
      simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hd
    | some lo =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hcf0; subst hcf0
      dsimp only at hd
      rcases result_bind_ok_inv hd with ⟨s1, _, hd⟩
      rcases result_bind_ok_inv hd with ⟨o1, ho1, hd⟩
      rcases result_bind_ok_inv hd with ⟨cf1, hcf1, hd⟩
      cases o1 with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hcf1; subst hcf1
        simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hd
      | some hi =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hcf1; subst hcf1
        simp only [Result.ok.injEq, Option.some.injEq] at hd; subst hd
        exact ⟨Quintic_from_le_bytes_canon s0 lo ho0, Quintic_from_le_bytes_canon s1 hi ho1⟩

private def mstepD (a : Std.U64) : Std.U64 :=
  let h := Std.U64.wrapping_shr a 31#u32
  let t := Std.U64.wrapping_add (a &&& 2147483647#u64) h
  let e := Std.U64.wrapping_shr (Std.U64.wrapping_add t 1#u64) 31#u32
  Std.U64.wrapping_sub t (Std.U64.wrapping_mul e 2147483647#u64)

private def mstepC (a : Std.U64) : Std.U64 :=
  let h := Std.U64.wrapping_shr a 31#u32
  let t := Std.U64.wrapping_add (a &&& 2147483647#u64) h
  let e := Std.U64.wrapping_shr (Std.U64.wrapping_add t 1#u64) 31#u32
  Std.U64.wrapping_add h e

private theorem mersenne_step_canon (a : Std.U64) (ha : a.val < 4611686014132420609) :
    (mstepD a).val < 2147483647 ∧ (mstepC a).val ≤ a.val / 2147483648 + 1 := by
  unfold mstepD mstepC
  have hsh : (Std.U64.wrapping_shr a 31#u32).val = a.val / 2147483648 := by
    change (a.bv >>> (31 % 64)).toNat = a.val / 2147483648
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hand : (a &&& 2147483647#u64).val = a.val % 2147483648 := by
    change (a.bv &&& 2147483647#64).toNat = a.val % 2147483648
    have : 2147483647#64 = BitVec.allOnes 64 >>> 33 := by decide
    change (a.bv &&& (2147483647#64 : BitVec 64)).toNat = a.val % 2 ^ 31
    rw [show (2147483647#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31 - 1) from rfl]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    simpa [Nat.and_two_pow_sub_one_eq_mod] using Nat.and_two_pow_sub_one_eq_mod a.bv.toNat 31
  set h := Std.U64.wrapping_shr a 31#u32
  set t := Std.U64.wrapping_add (a &&& 2147483647#u64) h
  have ht_v : t.val = a.val % 2147483648 + a.val / 2147483648 := by
    rw [show t = _ from rfl, u64_add_val_of_lt _ _ (by rw [hand, hsh]; omega), hand, hsh]
  have ht_lt : t.val < 4294967294 := by omega
  have ht1_v : (Std.U64.wrapping_add t 1#u64).val = t.val + 1 := by
    rw [u64_add_val_of_lt _ _ (by change t.val + 1 < _; omega)]; rfl
  set e := Std.U64.wrapping_shr (Std.U64.wrapping_add t 1#u64) 31#u32
  have he_v : e.val = (t.val + 1) / 2147483648 := by
    change ((Std.U64.wrapping_add t 1#u64).bv >>> (31 % 64)).toNat = (t.val + 1) / 2147483648
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change (Std.U64.wrapping_add t 1#u64).val / 2 ^ 31 = _; rw [ht1_v]
  have he_le : e.val ≤ 1 := by omega
  have hem_v : (Std.U64.wrapping_mul e 2147483647#u64).val = e.val * 2147483647 := by
    rw [u64_mul_val_of_lt _ _ (by change e.val * 2147483647 < _; omega)]; rfl
  have hem_le : (Std.U64.wrapping_mul e 2147483647#u64).val ≤ t.val := by rw [hem_v]; omega
  constructor
  · rw [u64_sub_val_of_le _ _ hem_le, hem_v]; omega
  · have hv_h : h.val = a.val / 2147483648 := hsh
    have hhe : h.val + e.val < 18446744073709551616 := by rw [hv_h]; omega
    change (Std.U64.wrapping_add h e).val ≤ _
    rw [u64_add_val_of_lt h e hhe, hv_h]; omega

private theorem mersenne_step_u32_bind {β : Type} (a : Std.U64) (ha : a.val < 4611686014132420609)
    (k : Std.U32 → Std.U64 → Result β) (y : β)
    (h : (do
      let h0 ← Aeneas.Std.lift (Std.U64.wrapping_shr a 31#u32)
      let i ← Aeneas.Std.lift (a &&& 2147483647#u64)
      let t ← Aeneas.Std.lift (Std.U64.wrapping_add i h0)
      let i1 ← Aeneas.Std.lift (Std.U64.wrapping_add t 1#u64)
      let e ← Aeneas.Std.lift (Std.U64.wrapping_shr i1 31#u32)
      let i2 ← Aeneas.Std.lift (Std.U64.wrapping_mul e 2147483647#u64)
      let i3 ← Aeneas.Std.lift (Std.U64.wrapping_sub t i2)
      let d ← Aeneas.Std.lift (UScalar.cast .U32 i3)
      let c ← Aeneas.Std.lift (Std.U64.wrapping_add h0 e)
      k d c) = Result.ok y) :
    ∃ (d : Std.U32) (c : Std.U64), d.val < 2147483647 ∧ c.val ≤ a.val / 2147483648 + 1 ∧ k d c = Result.ok y := by
  obtain ⟨hd, hc⟩ := mersenne_step_canon a ha
  have hcast : (UScalar.cast .U32 (mstepD a)).val < 2147483647 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by change (mstepD a).val < 4294967296; omega)]; exact hd
  refine ⟨UScalar.cast .U32 (mstepD a), mstepC a, hcast, hc, ?_⟩
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at h
  exact h

private theorem mersenne_step_u32_last {β : Type} (a : Std.U64) (ha : a.val < 4611686014132420609)
    (k : Std.U32 → Result β) (y : β)
    (h : (do
      let h0 ← Aeneas.Std.lift (Std.U64.wrapping_shr a 31#u32)
      let i ← Aeneas.Std.lift (a &&& 2147483647#u64)
      let t ← Aeneas.Std.lift (Std.U64.wrapping_add i h0)
      let i1 ← Aeneas.Std.lift (Std.U64.wrapping_add t 1#u64)
      let e ← Aeneas.Std.lift (Std.U64.wrapping_shr i1 31#u32)
      let i2 ← Aeneas.Std.lift (Std.U64.wrapping_mul e 2147483647#u64)
      let i3 ← Aeneas.Std.lift (Std.U64.wrapping_sub t i2)
      let d ← Aeneas.Std.lift (UScalar.cast .U32 i3)
      k d) = Result.ok y) :
    ∃ (d : Std.U32), d.val < 2147483647 ∧ k d = Result.ok y := by
  obtain ⟨hd, _⟩ := mersenne_step_canon a ha
  have hcast : (UScalar.cast .U32 (mstepD a)).val < 2147483647 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by change (mstepD a).val < 4294967296; omega)]; exact hd
  refine ⟨UScalar.cast .U32 (mstepD a), hcast, ?_⟩
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at h
  exact h

private theorem mersenne_step_u64_bind {β : Type} (a : Std.U64) (ha : a.val < 4611686014132420609)
    (k : Std.U64 → Std.U64 → Result β) (y : β)
    (h : (do
      let h0 ← Aeneas.Std.lift (Std.U64.wrapping_shr a 31#u32)
      let i ← Aeneas.Std.lift (a &&& 2147483647#u64)
      let t ← Aeneas.Std.lift (Std.U64.wrapping_add i h0)
      let i1 ← Aeneas.Std.lift (Std.U64.wrapping_add t 1#u64)
      let e ← Aeneas.Std.lift (Std.U64.wrapping_shr i1 31#u32)
      let i2 ← Aeneas.Std.lift (Std.U64.wrapping_mul e 2147483647#u64)
      let d ← Aeneas.Std.lift (Std.U64.wrapping_sub t i2)
      let c ← Aeneas.Std.lift (Std.U64.wrapping_add h0 e)
      k d c) = Result.ok y) :
    ∃ (d c : Std.U64), d.val < 2147483647 ∧ c.val ≤ a.val / 2147483648 + 1 ∧ k d c = Result.ok y := by
  obtain ⟨hd, hc⟩ := mersenne_step_canon a ha
  refine ⟨mstepD a, mstepC a, hd, hc, ?_⟩
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at h
  exact h


theorem ordinary_sample_f_canon (block : Array Std.U8 32#usize) :
    ∀ q, AspisV2.aspis_core.field.quintic.ordinary_sample_f block = Result.ok q → CanonF q := by
  intro q hq
  unfold AspisV2.aspis_core.field.quintic.ordinary_sample_f at hq
  have hm : AspisV2.aspis_core.field.quintic.ordinary_sample_f.M = 2147483647#u64 := by unfold AspisV2.aspis_core.field.quintic.ordinary_sample_f.M; rfl
  rw [hm] at hq
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hword : ∀ {β : Type} (s : Result (Slice Std.U8)) (k : Std.U64 → Result β) (y : β),
      (do let s0 ← s; let r0 ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s0
          let a0 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r0
          let i0 ← Aeneas.Std.lift (core.num.U32.from_le_bytes a0)
          let x0 ← Aeneas.Std.lift (UScalar.cast .U64 i0)
          k x0) = Result.ok y →
      ∃ x : Std.U64, x.val ≤ 4294967295 ∧ k x = Result.ok y := by
    intro β s k y h
    rcases hpeel _ _ _ h with ⟨_, _, h⟩; rcases hpeel _ _ _ h with ⟨_, _, h⟩; rcases hpeel _ _ _ h with ⟨a0, _, h⟩
    rcases lift_step_inv _ _ _ h with ⟨i0, rfl, h⟩; rcases lift_step_inv _ _ _ h with ⟨x0, rfl, h⟩
    exact ⟨_, cast_u32_u64_le _, h⟩
  obtain ⟨x0, hx0, hq⟩ := hword _ _ _ hq; obtain ⟨x1, hx1, hq⟩ := hword _ _ _ hq
  obtain ⟨x2, hx2, hq⟩ := hword _ _ _ hq; obtain ⟨x3, hx3, hq⟩ := hword _ _ _ hq
  obtain ⟨x4, hx4, hq⟩ := hword _ _ _ hq; obtain ⟨x5, hx5, hq⟩ := hword _ _ _ hq
  obtain ⟨x6, hx6, hq⟩ := hword _ _ _ hq; obtain ⟨x7, hx7, hq⟩ := hword _ _ _ hq
  have hmul : ∀ (c x : Std.U64), c.val ≤ 5000 → x.val ≤ 4294967295 →
      (Std.U64.wrapping_mul c x).val ≤ c.val * 4294967295 := by
    intro c x hc hx; rw [u64_mul_val_of_lt _ _ (by have := Nat.mul_le_mul hc hx; omega)]; exact Nat.mul_le_mul_left _ hx
  have hadd : ∀ (u v : Std.U64) (bu bv : ℕ), u.val ≤ bu → v.val ≤ bv → bu + bv < 18446744073709551616 →
      (Std.U64.wrapping_add u v).val ≤ bu + bv := by
    intro u v bu bv hu hv hlt; rw [u64_add_val_of_lt _ _ (by omega)]; omega
  have hlin : ∀ {β : Type} (c u x : Std.U64) (bc bu : ℕ) (k : Std.U64 → Result β) (y : β),
      c.val = bc → bc ≤ 5000 → x.val ≤ 4294967295 → u.val ≤ bu → bu + bc * 4294967295 < 18446744073709551616 →
      (do let m ← Aeneas.Std.lift (Std.U64.wrapping_mul c x); let s ← Aeneas.Std.lift (Std.U64.wrapping_add u m); k s) = Result.ok y →
      ∃ s : Std.U64, s.val ≤ bu + bc * 4294967295 ∧ k s = Result.ok y := by
    intro β c u x bc bu k y hcv hc hx hu hlt h
    rcases lift_step_inv _ _ _ h with ⟨m, rfl, h⟩; rcases lift_step_inv _ _ _ h with ⟨s, rfl, h⟩
    refine ⟨_, ?_, h⟩
    have hm := hmul c x (by omega) hx; rw [hcv] at hm
    exact hadd u _ bu (bc * 4294967295) hu hm hlt
  -- Row 0
  obtain ⟨s, hs, hq⟩ := hlin 2#u64 x0 x1 2 4294967295 _ _ rfl (by decide) hx1 hx0 (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 4#u64 s x2 4 _ _ _ rfl (by decide) hx2 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 s x3 8 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 16#u64 s x4 16 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 32#u64 s x5 32 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x6 64 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a8, ha8, hq⟩ := hlin 128#u64 s x7 128 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d0, c0, hd0, hc0, hq⟩ := mersenne_step_u32_bind a8 (by omega) _ _ hq
  -- Row 1
  obtain ⟨s, hs, hq⟩ := hlin 2#u64 c0 x1 2 1000 _ _ rfl (by decide) hx1 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 s x2 8 _ _ _ rfl (by decide) hx2 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 24#u64 s x3 24 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x4 64 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 160#u64 s x5 160 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 384#u64 s x6 384 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a9, ha9, hq⟩ := hlin 896#u64 s x7 896 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d1, c1, hd1, hc1, hq⟩ := mersenne_step_u32_bind a9 (by omega) _ _ hq
  -- Row 2
  obtain ⟨s, hs, hq⟩ := hlin 4#u64 c1 x2 4 10000 _ _ rfl (by decide) hx2 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 24#u64 s x3 24 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 96#u64 s x4 96 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 320#u64 s x5 320 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 960#u64 s x6 960 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a10, ha10, hq⟩ := hlin 2688#u64 s x7 2688 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d2, c2, hd2, hc2, hq⟩ := mersenne_step_u32_bind a10 (by omega) _ _ hq
  -- Row 3
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 c2 x3 8 100000 _ _ rfl (by decide) hx3 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x4 64 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 320#u64 s x5 320 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 1280#u64 s x6 1280 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a11, ha11, hq⟩ := hlin 4480#u64 s x7 4480 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d3, c3, hd3, hc3, hq⟩ := mersenne_step_u32_bind a11 (by omega) _ _ hq
  -- Row 4
  obtain ⟨s, hs, hq⟩ := hlin 16#u64 c3 x4 16 100000 _ _ rfl (by decide) hx4 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 160#u64 s x5 160 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 960#u64 s x6 960 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a12, ha12, hq⟩ := hlin 4480#u64 s x7 4480 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d4, hd4, hq⟩ := mersenne_step_u32_last a12 (by omega) _ _ hq
  simp only [Result.ok.injEq] at hq; subst hq
  intro i hi
  rcases i with _ | _ | _ | _ | _ | i
  · exact hd0
  · exact hd1
  · exact hd2
  · exact hd3
  · exact hd4
  · omega

theorem gamma_sample_f_canon (block : Array Std.U8 32#usize) :
    ∀ q, AspisV2.aspis_core.field.quintic.gamma_sample_f block = Result.ok q → CanonF q := by
  intro q hq
  have hM : AspisV2.aspis_core.field.quintic.gamma_sample_f.M = 2147483647#u64 := by unfold AspisV2.aspis_core.field.quintic.gamma_sample_f.M; rfl
  have hloop0 : ∀ (lo hi : Array Std.U64 5#usize) (out : Array Std.U32 5#usize) (c : Std.U64) (i : Usize),
      AllP (fun x : Std.U64 => x.val < 2147483647) lo.val →
      AllP (fun x : Std.U64 => x.val < 2147483647) hi.val →
      CanonF out → c.val ≤ 2 → i.val ≤ 5 →
      ∀ r, AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0 lo hi out c i = Result.ok r →
        CanonF r.1 ∧ r.2.val ≤ 2 := by
    intro lo hi out c i hlo hhi hout hc hi_le r hr
    unfold AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0 at hr
    refine loop_wf_post_only
      (fun s : Array Std.U32 5#usize × Std.U64 × Usize => 5 - s.2.2.val)
      (fun s => CanonF s.1 ∧ s.2.1.val ≤ 2 ∧ s.2.2.val ≤ 5)
      (fun r => CanonF r.1 ∧ r.2.val ≤ 2) _ ?_ (out, c, i) ⟨hout, hc, hi_le⟩ r hr
    · rintro ⟨out0, c0, ic⟩ ⟨ho0, hc0, hic⟩
      dsimp only at ho0 hc0 hic
      unfold AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0.body
      rw [hM]
      by_cases hlt : ic.val < 5
      · have hcond : ic < 5#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hmax := usize_max_ge_32
        have hi1 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
          usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
        refine bind_post_only _ (array_index_allP hlo ic) fun x1 hx1 => ?_
        refine bind_post_only _ (array_index_allP hhi ic) fun x2 hx2 => ?_
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
        set s := Std.U64.wrapping_add (Std.U64.wrapping_add x1 x2) c0
        have hs_v : s.val = x1.val + x2.val + c0.val := by
          have h12 : (Std.U64.wrapping_add x1 x2).val = x1.val + x2.val :=
            u64_add_val_of_lt _ _ (by omega)
          change (Std.U64.wrapping_add (Std.U64.wrapping_add x1 x2) c0).val = _; rw [u64_add_val_of_lt _ _ (by rw [h12]; omega), h12]
        have h2m : (Std.U64.wrapping_mul 2#u64 2147483647#u64).val = 4294967294 := by decide
        have hupd_c : ∀ (u : Std.U32), u.val < 2147483647 →
            ∀ a, Array.update out0 ic u = Result.ok a → CanonF a := by
          intro u hu a ha
          have ha' := array_update_allP (allP_iff_getElem?.mpr fun j (y : Std.U32) hy => by
            have hj : j < 5 := by by_contra hge; rw [List.getElem?_eq_none (by rw [out0.property]; simp only [UScalar.ofNatCore_val_eq]; omega)] at hy; cases hy
            have := ho0 j hj; rw [hy] at this; exact this) ic hu a ha
          intro j hj
          cases hg : a.val[j]? with
          | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; rw [a.property] at this; simp only [UScalar.ofNatCore_val_eq] at this; omega
          | some y => simpa [hg] using allP_iff_getElem?.mp ha' j y hg
        have hcast : ∀ (v : Std.U64), v.val < 2147483647 → (UScalar.cast .U32 v).val < 2147483647 := fun v hv => by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 v (by change v.val < 4294967296; omega)]; exact hv
        intro cf hcf
        rcases result_bind_ok_inv hcf with ⟨⟨out1, c1⟩, hbr, hcf⟩
        change Result.ok _ = Result.ok cf at hcf
        rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; rw [hi1]
        split_ifs at hbr with hge2 hge1
        · have hv : (Std.U64.wrapping_sub s (Std.U64.wrapping_mul 2#u64 2147483647#u64)).val < 2147483647 := by
            rw [u64_sub_val_of_le _ _ hge2, h2m]; omega
          rcases result_bind_ok_inv hbr with ⟨a, ha, hbr⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr; rcases hbr with ⟨rfl, rfl⟩
          exact ⟨⟨hupd_c _ (hcast _ hv) a ha, by decide, by omega⟩, by omega⟩
        · have hv : (Std.U64.wrapping_sub s 2147483647#u64).val < 2147483647 := by
            have hlt2 : s.val < 4294967294 := by
              have : ¬ (Std.U64.wrapping_mul 2#u64 2147483647#u64).val ≤ s.val := hge2
              omega
            have hge1' : 2147483647 ≤ s.val := hge1
            rw [u64_sub_val_of_le _ _ hge1]; change s.val - 2147483647 < 2147483647; omega
          rcases result_bind_ok_inv hbr with ⟨a, ha, hbr⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr; rcases hbr with ⟨rfl, rfl⟩
          exact ⟨⟨hupd_c _ (hcast _ hv) a ha, by decide, by omega⟩, by omega⟩
        · have hv : s.val < 2147483647 := by
            have : ¬ (2147483647#u64).val ≤ s.val := hge1
            change ¬ 2147483647 ≤ s.val at this; omega
          rcases result_bind_ok_inv hbr with ⟨a, ha, hbr⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr; rcases hbr with ⟨rfl, rfl⟩
          exact ⟨⟨hupd_c _ (hcast _ hv) a ha, by decide, by omega⟩, by omega⟩
      · have hnot : ¬ (ic < 5#usize) := hlt
        simp only [hnot, ↓reduceIte]
        exact fun _ h => by simp only [Result.ok.injEq] at h; subst h; exact ⟨ho0, hc0⟩
  have hloop1 : ∀ (out : Array Std.U32 5#usize) (c : Std.U64) (i : Usize),
      CanonF out → c.val ≤ 2 → i.val ≤ 5 →
      ∀ r, AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1 out c i = Result.ok r → CanonF r := by
    intro out c i hout hc hi_le r hr
    unfold AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1 at hr
    refine loop_wf_post_only
      (fun s : Array Std.U32 5#usize × Std.U64 × Usize => 5 - s.2.2.val)
      (fun s => CanonF s.1 ∧ s.2.1.val ≤ 2 ∧ s.2.2.val ≤ 5)
      CanonF _ ?_ (out, c, i) ⟨hout, hc, hi_le⟩ r hr
    · rintro ⟨out0, c0, ic⟩ ⟨ho0, hc0, hic⟩
      dsimp only at ho0 hc0 hic
      unfold AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1.body
      rw [hM]
      by_cases hlt : ic.val < 5
      · have hcond : ic < 5#usize := hlt
        simp only [hcond, ↓reduceIte]
        by_cases hgt : c0 > 0#u64
        · simp only [hgt, ↓reduceIte]
          have hmax := usize_max_ge_32
          have hi1 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
            usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
          obtain ⟨x1, hx1_eq, gx1⟩ := arr5_idx_ok out0 ic hlt
          rw [hx1_eq, Aeneas.Std.bind_ok]
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
          have hx1 : x1.val < 2147483647 := by have := ho0 ic.val hlt; rw [gx1] at this; exact this
          set s := Std.U64.wrapping_add (UScalar.cast .U64 x1) c0
          have hs_v : s.val = x1.val + c0.val := by
            have hc64 : (UScalar.cast .U64 x1).val = x1.val := by
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 x1 (by change x1.val < 18446744073709551616; omega)]
            have hlt64 : (UScalar.cast .U64 x1).val + c0.val < 18446744073709551616 := by rw [hc64]; omega
            change (Std.U64.wrapping_add (UScalar.cast .U64 x1) c0).val = _; rw [u64_add_val_of_lt _ _ hlt64, hc64]
          have hupd_c : ∀ (u : Std.U32), u.val < 2147483647 →
              ∀ a, Array.update out0 ic u = Result.ok a → CanonF a := by
            intro u hu a ha
            have ha' := array_update_allP (allP_iff_getElem?.mpr fun j (y : Std.U32) hy => by
              have hj : j < 5 := by by_contra hge; rw [List.getElem?_eq_none (by rw [out0.property]; simp only [UScalar.ofNatCore_val_eq]; omega)] at hy; cases hy
              have := ho0 j hj; rw [hy] at this; exact this) ic hu a ha
            intro j hj
            cases hg : a.val[j]? with
            | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; rw [a.property] at this; simp only [UScalar.ofNatCore_val_eq] at this; omega
            | some y => simpa [hg] using allP_iff_getElem?.mp ha' j y hg
          have hcast : ∀ (v : Std.U64), v.val < 2147483647 → (UScalar.cast .U32 v).val < 2147483647 := fun v hv => by
            rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 v (by change v.val < 4294967296; omega)]; exact hv
          intro cf hcf
          rcases result_bind_ok_inv hcf with ⟨⟨out1, c1⟩, hbr, hcf⟩
          change Result.ok _ = Result.ok cf at hcf
          rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; rw [hi1]
          split_ifs at hbr with hge1
          · have hv : (Std.U64.wrapping_sub s 2147483647#u64).val < 2147483647 := by
              have hge1' : 2147483647 ≤ s.val := hge1
              rw [u64_sub_val_of_le _ _ hge1]; change s.val - 2147483647 < 2147483647; omega
            rcases result_bind_ok_inv hbr with ⟨a, ha, hbr⟩
            simp only [Result.ok.injEq, Prod.mk.injEq] at hbr; rcases hbr with ⟨rfl, rfl⟩
            exact ⟨⟨hupd_c _ (hcast _ hv) a ha, by decide, by omega⟩, by omega⟩
          · have hv : s.val < 2147483647 := by
              have : ¬ (2147483647#u64).val ≤ s.val := hge1
              change ¬ 2147483647 ≤ s.val at this; omega
            rcases result_bind_ok_inv hbr with ⟨a, ha, hbr⟩
            simp only [Result.ok.injEq, Prod.mk.injEq] at hbr; rcases hbr with ⟨rfl, rfl⟩
            exact ⟨⟨hupd_c _ (hcast _ hv) a ha, by decide, by omega⟩, by omega⟩
        · simp only [hgt, ↓reduceIte]
          exact fun _ h => by simp only [Result.ok.injEq] at h; subst h; exact ho0
      · have hnot : ¬ (ic < 5#usize) := hlt
        simp only [hnot, ↓reduceIte]
        exact fun _ h => by simp only [Result.ok.injEq] at h; subst h; exact ho0
  unfold AspisV2.aspis_core.field.quintic.gamma_sample_f at hq
  rw [hM] at hq
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hword : ∀ {β : Type} (s : Result (Slice Std.U8)) (k : Std.U64 → Result β) (y : β),
      (do let s0 ← s; let r0 ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s0
          let a0 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r0
          let i0 ← Aeneas.Std.lift (core.num.U32.from_le_bytes a0)
          let x0 ← Aeneas.Std.lift (UScalar.cast .U64 i0)
          k x0) = Result.ok y →
      ∃ x : Std.U64, x.val ≤ 4294967295 ∧ k x = Result.ok y := by
    intro β s k y h
    rcases hpeel _ _ _ h with ⟨_, _, h⟩; rcases hpeel _ _ _ h with ⟨_, _, h⟩; rcases hpeel _ _ _ h with ⟨a0, _, h⟩
    rcases lift_step_inv _ _ _ h with ⟨i0, rfl, h⟩; rcases lift_step_inv _ _ _ h with ⟨x0, rfl, h⟩
    exact ⟨_, cast_u32_u64_le _, h⟩
  obtain ⟨x0, hx0, hq⟩ := hword _ _ _ hq; obtain ⟨x1, hx1, hq⟩ := hword _ _ _ hq
  obtain ⟨x2, hx2, hq⟩ := hword _ _ _ hq; obtain ⟨x3, hx3, hq⟩ := hword _ _ _ hq
  obtain ⟨x4, hx4, hq⟩ := hword _ _ _ hq; obtain ⟨x5, hx5, hq⟩ := hword _ _ _ hq
  obtain ⟨x6, hx6, hq⟩ := hword _ _ _ hq; obtain ⟨x7, hx7, hq⟩ := hword _ _ _ hq
  have hmul : ∀ (c x : Std.U64), c.val ≤ 5000 → x.val ≤ 4294967295 →
      (Std.U64.wrapping_mul c x).val ≤ c.val * 4294967295 := by
    intro c x hc hx; rw [u64_mul_val_of_lt _ _ (by have := Nat.mul_le_mul hc hx; omega)]; exact Nat.mul_le_mul_left _ hx
  have hadd : ∀ (u v : Std.U64) (bu bv : ℕ), u.val ≤ bu → v.val ≤ bv → bu + bv < 18446744073709551616 →
      (Std.U64.wrapping_add u v).val ≤ bu + bv := by
    intro u v bu bv hu hv hlt; rw [u64_add_val_of_lt _ _ (by omega)]; omega
  have hlin : ∀ {β : Type} (c u x : Std.U64) (bc bu : ℕ) (k : Std.U64 → Result β) (y : β),
      c.val = bc → bc ≤ 5000 → x.val ≤ 4294967295 → u.val ≤ bu → bu + bc * 4294967295 < 18446744073709551616 →
      (do let m ← Aeneas.Std.lift (Std.U64.wrapping_mul c x); let s ← Aeneas.Std.lift (Std.U64.wrapping_add u m); k s) = Result.ok y →
      ∃ s : Std.U64, s.val ≤ bu + bc * 4294967295 ∧ k s = Result.ok y := by
    intro β c u x bc bu k y hcv hc hx hu hlt h
    rcases lift_step_inv _ _ _ h with ⟨m, rfl, h⟩; rcases lift_step_inv _ _ _ h with ⟨s, rfl, h⟩
    refine ⟨_, ?_, h⟩
    have hm := hmul c x (by omega) hx; rw [hcv] at hm
    exact hadd u _ bu (bc * 4294967295) hu hm hlt
  -- Row 0
  obtain ⟨s, hs, hq⟩ := hlin 2#u64 x0 x1 2 4294967295 _ _ rfl (by decide) hx1 hx0 (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 4#u64 s x2 4 _ _ _ rfl (by decide) hx2 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 s x3 8 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 16#u64 s x4 16 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 32#u64 s x5 32 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x6 64 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a8, ha8, hq⟩ := hlin 128#u64 s x7 128 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d0, c0, hd0, hc0, hq⟩ := mersenne_step_u64_bind a8 (by omega) _ _ hq
  -- Row 1
  obtain ⟨s, hs, hq⟩ := hlin 2#u64 c0 x1 2 1000 _ _ rfl (by decide) hx1 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 s x2 8 _ _ _ rfl (by decide) hx2 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 24#u64 s x3 24 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x4 64 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 160#u64 s x5 160 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 384#u64 s x6 384 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a9, ha9, hq⟩ := hlin 896#u64 s x7 896 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d1, c1, hd1, hc1, hq⟩ := mersenne_step_u64_bind a9 (by omega) _ _ hq
  -- Row 2
  obtain ⟨s, hs, hq⟩ := hlin 4#u64 c1 x2 4 10000 _ _ rfl (by decide) hx2 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 24#u64 s x3 24 _ _ _ rfl (by decide) hx3 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 96#u64 s x4 96 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 320#u64 s x5 320 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 960#u64 s x6 960 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a10, ha10, hq⟩ := hlin 2688#u64 s x7 2688 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d2, c2, hd2, hc2, hq⟩ := mersenne_step_u64_bind a10 (by omega) _ _ hq
  -- Row 3
  obtain ⟨s, hs, hq⟩ := hlin 8#u64 c2 x3 8 100000 _ _ rfl (by decide) hx3 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 s x4 64 _ _ _ rfl (by decide) hx4 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 320#u64 s x5 320 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 1280#u64 s x6 1280 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a11, ha11, hq⟩ := hlin 4480#u64 s x7 4480 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d3, c3, hd3, hc3, hq⟩ := mersenne_step_u64_bind a11 (by omega) _ _ hq
  -- Row 4
  obtain ⟨s, hs, hq⟩ := hlin 16#u64 c3 x4 16 100000 _ _ rfl (by decide) hx4 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 160#u64 s x5 160 _ _ _ rfl (by decide) hx5 hs (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 960#u64 s x6 960 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a12, ha12, hq⟩ := hlin 4480#u64 s x7 4480 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d4, c4, hd4, hc4, hq⟩ := mersenne_step_u64_bind a12 (by omega) _ _ hq
  -- Row 5
  obtain ⟨s, hs, hq⟩ := hlin 32#u64 c4 x5 32 100000 _ _ rfl (by decide) hx5 (by omega) (by decide) hq
  obtain ⟨s, hs, hq⟩ := hlin 384#u64 s x6 384 _ _ _ rfl (by decide) hx6 hs (by decide) hq
  obtain ⟨a13, ha13, hq⟩ := hlin 2688#u64 s x7 2688 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d5, c5, hd5, hc5, hq⟩ := mersenne_step_u64_bind a13 (by omega) _ _ hq
  -- Row 6
  obtain ⟨s, hs, hq⟩ := hlin 64#u64 c5 x6 64 100000 _ _ rfl (by decide) hx6 (by omega) (by decide) hq
  obtain ⟨a14, ha14, hq⟩ := hlin 896#u64 s x7 896 _ _ _ rfl (by decide) hx7 hs (by decide) hq
  obtain ⟨d6, c6, hd6, hc6, hq⟩ := mersenne_step_u64_bind a14 (by omega) _ _ hq
  -- Row 7
  obtain ⟨a15, ha15, hq⟩ := hlin 128#u64 c6 x7 128 100000 _ _ rfl (by decide) hx7 (by omega) (by decide) hq
  obtain ⟨d7, d8, hd7, hd8_le, hq⟩ := mersenne_step_u64_bind a15 (by omega) _ _ hq
  have hd8 : d8.val < 2147483647 := by omega
  have hlo : AllP (fun x : Std.U64 => x.val < 2147483647) (Array.make 5#usize [d0, d1, d2, d3, d4]).val := by
    apply array_make_allP; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hhi : AllP (fun x : Std.U64 => x.val < 2147483647) (Array.make 5#usize [d5, d6, d7, d8, 0#u64]).val := by
    apply array_make_allP; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hd5
    · exact hd6
    · exact hd7
    · exact hd8
    · decide
  rcases hpeel _ _ _ hq with ⟨⟨out1, c1⟩, hr0, hq⟩
  have hq0 : CanonF (Array.repeat 5#usize 0#u32) := by
    intro i hi; rcases i with _ | _ | _ | _ | _ | i <;> first | decide | omega
  obtain ⟨hout1, hc1_le⟩ := hloop0 _ _ _ 1#u64 0#usize hlo hhi hq0 (by decide) (by decide) _ hr0
  dsimp only [Aeneas.Std.uncurry] at hq
  split_ifs at hq with hgt
  · rcases hpeel _ _ _ hq with ⟨out2, hout2, hq⟩
    simp only [Result.ok.injEq] at hq; subst hq
    exact hloop1 out1 c1 0#usize hout1 hc1_le (by decide) out2 hout2
  · simp only [Result.ok.injEq] at hq; subst hq; exact hout1

theorem ordinary_sample_g_canon (b0 b1 : Array Std.U8 32#usize) :
    ∀ d, AspisV2.aspis_core.field.decic.ordinary_sample_g b0 b1 = Result.ok d → CanonG d := by
  intro d hd
  unfold AspisV2.aspis_core.field.decic.ordinary_sample_g at hd
  rcases result_bind_ok_inv hd with ⟨q0, h0, hd⟩
  rcases result_bind_ok_inv hd with ⟨q1, h1, hd⟩
  simp only [Result.ok.injEq] at hd; subst hd
  exact ⟨ordinary_sample_f_canon b0 q0 h0, ordinary_sample_f_canon b1 q1 h1⟩

theorem gamma_sample_g_canon (b0 b1 : Array Std.U8 32#usize) :
    ∀ d, AspisV2.aspis_core.field.decic.gamma_sample_g b0 b1 = Result.ok d → CanonG d := by
  intro d hd
  unfold AspisV2.aspis_core.field.decic.gamma_sample_g at hd
  rcases result_bind_ok_inv hd with ⟨q0, h0, hd⟩
  rcases result_bind_ok_inv hd with ⟨q1, h1, hd⟩
  simp only [Result.ok.injEq] at hd; subst hd
  exact ⟨gamma_sample_f_canon b0 q0 h0, ordinary_sample_f_canon b1 q1 h1⟩

theorem TranscriptF5_scalar_f_canon {H : Type} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (self : AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5 H)
    (row : Std.U8) (payload : Slice Std.U8) (nonzero : Bool) :
    ∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f inst self row payload nonzero = Result.ok res →
      CanonF res.1 := by
  intro res hres
  unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f at hres
  rcases result_bind_ok_inv hres with ⟨⟨blk, self1⟩, _, hres⟩
  cases nonzero
  · simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rcases result_bind_ok_inv hres with ⟨q, hq, hres⟩
    simp only [Result.ok.injEq] at hres; subst hres; exact ordinary_sample_f_canon blk q hq
  · simp only [↓reduceIte] at hres
    rcases result_bind_ok_inv hres with ⟨q, hq, hres⟩
    simp only [Result.ok.injEq] at hres; subst hres; exact gamma_sample_f_canon blk q hq

theorem TranscriptF5_scalar_g_canon {H : Type} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (self : AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5 H)
    (row : Std.U8) (payload : Slice Std.U8) (nonzero : Bool) :
    ∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g inst self row payload nonzero = Result.ok res →
      CanonG res.1 := by
  intro res hres
  unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g at hres
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hres
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨⟨_, _⟩, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨b01, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨b11, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  cases nonzero
  · simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rcases hpeel _ _ _ hres with ⟨d, hd, hres⟩
    simp only [Result.ok.injEq] at hres; subst hres
    exact ordinary_sample_g_canon b01 b11 d hd
  · simp only [↓reduceIte] at hres
    rcases hpeel _ _ _ hres with ⟨d, hd, hres⟩
    simp only [Result.ok.injEq] at hres; subst hres
    exact gamma_sample_g_canon b01 b11 d hd

theorem TranscriptF5_sample_affine_g_canon {H : Type} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (self : AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5 H)
    (row : Std.U8) (payload : Slice Std.U8) :
    ∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g inst self row payload = Result.ok res →
      CanonArrG res.1 := by
  have hloop : ∀ (t : H) (buf : Array Std.U8 35#usize) (b0 b1 : Array Std.U8 32#usize)
      (out : Array D 30#usize) (j : Usize),
      CanonArrG out → j.val ≤ 30 →
      ∀ r, AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop inst t buf b0 b1 out j = Result.ok r →
        CanonArrG r.2 := by
    intro t buf b0 b1 out j hout hj
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop
    apply loop_wf_post_only
      (meas := fun s : Array Std.U8 35#usize × Array Std.U8 32#usize × Array Std.U8 32#usize × Array D 30#usize × Usize => 30 - s.2.2.2.2.val)
      (I := fun s => CanonArrG s.2.2.2.1 ∧ s.2.2.2.2.val ≤ 30)
      (Post := fun r : Array Std.U8 35#usize × Array D 30#usize => CanonArrG r.2)
    · rintro ⟨buf0, b00, b10, out0, jc⟩ ⟨ho0, hjc⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body
      have hcols : AspisV2.aspis_r1_cost_probe.f5w24_format.COLS = 30#usize := by unfold AspisV2.aspis_r1_cost_probe.f5w24_format.COLS; rfl
      rw [hcols]
      by_cases hlt : jc.val < 30
      · have hcond : jc < 30#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hmax := usize_max_ge_32
        have hj1 : (Std.Usize.wrapping_add jc 1#usize).val = jc.val + 1 :=
          usize_add_val_of_lt jc 1#usize (by change jc.val + 1 ≤ Usize.max; omega)
        refine bind_triv_only _ fun _ => ?_
        refine bind_triv_only _ fun _ => ?_
        refine bind_triv_only _ fun b01 => ?_
        refine bind_triv_only _ fun _ => ?_
        refine bind_triv_only _ fun b11 => ?_
        refine bind_post_only _ (ordinary_sample_g_canon b01 b11) fun d hd => ?_
        refine bind_post_only _ (array_update_allP ho0 jc hd) fun a ha => ?_
        exact fun _ h => by simp only [Result.ok.injEq] at h; subst h; dsimp only; rw [hj1]; exact ⟨⟨ha, by omega⟩, by omega⟩
      · have hnot : ¬ (jc < 30#usize) := hlt
        simp only [hnot, ↓reduceIte]
        exact fun _ h => by simp only [Result.ok.injEq] at h; subst h; exact ho0
    · exact ⟨hout, hj⟩
  intro res hres
  unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g at hres
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨⟨_, _⟩, _, hres⟩
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hres
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨a1, ha1, hres⟩
  rcases hpeel _ _ _ hres with ⟨⟨_, out1⟩, hlp, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  rcases hpeel _ _ _ hres with ⟨_, _, hres⟩
  simp only [Result.ok.injEq] at hres; subst hres
  have ha1c : CanonArrG a1 :=
    array_update_allP (array_repeat_allP 30#usize Decic_ZERO_canon) 0#usize Decic_ONE_canon a1 ha1
  exact hloop _ _ _ _ a1 1#usize ha1c (by decide) _ hlp

theorem filled_zero_len (n : Usize) (res : alloc.vec.Vec Q)
    (hres : AspisV2.aspis_core.r0.heap.filled
      AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy n
      AspisV2.aspis_core.field.quintic.Quintic.ZERO = Result.ok (core.result.Result.Ok res)) :
    res.val.length = n.val := by
  unfold AspisV2.aspis_core.r0.heap.filled at hres
  cases htr : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new Q) n with
  | vis _ _ => rw [htr] at hres; simp only [Aeneas.Std.bind_vis] at hres; exact False.elim (result_vis_ne_ok hres)
  | div => rw [htr] at hres; simp only [Aeneas.Std.bind_div] at hres; exact False.elim (result_div_ne_ok hres)
  | ret p =>
    rcases p with ⟨r0, out0⟩
    simp only [htr, Aeneas.Std.bind_ok] at hres
    cases r0 with
    | Err _ =>
      simp [core.result.Result.map_err,
        AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hres
    | Ok _ =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at hres
      unfold alloc.vec.Vec.resize at hres
      by_cases hlt : n.val < out0.length
      · simp only [hlt, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hres
        subst hres; simp [alloc.vec.Vec.from_val, List.resize]; omega
      · have hcl : AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone
            AspisV2.aspis_core.field.quintic.Quintic.ZERO = Result.ok AspisV2.aspis_core.field.quintic.Quintic.ZERO := rfl
        simp [hlt, hcl] at hres
        subst hres; simp [alloc.vec.Vec.from_val, List.resize]; omega

theorem toChunksExact_length (d : ℕ) (hd : 0 < d) (l : List Std.U8) :
    (List.toChunksExact d hd l).1.length = l.length / d := by
  induction n : l.length using Nat.strong_induction_on generalizing l with
  | h m ih =>
    unfold List.toChunksExact
    by_cases hlt : l.length < d
    · simp only [hlt, ↓reduceDIte, List.length_nil]
      rw [← n]; exact (Nat.div_eq_of_lt hlt).symm
    · simp only [hlt, ↓reduceDIte, List.length_cons]
      have hdrop : (l.drop d).length = m - d := by simp [n]
      rw [ih (m - d) (by omega) (l.drop d) hdrop]
      have : m = (m - d) + d := by omega
      conv_rhs => rw [this]
      rw [Nat.add_div_right _ hd]

theorem decode_f_slice_ok_canon (bytes : Slice Std.U8) (count : Usize)
    (hcount : 20 * count.val ≤ Usize.max) :
    ∀ v, AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice bytes count = Result.ok (core.result.Result.Ok v) →
      AllP CanonF v.val := by
  have hloop : ∀ (chunks : List (Slice Std.U8)) (rem : Slice Std.U8) (idx : Usize)
      (out : alloc.vec.Vec Q) (bad : Std.U32) (out' : alloc.vec.Vec Q) (bad' : Std.U32),
      out.val.length = idx.val + chunks.length →
      (∀ k < idx.val, ∀ q, out.val[k]? = some q → CanonF q) →
      AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop
        { iter := { chunks, remainder := rem }, count := idx } out bad = Result.ok (out', bad') →
      (bad' &&& 2147483648#u32) = 0#u32 →
      AllP CanonF out'.val := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem idx out bad out' bad' hlen hout hr _
      unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body at hcf
      have hn0 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorChunksExact Std.U8)
          { iter := { chunks := [], remainder := rem }, count := idx } =
          Result.ok (none, { iter := { chunks := [], remainder := rem }, count := idx }) := by unfold core.iter.adapters.enumerate.IteratorEnumerate.next; simp [core.iter.traits.iterator.IteratorChunksExact, core.slice.iter.IteratorChunksExact.next]
      rw [hn0] at hcf
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hcf
      rw [← hcf] at hr_next; dsimp only at hr_next; simp only [Result.ok.injEq, Prod.mk.injEq] at hr_next; rcases hr_next with ⟨rfl, _⟩
      exact allP_iff_getElem?.mpr fun k q hq => hout k (by
        have hk : k < out.val.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq; cases hq
        simp only [List.length_nil, add_zero] at hlen; omega) q hq
    | cons c cs ih =>
      intro rem idx out bad out' bad' hlen hout hr hbad'
      have hmono : ∀ (cs0 : List (Slice Std.U8)) (r0 : Slice Std.U8) (i0 : Usize) (o0 o1 : alloc.vec.Vec Q) (b0 b1 : Std.U32),
          AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop
            { iter := { chunks := cs0, remainder := r0 }, count := i0 } o0 b0 = Result.ok (o1, b1) →
          (b1 &&& 2147483648#u32) = 0#u32 → (b0 &&& 2147483648#u32) = 0#u32 := by
        intro cs0
        induction cs0 with
        | nil =>
          intro r0 i0 o0 o1 b0 b1 hr0 hb1
          unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop at hr0
          rw [loop] at hr0; dsimp only at hr0
          rcases result_bind_ok_inv hr0 with ⟨cf, hcf, hr0_next⟩
          unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body at hcf
          have hn0 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorChunksExact Std.U8)
              { iter := { chunks := [], remainder := r0 }, count := i0 } =
              Result.ok (none, { iter := { chunks := [], remainder := r0 }, count := i0 }) := by unfold core.iter.adapters.enumerate.IteratorEnumerate.next; simp [core.iter.traits.iterator.IteratorChunksExact, core.slice.iter.IteratorChunksExact.next]
          rw [hn0] at hcf
          simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hcf
          rw [← hcf] at hr0_next; dsimp only at hr0_next; simp only [Result.ok.injEq, Prod.mk.injEq] at hr0_next; rcases hr0_next with ⟨_, rfl⟩; exact hb1
        | cons _ _ ih0 =>
          intro r0 i0 o0 o1 b0 b1 hr0 hb1
          unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop at hr0
          rw [loop] at hr0; dsimp only at hr0
          rcases result_bind_ok_inv hr0 with ⟨cf, hcf, hr0_next⟩
          unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body at hcf
          simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.iter.traits.iterator.IteratorChunksExact,
            core.slice.iter.IteratorChunksExact.next,
            Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
          rcases result_bind_ok_inv hcf with ⟨⟨o_e, iter_e⟩, he, hcf⟩
          rcases result_bind_ok_inv he with ⟨i1, _, he⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
          rcases result_bind_ok_inv hcf with ⟨⟨_, _⟩, _, hcf⟩
          change Result.ok _ = Result.ok cf at hcf; rw [Result.ok.injEq] at hcf; rw [← hcf] at hr0_next; dsimp only at hr0_next
          exact (u32_or_high_zero (ih0 r0 _ _ o1 _ b1 hr0_next hb1)).1
      unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop at hr
      rw [loop] at hr; dsimp only at hr
      rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body at hcf
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.iter.traits.iterator.IteratorChunksExact,
        core.slice.iter.IteratorChunksExact.next,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hcf
      rcases result_bind_ok_inv hcf with ⟨⟨o_e, iter_e⟩, he, hcf⟩
      rcases result_bind_ok_inv he with ⟨i1, hi1, he⟩
      simp only [Result.ok.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      have hi1_v : i1.val = idx.val + 1 := by
        simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt,
          UScalar.ofNatCore_val_eq, Result.ofOption] at hi1
        split_ifs at hi1 with hcb
        · simp only [Result.ok.injEq] at hi1; rw [← hi1]; rfl
        · exact absurd hi1 (Ne.symm Aeneas.Std.ok_not_vis)
      rcases result_bind_ok_inv hcf with ⟨z0, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z1, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z2, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z3, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z4, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z5, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z6, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z7, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z8, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z9, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z10, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z11, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z12, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z13, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z14, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z15, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z16, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z17, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨z18, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨z19, _, hcf⟩
      rcases result_bind_ok_inv hcf with ⟨⟨x, back⟩, him, hcf⟩
      change Result.ok _ = Result.ok cf at hcf; rw [Result.ok.injEq] at hcf; rw [← hcf] at hr_next; dsimp only at hr_next
      have hbad1 := hmono cs rem i1 _ out' _ bad' hr_next hbad'
      have hall5 := (u32_or_high_zero hbad1).2
      have h4 := (u32_or_high_zero hall5).2
      have h0123 := (u32_or_high_zero hall5).1
      have h3 := (u32_or_high_zero h0123).2
      have h012 := (u32_or_high_zero h0123).1
      have h2 := (u32_or_high_zero h012).2
      have h01 := (u32_or_high_zero h012).1
      have h1 := (u32_or_high_zero h01).2
      have h0 := (u32_or_high_zero h01).1
      let qnew : Q := Array.make 5#usize [
        core.num.U32.from_le_bytes (Array.make 4#usize [z0, z1, z2, z3]),
        core.num.U32.from_le_bytes (Array.make 4#usize [z4, z5, z6, z7]),
        core.num.U32.from_le_bytes (Array.make 4#usize [z8, z9, z10, z11]),
        core.num.U32.from_le_bytes (Array.make 4#usize [z12, z13, z14, z15]),
        core.num.U32.from_le_bytes (Array.make 4#usize [z16, z17, z18, z19])]
      have hqnew : CanonF qnew := by
        intro k hk
        rcases k with _ | _ | _ | _ | _ | k
        · exact u32_or_add1_high_zero _ h0
        · exact u32_or_add1_high_zero _ h1
        · exact u32_or_add1_high_zero _ h2
        · exact u32_or_add1_high_zero _ h3
        · exact u32_or_add1_high_zero _ h4
        · omega
      have hset := (vec_index_mut_set him).2.2 qnew
      have hlen1 : (back qnew).val.length = i1.val + cs.length := by
        rw [hset, List.length_set]; simp only [List.length_cons] at hlen; omega
      have hout1 : ∀ k < i1.val, ∀ q, (back qnew).val[k]? = some q → CanonF q := by
        intro k hk q hq
        rw [hset] at hq
        by_cases hkeq : k = idx.val
        · subst hkeq
          rw [List.getElem?_set_self (by simp only [List.length_cons] at hlen; omega)] at hq
          cases hq; exact hqnew
        · rw [List.getElem?_set_ne (Ne.symm hkeq)] at hq
          exact hout k (by omega) q hq
      exact ih rem i1 _ _ out' bad' hlen1 hout1 hr_next hbad'
  intro v hv
  unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice at hv
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hv
  have hfb : AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES = 20#usize := by unfold AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES; rfl
  rw [hfb] at hv
  split_ifs at hv with hne
  · simp at hv
  · have hlen_eq : bytes.val.length = (Std.Usize.wrapping_mul count 20#usize).val := by
      rw [Std.Usize.wrapping_mul_val_eq]; simpa using hne
    have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
        (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
      intro α β x f y hxy
      cases hx : x with
      | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
      | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
      | ret a => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩
    rcases hpeel _ _ _ hv with ⟨r0, hr0, hv⟩
    rcases hpeel _ _ _ hv with ⟨r1, hr1, hv⟩
    rcases hpeel _ _ _ hv with ⟨cf, hcf, hv⟩
    cases cf with
    | Break res =>
      cases res with
      | Ok n => cases n
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hv
    | Continue val =>
      have hval_len : val.val.length = count.val := by
        cases r0 with
        | Err _ =>
          simp [core.result.Result.map_err,
            AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once] at hr1
          cases hr1
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        | Ok v0 =>
          simp [core.result.Result.map_err] at hr1; subst hr1
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
          exact filled_zero_len count v0 hr0
      rcases hpeel _ _ _ hv with ⟨ce, hce, hv⟩
      rcases hpeel _ _ _ hv with ⟨iter, hiter, hv⟩
      rcases hpeel _ _ _ hv with ⟨⟨out, bad⟩, hlp, hv⟩
      dsimp only [Aeneas.Std.uncurry] at hv
      try simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
      split_ifs at hv with hbad
      · simp at hv
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hv; subst hv
        have hbad0 : (bad &&& 2147483648#u32) = 0#u32 := by apply UScalar.val_eq_imp; simpa [bne_iff_ne] using hbad
        simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default, Result.ok.injEq] at hiter
        subst hiter
        rcases ce with ⟨ce_ch, ce_rem⟩
        have hce_len : ce_ch.length = count.val := by
          simp only [core.slice.Slice.chunks_exact] at hce
          split_ifs at hce with h0
          · rw [Result.ok.injEq] at hce
            have hch : ce_ch = _ := (congrArg core.slice.iter.ChunksExact.chunks hce).symm
            rw [hch, List.length_map, List.length_attach, toChunksExact_length, hlen_eq,
              usize_mul_val_of_lt count 20#usize (by change count.val * 20 ≤ Usize.max; omega)]
            change (count.val * 20) / 20 = count.val
            exact Nat.mul_div_cancel _ (by decide)
          · exact absurd hce (Ne.symm Aeneas.Std.ok_not_vis)
        exact hloop ce_ch ce_rem 0#usize val 0#u32 out bad (by rw [hval_len, hce_len]; simp)
          (fun k hk => by simp at hk) hlp hbad0

/-! ## Section 2: Unconditional canonicality of `Quintic.mul` and `terminal_f5w24` -/

theorem Quintic_mul_pin8_ok_canon (a b : Q) :
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul a b = Result.ok c → CanonF c := by
  intro c hc
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul at hc
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ u, x = Result.ok u ∧ f u = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret u => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨u, rfl, hxy⟩
  rcases hpeel _ _ _ hc with ⟨c', hc', hret⟩
  simp only [Result.ok.injEq] at hret; subst hret
  rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_Quintic_mul] at hc'
  unfold SolmathFields.quintic.Quintic.mul at hc'
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩; rcases hpeel _ _ _ hc' with ⟨r0, hr0, hc'⟩
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩; rcases hpeel _ _ _ hc' with ⟨r1, hr1, hc'⟩
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩; rcases hpeel _ _ _ hc' with ⟨r2, hr2, hc'⟩
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩; rcases hpeel _ _ _ hc' with ⟨r3, hr3, hc'⟩
  rcases hpeel _ _ _ hc' with ⟨_, _, hc'⟩; rcases hpeel _ _ _ hc' with ⟨r4, hr4, hc'⟩
  simp only [Result.ok.injEq] at hc'; subst hc'
  intro k hk
  rcases k with _ | _ | _ | _ | _ | k
  · exact red1_pin9_canon _ r0 (by rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1]; exact hr0)
  · exact red1_pin9_canon _ r1 (by rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1]; exact hr1)
  · exact red1_pin9_canon _ r2 (by rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1]; exact hr2)
  · exact red1_pin9_canon _ r3 (by rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1]; exact hr3)
  · exact red1_pin9_canon _ r4 (by rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1]; exact hr4)
  · omega

theorem terminal_f5w24_ok_canon
    (pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (claims : Array (Array Q 30#usize) 3#usize) (alpha : Array Q 10#usize) (wide : Array Q 17#usize) :
    ∀ v, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide =
      Result.ok (core.result.Result.Ok v) → CanonF v := by
  intro v hv
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 at hv
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ u, x = Result.ok u ∧ f u = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret u => rw [hx] at hxy; rw [Aeneas.Std.bind_tc_ok] at hxy; exact ⟨u, rfl, hxy⟩
  rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
  rcases hpeel _ _ _ hv with ⟨cf, _, hv⟩
  cases cf with
  | Break res =>
    cases res with
    | Ok n => cases n
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hv
  | Continue _ =>
    rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
    rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
    rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
    rcases hpeel _ _ _ hv with ⟨cf1, _, hv⟩
    cases cf1 with
    | Break res =>
      cases res with
      | Ok n => cases n
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hv
    | Continue _ =>
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨_, _, hv⟩; rcases hpeel _ _ _ hv with ⟨_, _, hv⟩
      rcases hpeel _ _ _ hv with ⟨q8, hq8, hv⟩
      rcases hpeel _ _ _ hv with ⟨q9, hq9, hv⟩
      rcases hpeel _ _ _ hv with ⟨q10, hq10, hv⟩
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hv; subst hv
      exact (Quintic_add_eq_canon q8 q9
        (Quintic_mul_pin8_ok_canon _ _ q8 hq8)
        (Quintic_mul_pin8_ok_canon _ _ q9 hq9)).2 q10 hq10


end V2.NKRefine.FoldpinVerifyCanon
