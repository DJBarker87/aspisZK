import nkwallet.join.ProverBaseNK
import P4.Blocks

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2ProverPin8.aspis_core.field AspisV2ProverPin8.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic AspisV2ProverPin8.aspis_core.field.decic
open V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

/-! ## Prover 256-bit and 512-bit reduction to `F` and `G`

Proves that `AspisV2ProverPin8.aspis_core.field.quintic.ordinary_sample_f` reduces a 256-bit
little-endian block modulo `p^5` into canonical `Quintic` digits matching `RO.reduce sampleBasis`,
and that `ordinary_sample_g` maps two 256-bit blocks (512 bits) to `G = F[Y]/(Y^2 + 1)`.
-/

def sampleBasis : Fin (p^5) ≃ F :=
  (finFunctionFinEquiv (n := 5) (m := p)).symm.trans
    ((Equiv.piCongrRight (fun _ : Fin 5 => (ZMod.finEquiv p).toEquiv)).trans Payload.quinticBasis.symm)

def digits (t : Quintic) : ℕ :=
  (limb t 0).val + p * ((limb t 1).val + p * ((limb t 2).val + p * ((limb t 3).val + p * (limb t 4).val)))

private def P64 : U64 := 2147483647#u64

private def carryStep (a : U64) : U32 × U64 :=
  let h := U64.wrapping_shr a 31#u32
  let t := U64.wrapping_add (a &&& P64) h
  let e := U64.wrapping_shr (U64.wrapping_add t 1#u64) 31#u32
  let d := UScalar.cast .U32 (U64.wrapping_sub t (U64.wrapping_mul e P64))
  let c := U64.wrapping_add h e
  (d, c)

private theorem u64_add_nw (x y : U64) (h : x.val + y.val < 2^64) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_mul_nw (x y : U64) (h : x.val * y.val < 2^64) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_madd_nat (acc c x : U64) (a k : ℕ)
    (ha : acc.val = a) (hc : c.val = k) (h : a + k * x.val < 2^64) :
    (U64.wrapping_add acc (U64.wrapping_mul c x)).val = a + k * x.val := by
  have hm : (U64.wrapping_mul c x).val = k * x.val := by
    rw [u64_mul_nw c x (by rw [hc]; omega), hc]
  rw [u64_add_nw _ _ (by rw [ha, hm]; exact h), ha, hm]

private theorem u64_sub_nw (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  have hx := U64.le_max x
  have he : x.val + (2^64 - y.val) = (x.val - y.val) + 2^64 := by omega
  change (x.val + (2^64 - y.val)) % 2^64 = x.val - y.val
  rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (show x.val - y.val < 2^64 by omega)

private theorem u64_shr31 (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2^31 := by
  change (x.bv >>> (31 % 64)).toNat = x.val / 2^31
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u64_and_P64 (x : U64) : (x &&& P64).val = x.val % 2^31 := by
  have hmask : P64.bv = BitVec.ofNat 64 (2^31 - 1) := by decide
  change (x.bv &&& P64.bv).toNat = x.val % 2^31
  rw [hmask, BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.val &&& (2^31 - 1) = x.val % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod x.val 31

private theorem carryStep_spec (a : U64) (ha : a.val < 2^61) :
    let r := carryStep a
    CanonM31 r.1 ∧ r.2.val < 2^31 ∧ a.val = r.1.val + p * r.2.val := by
  dsimp only [carryStep]
  have hh : (U64.wrapping_shr a 31#u32).val = a.val / 2^31 := u64_shr31 a
  have hlo : (a &&& P64).val = a.val % 2^31 := u64_and_P64 a
  have ht : (U64.wrapping_add (a &&& P64) (U64.wrapping_shr a 31#u32)).val =
      a.val % 2^31 + a.val / 2^31 := by
    rw [u64_add_nw, hlo, hh]; rw [hlo, hh]; omega
  set t := U64.wrapping_add (a &&& P64) (U64.wrapping_shr a 31#u32)
  have ht1 : (U64.wrapping_add t 1#u64).val = t.val + 1 :=
    u64_add_nw t 1#u64 (by change t.val + 1 < 2^64; rw [ht]; omega)
  have he : (U64.wrapping_shr (U64.wrapping_add t 1#u64) 31#u32).val = (t.val + 1) / 2^31 := by
    rw [u64_shr31, ht1]
  set e := U64.wrapping_shr (U64.wrapping_add t 1#u64) 31#u32
  have he_le : e.val ≤ 2 := by rw [he, ht]; omega
  have hmul : (U64.wrapping_mul e P64).val = e.val * (2^31 - 1) := by
    rw [u64_mul_nw]; rfl; change e.val * 2147483647 < 2^64; omega
  have hsub_ge : (U64.wrapping_mul e P64).val ≤ t.val := by
    rw [hmul]; rw [he] at he_le; omega
  have hsub : (U64.wrapping_sub t (U64.wrapping_mul e P64)).val = t.val - e.val * (2^31 - 1) := by
    rw [u64_sub_nw _ _ hsub_ge, hmul]
  have hd_lt : (U64.wrapping_sub t (U64.wrapping_mul e P64)).val < 2^31 - 1 := by
    rw [hsub, he]; omega
  have hd_val : (UScalar.cast .U32 (U64.wrapping_sub t (U64.wrapping_mul e P64))).val =
      t.val - e.val * (2^31 - 1) := by
    have hin : (U64.wrapping_sub t (U64.wrapping_mul e P64)).val < 2 ^ UScalarTy.U32.numBits := by
      change _ < 2^32; omega
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hin, hsub]
  have hc_val : (U64.wrapping_add (U64.wrapping_shr a 31#u32) e).val = a.val / 2^31 + e.val := by
    rw [u64_add_nw, hh]; rw [hh]; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold CanonM31; rw [hd_val]; simp only [p, Nat.reducePow, Nat.reduceSub]; omega
  · rw [hc_val]; omega
  · rw [hd_val, hc_val]; simp only [p, Nat.reducePow, Nat.reduceSub]; omega

private def wordAt (b : Block) (k : ℕ) : U64 :=
  let s := (b.val.drop (4 * k)).take 4
  if h : s.length = 4 then UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.from s h)) else 0#u64

private theorem wordAt_val (b : Block) (k : ℕ) (hk : k < 8) :
    (wordAt b k).val = Payload.word (bytes b.val) (4 * k) := by
  have hb : b.val.length = 32 := b.property
  have hl : ((b.val.drop (4 * k)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop, hb]; omega
  unfold wordAt
  simp only [hl, ↓reduceDIte, U32.cast_U64_val_eq, codec_u32_from_le_bytes, Array.from_val]
  have hbytes : bytes ((b.val.drop (4 * k)).take 4) = ((bytes b.val).drop (4 * k)).take 4 := by
    simp [bytes, List.map_take, List.map_drop]
  rw [hbytes]
  unfold Payload.word
  simp only [List.getElem?_take_of_lt (show 0 < 4 by omega),
    List.getElem?_take_of_lt (show 1 < 4 by omega),
    List.getElem?_take_of_lt (show 2 < 4 by omega),
    List.getElem?_take_of_lt (show 3 < 4 by omega),
    List.getElem?_drop, Nat.add_zero]

private theorem wordAt_lt (b : Block) (k : ℕ) (hk : k < 8) : (wordAt b k).val < 2^32 := by
  have hb : b.val.length = 32 := b.property
  have hl : ((b.val.drop (4 * k)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop, hb]; omega
  unfold wordAt
  simp only [hl, ↓reduceDIte, U32.cast_U64_val_eq]
  exact UScalar.hBounds _

private theorem read_word_parts (b : Block) (k : ℕ) (lo hi : Usize)
    (hlo : lo.val = 4 * k) (hhi : hi.val = 4 * k + 4) (hk : k < 8) :
    ∃ s y,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi} = Result.ok s ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = Result.ok (.Ok y) ∧
      UScalar.cast .U64 (core.num.U32.from_le_bytes y) = wordAt b k := by
  have hb : b.val.length = 32 := b.property
  have hlen : ((b.val.drop lo.val).take 4).length = 4 := by
    rw [List.length_take, List.length_drop, hb]; omega
  have hs : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi} = Result.ok s ∧
      s.val = (b.val.drop lo.val).take 4 := by
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice, Slice.length, List.slice,
      show lo.val ≤ hi.val by omega, show hi.val ≤ 32 by omega,
      show hi.val - lo.val = 4 by omega, hb]
  obtain ⟨s, hs_eq, hs_val⟩ := hs
  have slen : s.val.length = 4 := by rw [hs_val, hlen]
  let y : Array U8 4#usize := Array.from s.val slen
  refine ⟨s, y, hs_eq, ?_, ?_⟩
  · simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, slen, y]
  · have hl : ((b.val.drop (4 * k)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop, hb]; omega
    unfold wordAt
    simp only [hl, ↓reduceDIte]
    congr 2
    apply Aeneas.Std.Array.ext
    simp [y, hs_val, hlo]

private theorem digest_eq_words (b : Block) :
    (value b).val =
      Payload.word (bytes b.val) 0 + 2^32 * (Payload.word (bytes b.val) 4 +
      2^32 * (Payload.word (bytes b.val) 8 + 2^32 * (Payload.word (bytes b.val) 12 +
      2^32 * (Payload.word (bytes b.val) 16 + 2^32 * (Payload.word (bytes b.val) 20 +
      2^32 * (Payload.word (bytes b.val) 24 + 2^32 * Payload.word (bytes b.val) 28)))))) := by
  have h : (value b).val = ∑ i : Fin 32, ((bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
    simp only [value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
  rw [h, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Payload.word, add_zero]
  ring

private def acc0 (x0 x1 x2 x3 x4 x5 x6 x7 : U64) : U64 :=
  ((((((x0.wrapping_add (U64.wrapping_mul 2#u64 x1)).wrapping_add
    (U64.wrapping_mul 4#u64 x2)).wrapping_add (U64.wrapping_mul 8#u64 x3)).wrapping_add
    (U64.wrapping_mul 16#u64 x4)).wrapping_add (U64.wrapping_mul 32#u64 x5)).wrapping_add
    (U64.wrapping_mul 64#u64 x6)).wrapping_add (U64.wrapping_mul 128#u64 x7)

private def acc1 (c0 x1 x2 x3 x4 x5 x6 x7 : U64) : U64 :=
  ((((((c0.wrapping_add (U64.wrapping_mul 2#u64 x1)).wrapping_add
    (U64.wrapping_mul 8#u64 x2)).wrapping_add (U64.wrapping_mul 24#u64 x3)).wrapping_add
    (U64.wrapping_mul 64#u64 x4)).wrapping_add (U64.wrapping_mul 160#u64 x5)).wrapping_add
    (U64.wrapping_mul 384#u64 x6)).wrapping_add (U64.wrapping_mul 896#u64 x7)

private def acc2 (c1 x2 x3 x4 x5 x6 x7 : U64) : U64 :=
  (((((c1.wrapping_add (U64.wrapping_mul 4#u64 x2)).wrapping_add
    (U64.wrapping_mul 24#u64 x3)).wrapping_add (U64.wrapping_mul 96#u64 x4)).wrapping_add
    (U64.wrapping_mul 320#u64 x5)).wrapping_add (U64.wrapping_mul 960#u64 x6)).wrapping_add
    (U64.wrapping_mul 2688#u64 x7)

private def acc3 (c2 x3 x4 x5 x6 x7 : U64) : U64 :=
  ((((c2.wrapping_add (U64.wrapping_mul 8#u64 x3)).wrapping_add
    (U64.wrapping_mul 64#u64 x4)).wrapping_add (U64.wrapping_mul 320#u64 x5)).wrapping_add
    (U64.wrapping_mul 1280#u64 x6)).wrapping_add (U64.wrapping_mul 4480#u64 x7)

private def acc4 (c3 x4 x5 x6 x7 : U64) : U64 :=
  (((c3.wrapping_add (U64.wrapping_mul 16#u64 x4)).wrapping_add
    (U64.wrapping_mul 160#u64 x5)).wrapping_add (U64.wrapping_mul 960#u64 x6)).wrapping_add
    (U64.wrapping_mul 4480#u64 x7)

private theorem acc0_val (x0 x1 x2 x3 x4 x5 x6 x7 : U64)
    (h0 : x0.val < 2^32) (h1 : x1.val < 2^32) (h2 : x2.val < 2^32) (h3 : x3.val < 2^32)
    (h4 : x4.val < 2^32) (h5 : x5.val < 2^32) (h6 : x6.val < 2^32) (h7 : x7.val < 2^32) :
    (acc0 x0 x1 x2 x3 x4 x5 x6 x7).val =
      x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val +
      32 * x5.val + 64 * x6.val + 128 * x7.val := by
  unfold acc0
  have s1 := u64_madd_nat x0 2#u64 x1 x0.val 2 rfl rfl (by omega)
  have s2 := u64_madd_nat _ 4#u64 x2 _ 4 s1 rfl (by omega)
  have s3 := u64_madd_nat _ 8#u64 x3 _ 8 s2 rfl (by omega)
  have s4 := u64_madd_nat _ 16#u64 x4 _ 16 s3 rfl (by omega)
  have s5 := u64_madd_nat _ 32#u64 x5 _ 32 s4 rfl (by omega)
  have s6 := u64_madd_nat _ 64#u64 x6 _ 64 s5 rfl (by omega)
  exact u64_madd_nat _ 128#u64 x7 _ 128 s6 rfl (by omega)

private theorem acc1_val (c0 x1 x2 x3 x4 x5 x6 x7 : U64)
    (hc : c0.val < 2^31) (h1 : x1.val < 2^32) (h2 : x2.val < 2^32) (h3 : x3.val < 2^32)
    (h4 : x4.val < 2^32) (h5 : x5.val < 2^32) (h6 : x6.val < 2^32) (h7 : x7.val < 2^32) :
    (acc1 c0 x1 x2 x3 x4 x5 x6 x7).val =
      c0.val + 2 * x1.val + 8 * x2.val + 24 * x3.val + 64 * x4.val +
      160 * x5.val + 384 * x6.val + 896 * x7.val := by
  unfold acc1
  have s1 := u64_madd_nat c0 2#u64 x1 c0.val 2 rfl rfl (by omega)
  have s2 := u64_madd_nat _ 8#u64 x2 _ 8 s1 rfl (by omega)
  have s3 := u64_madd_nat _ 24#u64 x3 _ 24 s2 rfl (by omega)
  have s4 := u64_madd_nat _ 64#u64 x4 _ 64 s3 rfl (by omega)
  have s5 := u64_madd_nat _ 160#u64 x5 _ 160 s4 rfl (by omega)
  have s6 := u64_madd_nat _ 384#u64 x6 _ 384 s5 rfl (by omega)
  exact u64_madd_nat _ 896#u64 x7 _ 896 s6 rfl (by omega)

private theorem acc2_val (c1 x2 x3 x4 x5 x6 x7 : U64)
    (hc : c1.val < 2^31) (h2 : x2.val < 2^32) (h3 : x3.val < 2^32)
    (h4 : x4.val < 2^32) (h5 : x5.val < 2^32) (h6 : x6.val < 2^32) (h7 : x7.val < 2^32) :
    (acc2 c1 x2 x3 x4 x5 x6 x7).val =
      c1.val + 4 * x2.val + 24 * x3.val + 96 * x4.val +
      320 * x5.val + 960 * x6.val + 2688 * x7.val := by
  unfold acc2
  have s1 := u64_madd_nat c1 4#u64 x2 c1.val 4 rfl rfl (by omega)
  have s2 := u64_madd_nat _ 24#u64 x3 _ 24 s1 rfl (by omega)
  have s3 := u64_madd_nat _ 96#u64 x4 _ 96 s2 rfl (by omega)
  have s4 := u64_madd_nat _ 320#u64 x5 _ 320 s3 rfl (by omega)
  have s5 := u64_madd_nat _ 960#u64 x6 _ 960 s4 rfl (by omega)
  exact u64_madd_nat _ 2688#u64 x7 _ 2688 s5 rfl (by omega)

private theorem acc3_val (c2 x3 x4 x5 x6 x7 : U64)
    (hc : c2.val < 2^31) (h3 : x3.val < 2^32)
    (h4 : x4.val < 2^32) (h5 : x5.val < 2^32) (h6 : x6.val < 2^32) (h7 : x7.val < 2^32) :
    (acc3 c2 x3 x4 x5 x6 x7).val =
      c2.val + 8 * x3.val + 64 * x4.val + 320 * x5.val +
      1280 * x6.val + 4480 * x7.val := by
  unfold acc3
  have s1 := u64_madd_nat c2 8#u64 x3 c2.val 8 rfl rfl (by omega)
  have s2 := u64_madd_nat _ 64#u64 x4 _ 64 s1 rfl (by omega)
  have s3 := u64_madd_nat _ 320#u64 x5 _ 320 s2 rfl (by omega)
  have s4 := u64_madd_nat _ 1280#u64 x6 _ 1280 s3 rfl (by omega)
  exact u64_madd_nat _ 4480#u64 x7 _ 4480 s4 rfl (by omega)

private theorem acc4_val (c3 x4 x5 x6 x7 : U64)
    (hc : c3.val < 2^31) (h4 : x4.val < 2^32) (h5 : x5.val < 2^32)
    (h6 : x6.val < 2^32) (h7 : x7.val < 2^32) :
    (acc4 c3 x4 x5 x6 x7).val =
      c3.val + 16 * x4.val + 160 * x5.val + 960 * x6.val + 4480 * x7.val := by
  unfold acc4
  have s1 := u64_madd_nat c3 16#u64 x4 c3.val 16 rfl rfl (by omega)
  have s2 := u64_madd_nat _ 160#u64 x5 _ 160 s1 rfl (by omega)
  have s3 := u64_madd_nat _ 960#u64 x6 _ 960 s2 rfl (by omega)
  exact u64_madd_nat _ 4480#u64 x7 _ 4480 s3 rfl (by omega)

set_option maxRecDepth 4096 in
private theorem ordinary_sample_f_eval (b : Block) :
    let x0 := wordAt b 0; let x1 := wordAt b 1; let x2 := wordAt b 2; let x3 := wordAt b 3
    let x4 := wordAt b 4; let x5 := wordAt b 5; let x6 := wordAt b 6; let x7 := wordAt b 7
    let a0 := acc0 x0 x1 x2 x3 x4 x5 x6 x7
    let (d0, c0) := carryStep a0
    let a1 := acc1 c0 x1 x2 x3 x4 x5 x6 x7
    let (d1, c1) := carryStep a1
    let a2 := acc2 c1 x2 x3 x4 x5 x6 x7
    let (d2, c2) := carryStep a2
    let a3 := acc3 c2 x3 x4 x5 x6 x7
    let (d3, c3) := carryStep a3
    let a4 := acc4 c3 x4 x5 x6 x7
    let (d4, _) := carryStep a4
    ordinary_sample_f b = Result.ok (Array.make 5#usize [d0, d1, d2, d3, d4]) := by
  obtain ⟨s0, y0, e0, f0, v0⟩ := read_word_parts b 0 0#usize 4#usize rfl rfl (by decide)
  obtain ⟨s1, y1, e1, f1, v1⟩ := read_word_parts b 1 4#usize 8#usize rfl rfl (by decide)
  obtain ⟨s2, y2, e2, f2, v2⟩ := read_word_parts b 2 8#usize 12#usize rfl rfl (by decide)
  obtain ⟨s3, y3, e3, f3, v3⟩ := read_word_parts b 3 12#usize 16#usize rfl rfl (by decide)
  obtain ⟨s4, y4, e4, f4, v4⟩ := read_word_parts b 4 16#usize 20#usize rfl rfl (by decide)
  obtain ⟨s5, y5, e5, f5, v5⟩ := read_word_parts b 5 20#usize 24#usize rfl rfl (by decide)
  obtain ⟨s6, y6, e6, f6, v6⟩ := read_word_parts b 6 24#usize 28#usize rfl rfl (by decide)
  obtain ⟨s7, y7, e7, f7, v7⟩ := read_word_parts b 7 28#usize 32#usize rfl rfl (by decide)
  have hM : ordinary_sample_f.M = P64 := by unfold ordinary_sample_f.M P64; rfl
  rw [ordinary_sample_f]
  simp only [bind_lift, bind_ok, core.result.Result.unwrap, hM,
    e0, f0, v0, e1, f1, v1, e2, f2, v2, e3, f3, v3,
    e4, f4, v4, e5, f5, v5, e6, f6, v6, e7, f7, v7]
  rfl

theorem ordinary_sample_f_mod (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧ digits t = (value b).val % p^5 := by
  have heval := ordinary_sample_f_eval b
  dsimp only at heval
  have hw0 := wordAt_lt b 0 (by decide); have hw1 := wordAt_lt b 1 (by decide)
  have hw2 := wordAt_lt b 2 (by decide); have hw3 := wordAt_lt b 3 (by decide)
  have hw4 := wordAt_lt b 4 (by decide); have hw5 := wordAt_lt b 5 (by decide)
  have hw6 := wordAt_lt b 6 (by decide); have hw7 := wordAt_lt b 7 (by decide)
  set x0 := wordAt b 0; set x1 := wordAt b 1; set x2 := wordAt b 2; set x3 := wordAt b 3
  set x4 := wordAt b 4; set x5 := wordAt b 5; set x6 := wordAt b 6; set x7 := wordAt b 7
  set a0 := acc0 x0 x1 x2 x3 x4 x5 x6 x7
  have ha0 := acc0_val x0 x1 x2 x3 x4 x5 x6 x7 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
  obtain ⟨hd0, hc0, he0⟩ := carryStep_spec a0 (by rw [ha0]; omega)
  set c0 := (carryStep a0).2
  set a1 := acc1 c0 x1 x2 x3 x4 x5 x6 x7
  have ha1 := acc1_val c0 x1 x2 x3 x4 x5 x6 x7 hc0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
  obtain ⟨hd1, hc1, he1⟩ := carryStep_spec a1 (by rw [ha1]; omega)
  set c1 := (carryStep a1).2
  set a2 := acc2 c1 x2 x3 x4 x5 x6 x7
  have ha2 := acc2_val c1 x2 x3 x4 x5 x6 x7 hc1 hw2 hw3 hw4 hw5 hw6 hw7
  obtain ⟨hd2, hc2, he2⟩ := carryStep_spec a2 (by rw [ha2]; omega)
  set c2 := (carryStep a2).2
  set a3 := acc3 c2 x3 x4 x5 x6 x7
  have ha3 := acc3_val c2 x3 x4 x5 x6 x7 hc2 hw3 hw4 hw5 hw6 hw7
  obtain ⟨hd3, hc3, he3⟩ := carryStep_spec a3 (by rw [ha3]; omega)
  set c3 := (carryStep a3).2
  set a4 := acc4 c3 x4 x5 x6 x7
  have ha4 := acc4_val c3 x4 x5 x6 x7 hc3 hw4 hw5 hw6 hw7
  obtain ⟨hd4, _, he4⟩ := carryStep_spec a4 (by rw [ha4]; omega)
  let t := Array.make 5#usize [(carryStep a0).1, (carryStep a1).1, (carryStep a2).1,
    (carryStep a3).1, (carryStep a4).1]
  have hcan : CanonF t := ⟨hd0, hd1, hd2, hd3, hd4⟩
  refine ⟨t, heval, hcan, ?_⟩
  have hval_eq : (value b).val =
      x0.val + 2^32 * (x1.val + 2^32 * (x2.val + 2^32 * (x3.val +
      2^32 * (x4.val + 2^32 * (x5.val + 2^32 * (x6.val + 2^32 * x7.val)))))) := by
    rw [digest_eq_words, wordAt_val b 0 (by decide), wordAt_val b 1 (by decide),
      wordAt_val b 2 (by decide), wordAt_val b 3 (by decide),
      wordAt_val b 4 (by decide), wordAt_val b 5 (by decide),
      wordAt_val b 6 (by decide), wordAt_val b 7 (by decide)]
  have htotal : (value b).val = digits t +
      p^5 * (32 * x5.val + 137438953792 * x6.val + 590295811733095188352 * x7.val +
        (carryStep a4).2.val) := by
    rw [hval_eq]
    rw [ha0] at he0; rw [ha1] at he1; rw [ha2] at he2; rw [ha3] at he3; rw [ha4] at he4
    change _ = (carryStep a0).1.val + p * ((carryStep a1).1.val + p * ((carryStep a2).1.val +
      p * ((carryStep a3).1.val + p * (carryStep a4).1.val))) + _
    simp only [p, Nat.reducePow, Nat.reduceSub] at he0 he1 he2 he3 he4 ⊢
    omega
  have hlt_dig : digits t < p^5 := by
    change (carryStep a0).1.val + p * ((carryStep a1).1.val + p * ((carryStep a2).1.val +
      p * ((carryStep a3).1.val + p * (carryStep a4).1.val))) < p^5
    unfold CanonM31 at hd0 hd1 hd2 hd3 hd4
    simp only [p, Nat.reducePow, Nat.reduceSub] at hd0 hd1 hd2 hd3 hd4 ⊢
    omega
  rw [htotal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_dig]

private theorem basis_value {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

private theorem coordinates_absF (t : Quintic) :
    Payload.quinticBasis (absF t) = fun i : Fin 5 => absM31 (limb t i.val) := by
  apply Payload.quinticBasis.symm.injective
  rw [Equiv.symm_apply_apply, Payload.quinticBasis, basis_value]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
    pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold absF eval5
  simp only [← add_assoc]

theorem basis_digits (t : Quintic) (can : CanonF t) :
    (sampleBasis.symm (absF t)).val = digits t := by
  have e (x : U32) (h : CanonM31 x) : ((ZMod.finEquiv p).symm (absM31 x)).val = x.val := by
    change (absM31 x).val = x.val
    rw [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  obtain ⟨h0, h1, h2, h3, h4⟩ := can
  change (finFunctionFinEquiv (n := 5) (m := p)
    (fun i => (ZMod.finEquiv p).symm (Payload.quinticBasis (absF t) i))).val = _
  rw [coordinates_absF, finFunctionFinEquiv_apply]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Finset.univ_eq_empty, Finset.sum_empty, e _ h0, e _ h1, e _ h2, e _ h3, e _ h4, digits]
  ring

/-- Headline refinement for 256-bit reduction to `F` (`ordinary_sample_f`). -/
theorem ordinary_sample_f_refines (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧
      absF t = RO.reduce sampleBasis (value b) := by
  obtain ⟨t, r, c, e⟩ := ordinary_sample_f_mod b
  refine ⟨t, r, c, sampleBasis.symm.injective ?_⟩
  rw [RO.reduce, Equiv.symm_apply_apply]
  exact Fin.ext ((basis_digits t c).trans e)

/-- Headline refinement for 512-bit reduction to `G` (`ordinary_sample_g`). -/
theorem ordinary_sample_g_refines (b0 b1 : Block) :
    ∃ g, ordinary_sample_g b0 b1 = Result.ok g ∧ CanonG g ∧
      absG g = algebraMap F G (RO.reduce sampleBasis (value b0)) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (value b1)) := by
  obtain ⟨t0, h0, c0, e0⟩ := ordinary_sample_f_refines b0
  obtain ⟨t1, h1, c1, e1⟩ := ordinary_sample_f_refines b1
  refine ⟨{ lo := t0, hi := t1 }, ?_, ⟨c0, c1⟩, ?_⟩
  · simp [ordinary_sample_g, h0, h1]
  · simp [absG, e0, e1]

#print axioms ordinary_sample_f_mod
#print axioms basis_digits
#print axioms ordinary_sample_f_refines
#print axioms ordinary_sample_g_refines

end
end V2.ProverRefine2.NK
