import nkwallet.join.OrdinarySampleNK

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2ProverPin8.aspis_core.field AspisV2ProverPin8.aspis_core.field.quintic
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK V2.ZK.Hybrid.Lazy
noncomputable section

/-! ## Private `F` rejection sampler (`try_sample_f_uniform`, `sample_f_uniform_row`, `derive_f5_column`)

Connects the Aeneas-translated private `F` column sampler directly to
`V2.ZK.draw` (`ZK/Sampler.lean`) and `V2.ZK.Hybrid.Lazy.samplePair` (`P5/RawRows.lean`).
-/

/-- Computable lexicographic `<` on 4-element `U64` arrays, matching Rust's `[u64; 4]::lt`. -/
def lex4U64 (a b : Array U64 4#usize) : Bool :=
  let a0 := (a.val[0]?.getD 0#u64).val
  let a1 := (a.val[1]?.getD 0#u64).val
  let a2 := (a.val[2]?.getD 0#u64).val
  let a3 := (a.val[3]?.getD 0#u64).val
  let b0 := (b.val[0]?.getD 0#u64).val
  let b1 := (b.val[1]?.getD 0#u64).val
  let b2 := (b.val[2]?.getD 0#u64).val
  let b3 := (b.val[3]?.getD 0#u64).val
  decide (a0 < b0 ∨ (a0 = b0 ∧ (a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a3 < b3))))))

/-- Named external stdlib premise for Rust's `<` on `[u64; 4]`
(`core::array::{impl PartialOrd<[u64; 4]> for [u64; 4]}::lt`). -/
def ArrayLtU64Spec : Prop :=
  ∀ a b : Array U64 4#usize,
    Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64 a b =
      Result.ok (lex4U64 a b)

/-- The four little-endian `U64` limbs of `UNIFORM_F_LIMIT_LE_U64` equal `2^256 - 2^256 % p^5`. -/
theorem uniform_f_limit_eq :
    87960930213120 + 2^64 * (30786325559808 + 2^64 * (18446744073709550496 +
      2^64 * 18446744073709551615)) = radix - radix % p^5 := by
  decide

private theorem lex4_iff_u256_lt (x0 x1 x2 x3 y0 y1 y2 y3 : U64) :
    lex4U64 (Array.make 4#usize [x3, x2, x1, x0]) (Array.make 4#usize [y3, y2, y1, y0]) = true ↔
    x0.val + 2^64 * (x1.val + 2^64 * (x2.val + 2^64 * x3.val)) <
    y0.val + 2^64 * (y1.val + 2^64 * (y2.val + 2^64 * y3.val)) := by
  have hx0 := U64.le_max x0; have hx1 := U64.le_max x1
  have hx2 := U64.le_max x2; have hx3 := U64.le_max x3
  have hy0 := U64.le_max y0; have hy1 := U64.le_max y1
  have hy2 := U64.le_max y2; have hy3 := U64.le_max y3
  unfold lex4U64
  simp only [Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    decide_eq_true_eq]
  omega

private theorem digest_eq_u64_limbs (b : Block) (a0 a1 a2 a3 : Array U8 8#usize)
    (h0 : a0.val = (b.val.drop 0).take 8) (h1 : a1.val = (b.val.drop 8).take 8)
    (h2 : a2.val = (b.val.drop 16).take 8) (h3 : a3.val = (b.val.drop 24).take 8) :
    (core.num.U64.from_le_bytes a0).val +
      2^64 * ((core.num.U64.from_le_bytes a1).val +
      2^64 * ((core.num.U64.from_le_bytes a2).val +
      2^64 * (core.num.U64.from_le_bytes a3).val)) = (value b).val := by
  have w_eq (a : Array U8 8#usize) (k : ℕ) (ha : a.val = (b.val.drop (8 * k)).take 8) (hk : k < 4) :
      (core.num.U64.from_le_bytes a).val =
        Payload.word (bytes b.val) (8 * k) + 2^32 * Payload.word (bytes b.val) (8 * k + 4) := by
    rw [codec_u64_from_le_bytes]
    have hba : bytes a.val = ((bytes b.val).drop (8 * k)).take 8 := by
      rw [ha]; simp [bytes, List.map_take, List.map_drop]
    rw [hba]
    unfold Payload.word
    simp only [List.getElem?_take_of_lt (show 0 < 8 by omega),
      List.getElem?_take_of_lt (show 1 < 8 by omega),
      List.getElem?_take_of_lt (show 2 < 8 by omega),
      List.getElem?_take_of_lt (show 3 < 8 by omega),
      List.getElem?_take_of_lt (show 4 < 8 by omega),
      List.getElem?_take_of_lt (show 5 < 8 by omega),
      List.getElem?_take_of_lt (show 6 < 8 by omega),
      List.getElem?_take_of_lt (show 7 < 8 by omega),
      List.getElem?_drop, Nat.add_zero, Nat.add_assoc]
  rw [w_eq a0 0 h0 (by decide), w_eq a1 1 h1 (by decide),
    w_eq a2 2 h2 (by decide), w_eq a3 3 h3 (by decide)]
  have hval : (value b).val = ∑ i : Fin 32, ((bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
    simp only [value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
  rw [hval]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Payload.word, add_zero]
  ring

private theorem read_u64_slice (b : Block) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ 32) (hlen : hi.val - lo.val = 8) :
    ∃ (s : Slice U8) (a : Array U8 8#usize),
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi} = Result.ok s ∧
      core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = Result.ok (.Ok a) ∧
      a.val = (b.val.drop lo.val).take 8 := by
  have hb : b.val.length = 32 := b.property
  have hl : ((b.val.drop lo.val).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hb]; omega
  have hs : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi} = Result.ok s ∧
      s.val = (b.val.drop lo.val).take 8 := by
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice, Slice.length, List.slice, hlo, hhi, hlen, hb]
  obtain ⟨s, hs_eq, hs_val⟩ := hs
  have slen : s.val.length = 8 := by rw [hs_val, hl]
  let a : Array U8 8#usize := Array.from s.val slen
  refine ⟨s, a, hs_eq, ?_, ?_⟩
  · simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, slen, a]
  · simp [a, hs_val]

local instance : NeZero (p^5) := ⟨by unfold p; positivity⟩
local instance : NeZero radix := ⟨by unfold radix; positivity⟩

/-- Headline refinement for `try_sample_f_uniform`: matches `V2.ZK.draw sampleBasis` exactly. -/
theorem try_sample_f_uniform_refines (hlt : ArrayLtU64Spec) (block : Block) :
    ∃ o : Option Quintic,
      f5w24_prover.try_sample_f_uniform block = Result.ok o ∧
      (∀ q, o = some q → CanonF q) ∧
      o.map absF = V2.ZK.draw sampleBasis (value block) := by
  obtain ⟨s3, a3, e3, f3, v3⟩ := read_u64_slice block 24#usize 32#usize (by decide) (by decide) (by decide)
  obtain ⟨s2, a2, e2, f2, v2⟩ := read_u64_slice block 16#usize 24#usize (by decide) (by decide) (by decide)
  obtain ⟨s1, a1, e1, f1, v1⟩ := read_u64_slice block 8#usize 16#usize (by decide) (by decide) (by decide)
  obtain ⟨s0, a0, e0, f0, v0⟩ := read_u64_slice block 0#usize 8#usize (by decide) (by decide) (by decide)
  have hi3 : Array.index_usize f5w24_prover.UNIFORM_F_LIMIT_LE_U64 3#usize =
      Result.ok 18446744073709551615#u64 := by
    unfold f5w24_prover.UNIFORM_F_LIMIT_LE_U64; rfl
  have hi2 : Array.index_usize f5w24_prover.UNIFORM_F_LIMIT_LE_U64 2#usize =
      Result.ok 18446744073709550496#u64 := by
    unfold f5w24_prover.UNIFORM_F_LIMIT_LE_U64; rfl
  have hi1 : Array.index_usize f5w24_prover.UNIFORM_F_LIMIT_LE_U64 1#usize =
      Result.ok 30786325559808#u64 := by
    unfold f5w24_prover.UNIFORM_F_LIMIT_LE_U64; rfl
  have hi0 : Array.index_usize f5w24_prover.UNIFORM_F_LIMIT_LE_U64 0#usize =
      Result.ok 87960930213120#u64 := by
    unfold f5w24_prover.UNIFORM_F_LIMIT_LE_U64; rfl
  set x0 := core.num.U64.from_le_bytes a0
  set x1 := core.num.U64.from_le_bytes a1
  set x2 := core.num.U64.from_le_bytes a2
  set x3 := core.num.U64.from_le_bytes a3
  set flag := lex4U64 (Array.make 4#usize [x3, x2, x1, x0])
    (Array.make 4#usize [18446744073709551615#u64, 18446744073709550496#u64,
      30786325559808#u64, 87960930213120#u64])
  have hcmp : flag = true ↔ (value block).val < radix - radix % p^5 := by
    unfold flag
    rw [lex4_iff_u256_lt, digest_eq_u64_limbs block a0 a1 a2 a3 v0 v1 v2 v3]
    change (value block).val < 87960930213120 + 2^64 * (30786325559808 +
      2^64 * (18446744073709550496 + 2^64 * 18446744073709551615)) ↔ _
    rw [uniform_f_limit_eq]
  obtain ⟨q, hq, hcan, habs⟩ := ordinary_sample_f_refines block
  have hlt_app := hlt (Array.make 4#usize [x3, x2, x1, x0])
    (Array.make 4#usize [18446744073709551615#u64, 18446744073709550496#u64,
      30786325559808#u64, 87960930213120#u64])
  have hrun : f5w24_prover.try_sample_f_uniform block =
      Result.ok (if flag = true then some q else none) := by
    rw [f5w24_prover.try_sample_f_uniform]
    simp only [e3, f3, e2, f2, e1, f1, e0, f0, hi3, hi2, hi1, hi0,
      core.result.Result.unwrap, bind_ok, bind_lift]
    rw [hlt_app, bind_ok]
    change (if flag = true then do let q1 ← ordinary_sample_f block; Result.ok (some q1)
            else Result.ok none) = _
    split_ifs
    · simp only [hq, bind_ok]
    · rfl
  refine ⟨if flag = true then some q else none, hrun, ?_, ?_⟩
  · intro q' hq'
    split_ifs at hq' with h
    · cases hq'; exact hcan
  · unfold V2.ZK.draw
    by_cases h : (value block).val < radix - radix % p^5
    · have hl : flag = true := hcmp.mpr h
      simp only [hl, h, ↓reduceIte, Option.map_some, habs]
      rfl
    · have hl : flag = false := Bool.eq_false_iff.mpr (mt hcmp.mp h)
      simp only [hl, h, ↓reduceIte, Bool.false_eq_true, Option.map_none]

/-- Exact 36-byte first-try input to `sample_f_uniform_row`. -/
def fRowKey0 (col_seed : Block) (row : U32) : Bytes :=
  bytes col_seed.val ++ le32 row.val

/-- Exact 37-byte second-try input to `sample_f_uniform_row`. -/
def fRowKey1 (col_seed : Block) (row : U32) : Bytes :=
  bytes col_seed.val ++ le32 row.val ++ [1]

/-- Headline refinement for `sample_f_uniform_row`: matches `V2.ZK.Hybrid.Lazy.samplePair`,
issuing the 37-byte retry key only on first rejection and returning `Error.Semantic` on
double rejection (discharging the F7 citation check under A1). -/
theorem sample_f_uniform_row_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (col_seed : Block) (row : U32) :
    let b0 := O (fRowKey0 col_seed row)
    let b1 := O (fRowKey1 col_seed row)
    let target := samplePair sampleBasis (value b0, value b1)
    ∃ r : core.result.Result Quintic verifier.Error,
      f5w24_prover.sample_f_uniform_row inst hash col_seed row = Result.ok r ∧
      (∀ v, target = some v → ∃ q, r = .Ok q ∧ CanonF q ∧ absF q = v) ∧
      (target = none → r = .Err verifier.Error.Semantic) := by
  dsimp only
  have hkey0 : keyBytes (Array.to_slice (Array.make 2#usize
      [Array.to_slice col_seed, Array.to_slice (core.num.U32.to_le_bytes row)])) =
      fRowKey0 col_seed row := by
    rw [key_two, Array.val_to_slice, Array.val_to_slice, word_bytes]; rfl
  have hkey1 : keyBytes (Array.to_slice (Array.make 3#usize
      [Array.to_slice col_seed, Array.to_slice (core.num.U32.to_le_bytes row),
       Array.to_slice (Array.make 1#usize [1#u8])])) =
      fRowKey1 col_seed row := by
    have hb1 : byte 1#u8 = 1 := rfl
    rw [key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, word_bytes]
    simp only [fRowKey1, Array.make_val, bytes, List.map_cons, List.map_nil, hb1]
  obtain ⟨o0, ho0, hc0, ha0⟩ := try_sample_f_uniform_refines hlt (O (fRowKey0 col_seed row))
  obtain ⟨o1, ho1, hc1, ha1⟩ := try_sample_f_uniform_refines hlt (O (fRowKey1 col_seed row))
  let res : core.result.Result Quintic verifier.Error :=
    match o0 with
    | some v => .Ok v
    | none => match o1 with
      | some x => .Ok x
      | none => .Err verifier.Error.Semantic
  have hstep : f5w24_prover.sample_f_uniform_row inst hash col_seed row = Result.ok res := by
    rw [f5w24_prover.sample_f_uniform_row]
    simp only [bind_lift, hO.1, hkey0, bind_ok, ho0]
    cases o0 with
    | some v => rfl
    | none =>
      simp only [hkey1, bind_ok, ho1]
      cases o1 <;> rfl
  refine ⟨res, hstep, ?_, ?_⟩
  · intro v hv
    unfold samplePair at hv
    rw [← ha0, ← ha1] at hv
    cases o0 with
    | some q0 =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hv
      exact ⟨q0, rfl, hc0 q0 rfl, hv⟩
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
      cases o1 with
      | some q1 =>
        simp only [Option.map_some, Option.some.injEq] at hv
        exact ⟨q1, rfl, hc1 q1 rfl, hv⟩
      | none => simp at hv
  · intro hnone
    unfold samplePair at hnone
    rw [← ha0, ← ha1] at hnone
    cases o0 with
    | some q0 => simp at hnone
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hnone
      cases o1 with
      | some q1 => simp at hnone
      | none => rfl

/-- Exact column seed input for `derive_f5_column`, matching `P9.Expanders.seedKey`. -/
def fColSeedKey (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8) : Bytes :=
  bytes domain_sep.val ++ bytes nonce.val ++ bytes ctx_bytes.val

/-- Row-wise specification of `derive_f5_column` on a 1,024-row column (`r < 1024`). -/
def colRowDraw (O : Bytes → Block) (col_seed : Block) (r : Fin 1024) : Option F :=
  let u : U32 := UScalar.ofNatCore r.val (by change r.val < 2^32; have := r.isLt; omega)
  samplePair sampleBasis (value (O (fRowKey0 col_seed u)), value (O (fRowKey1 col_seed u)))

private theorem derive_f5_column_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (col_seed : Block) (k : ℕ) :
    ∀ (out : Array Quintic 1024#usize) (row : Usize) (_ : row.val + k = 1024),
    (∀ i : Fin 1024, i.val < row.val →
      ∃ q, out.val[i.val]? = some q ∧ CanonF q ∧ some (absF q) = colRowDraw O col_seed i) →
    ∃ out' row',
      f5w24_prover.derive_f5_column_loop inst hash col_seed out row = Result.ok (out', row') ∧
      row'.val ≤ 1024 ∧
      (row'.val = 1024 ↔ ∀ i : Fin 1024, row.val ≤ i.val → (colRowDraw O col_seed i).isSome) ∧
      (row'.val = 1024 → ∀ i : Fin 1024,
        ∃ q, out'.val[i.val]? = some q ∧ CanonF q ∧ some (absF q) = colRowDraw O col_seed i) := by
  have h1024_val : (1024#usize).val = 1024 := rfl
  induction k with
  | zero =>
    intro out row hrow hprev
    have hr : row = 1024#usize := UScalar.val_eq_imp _ _ (by omega)
    subst hr
    refine ⟨out, 1024#usize, ?_, le_rfl, ?_, ?_⟩
    · unfold f5w24_prover.derive_f5_column_loop
      rw [loop]
      simp [f5w24_prover.derive_f5_column_loop.body]
    · constructor
      · intro _ i hi; have := i.isLt; omega
      · intro _; exact h1024_val
    · intro _ i; exact hprev i (by rw [h1024_val]; exact i.isLt)
  | succ k ih =>
    intro out row hrow hprev
    have hlt_row : row.val < 1024 := by omega
    let idx : Fin 1024 := ⟨row.val, hlt_row⟩
    let u : U32 := UScalar.cast .U32 row
    have hu_eq : u = UScalar.ofNatCore idx.val (by change idx.val < 2^32; omega) := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change row.val < 2^32; omega)]
      rfl
    obtain ⟨r_row, hr_row, hr_some, hr_none⟩ :=
      sample_f_uniform_row_refines inst hash O hO hlt col_seed u
    have hdraw_eq : colRowDraw O col_seed idx =
        samplePair sampleBasis (value (O (fRowKey0 col_seed u)), value (O (fRowKey1 col_seed u))) := by
      simp [colRowDraw, hu_eq]
    cases hd : colRowDraw O col_seed idx with
    | none =>
      have herr := hr_none (hdraw_eq.symm.trans hd)
      rw [herr] at hr_row
      have hr_row' : f5w24_prover.sample_f_uniform_row inst hash col_seed (UScalar.cast .U32 row) =
          Result.ok (.Err verifier.Error.Semantic) := hr_row
      refine ⟨out, row, ?_, by omega, ?_, ?_⟩
      · unfold f5w24_prover.derive_f5_column_loop
        rw [loop]
        simp only [f5w24_prover.derive_f5_column_loop.body, show row < 1024#usize from hlt_row,
          ↓reduceIte, bind_lift, hr_row', bind_ok]
      · constructor
        · intro h1024; omega
        · intro hall; have := hall idx le_rfl; simp [hd] at this
      · intro h1024; omega
    | some v =>
      obtain ⟨q, hq_eq, hq_can, hq_abs⟩ := hr_some v (hdraw_eq.symm.trans hd)
      rw [hq_eq] at hr_row
      have hr_row' : f5w24_prover.sample_f_uniform_row inst hash col_seed (UScalar.cast .U32 row) =
          Result.ok (.Ok q) := hr_row
      have hupd : ∃ out1, Array.update out row q = Result.ok out1 ∧
          out1.val = out.val.set row.val q := by
        have hlen : row.val < out.val.length := by rw [out.property]; exact hlt_row
        simp [Array.update, List.getElem?_eq_getElem hlen]
      obtain ⟨out1, hout1, hout1_val⟩ := hupd
      let row1 := Usize.wrapping_add row 1#usize
      have hrow1_val : row1.val = row.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1 : (1#usize).val = 1 := rfl
        have hmax : (1024 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by omega)
      have hprev1 : ∀ i : Fin 1024, i.val < row1.val →
          ∃ q', out1.val[i.val]? = some q' ∧ CanonF q' ∧ some (absF q') = colRowDraw O col_seed i := by
        intro i hi
        by_cases heq : i.val = row.val
        · have hi_eq : i = idx := Fin.ext heq
          subst hi_eq
          refine ⟨q, ?_, hq_can, by rw [hq_abs, hd]⟩
          rw [hout1_val, List.getElem?_set_self (by rw [out.property]; exact hlt_row)]
        · have hlt' : i.val < row.val := by omega
          obtain ⟨q', hq'1, hq'2, hq'3⟩ := hprev i hlt'
          refine ⟨q', ?_, hq'2, hq'3⟩
          rw [hout1_val, List.getElem?_set_ne (by omega)]; exact hq'1
      obtain ⟨out', row', hrun, hle, hiff, hpost⟩ := ih out1 row1 (by omega) hprev1
      refine ⟨out', row', ?_, hle, ?_, hpost⟩
      · unfold f5w24_prover.derive_f5_column_loop
        rw [loop]
        have hbody : f5w24_prover.derive_f5_column_loop.body inst hash col_seed out row =
            Result.ok (.cont (out1, row1)) := by
          simp only [f5w24_prover.derive_f5_column_loop.body, show row < 1024#usize from hlt_row,
            ↓reduceIte, bind_lift, hr_row', bind_ok, hout1, row1]
        dsimp only
        rw [hbody, bind_ok]
        exact hrun
      · rw [hiff]
        constructor
        · intro hall i hi
          by_cases heq : i.val = row.val
          · have hi_eq : i = idx := Fin.ext heq; rw [hi_eq, hd]; rfl
          · exact hall i (by omega)
        · intro hall i hi
          exact hall i (by omega)

/-- Headline refinement for `derive_f5_column`: hashes `domain_sep ++ nonce ++ ctx_bytes`
for the column seed and draws 1,024 rows matching `samplePair`, returning `Ok` when all rows
succeed. -/
theorem derive_f5_column_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    (∀ i : Fin 1024, (colRowDraw O col_seed i).isSome) →
    ∃ out : Array Quintic 1024#usize,
      f5w24_prover.derive_f5_column inst hash domain_sep nonce ctx_bytes = Result.ok (.Ok out) ∧
      ∀ i : Fin 1024, ∃ q, out.val[i.val]? = some q ∧ CanonF q ∧
        some (absF q) = colRowDraw O col_seed i := by
  dsimp only
  intro hall
  let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
  have hseed : keyBytes (Array.to_slice (Array.make 3#usize
      [domain_sep, Array.to_slice nonce, ctx_bytes])) = fColSeedKey domain_sep nonce ctx_bytes := by
    rw [key_three, Array.val_to_slice]; rfl
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨out', row', hrun, _, hiff, hpost⟩ := derive_f5_column_loop_refines inst hash O hO hlt
    col_seed 1024 (Array.repeat 1024#usize Quintic.ZERO) 0#usize rfl (fun i hi => by omega)
  have hr1024 : row'.val = 1024 := hiff.mpr (fun i _ => hall i)
  refine ⟨out', ?_, hpost hr1024⟩
  rw [f5w24_prover.derive_f5_column]
  simp only [bind_lift, hO.1, hseed, bind_ok]
  have hrun' : f5w24_prover.derive_f5_column_loop inst hash (O (fColSeedKey domain_sep nonce ctx_bytes))
      (Array.repeat 1024#usize Quintic.ZERO) 0#usize = Result.ok (out', row') := hrun
  rw [hrun', bind_ok]
  have heq : row' = 1024#usize := UScalar.val_eq_imp row' 1024#usize hr1024
  simp [heq]

/-- Failure branch of `derive_f5_column`: if any row double-rejects, returns `Error.Semantic`. -/
theorem derive_f5_column_fails {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    (∃ i : Fin 1024, colRowDraw O col_seed i = none) →
    f5w24_prover.derive_f5_column inst hash domain_sep nonce ctx_bytes =
      Result.ok (.Err verifier.Error.Semantic) := by
  dsimp only
  rintro ⟨ibad, hbad⟩
  let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
  have hseed : keyBytes (Array.to_slice (Array.make 3#usize
      [domain_sep, Array.to_slice nonce, ctx_bytes])) = fColSeedKey domain_sep nonce ctx_bytes := by
    rw [key_three, Array.val_to_slice]; rfl
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨out', row', hrun, _, hiff, _⟩ := derive_f5_column_loop_refines inst hash O hO hlt
    col_seed 1024 (Array.repeat 1024#usize Quintic.ZERO) 0#usize rfl (fun i hi => by omega)
  have hrne : row' ≠ 1024#usize := by
    intro heq
    have h1024 : row'.val = 1024 := by rw [heq]; rfl
    have := hiff.mp h1024 ibad (Nat.zero_le _)
    change (colRowDraw O (O (fColSeedKey domain_sep nonce ctx_bytes)) ibad).isSome = true at this
    rw [hbad] at this
    simp at this
  rw [f5w24_prover.derive_f5_column]
  simp only [bind_lift, hO.1, hseed, bind_ok]
  have hrun' : f5w24_prover.derive_f5_column_loop inst hash (O (fColSeedKey domain_sep nonce ctx_bytes))
      (Array.repeat 1024#usize Quintic.ZERO) 0#usize = Result.ok (out', row') := hrun
  rw [hrun', bind_ok]
  change (if (row' != 1024#usize) = true
          then Result.ok (core.result.Result.Err verifier.Error.Semantic)
          else Result.ok (core.result.Result.Ok out')) = _
  simp only [bne_iff_ne, ne_eq, hrne, not_false_eq_true, ↓reduceIte]

#print axioms uniform_f_limit_eq
#print axioms try_sample_f_uniform_refines
#print axioms sample_f_uniform_row_refines
#print axioms derive_f5_column_refines
#print axioms derive_f5_column_fails

end
end V2.ProverRefine2.NK
