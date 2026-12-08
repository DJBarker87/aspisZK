import AspisRRPageOut2SqDead

/-!
# AspisRRPageOut2LeafDead — Unconditional Deadness of All 66 Salted Leaf Queries (`kLive`: 150 → 84)

In `one_tx::verify_hooked`, `canonical_scan(proof)?` runs BEFORE any oracle query.
When `canonical_scan(proof)` succeeds (`ok (Ok ())`), for every `i < 22`, `scan_opening(opening(proof, i))`
succeeds, which checks:
- `scan_slot_base(q, 0)` at `l = 7`: `M31::from_le_bytes(q[28..32]) = some _`, so `q[31] < 128` → `LabelDead (q[0..480])` (Tree 0, C1);
- `scan_slot(q, 0)`: `QM31::from_le_bytes(q[496..512]) = some _`, so `q[511] < 128` → `LabelDead (q[480..608])` (Tree 1, C2);
- `echeck(q[672..800], false)`: first 32-byte chunk `WideExact::from_le_bytes(q[672..704]) = some _`, so `q[703] < 128` → `LabelDead (q[672..800])` (Tree 2, Folded).

Moreover, `merged_keys(&p.queries, folded)` produces a 22-element `Array U64 22#usize` whose every
element `k` satisfies `(k &&& 255#u64).val < 22`. Hence every `batch_leaf` call in `merged_merkle`
hashes an opening `opening(proof, pos)` with `pos < 22`, whose payload satisfies `LabelDead`, so
every Class `L` query is `DeadAddr NodeDec` (`qSaltedLeafAddress_dead`).

This eliminates all 66 Class `L` queries unconditionally on every input, lowering the unconditional
non-dead count of `one_tx::verify_unobserved` from `108` to `42` and of `one_tx::pack + one_tx::verify_unobserved` from
`150` to `84` (`42` in `pack` + `42` in `verify_unobserved`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2LeafDead

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Glue PTOP.R2L.FixQuick PTOP.R2L.Fix32Core
open AspisV8R19.SourceDuplexStep (State bytes)
open AspisRR.RealNativeDead (DeadAddr LabelDead labelDead_of_lt)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRRPageOut2QClass (QBytes Hash isNonDead qSaltedLeafAddress_dead)
open AspisRRPageOut2SqDead
open ManySpend.TraceFold (evalProgram)
open ManySpend.FiniteTree (queries)
open core.ops.control_flow (ControlFlow)

private abbrev AnyQ : QBytes → Prop := fun _ => True

/-! ## 1. Little-Endian M31 Canonicality (`< P` ⇒ MSB byte `< 128`) -/

private theorem u32_from_le_bytes_byte3_lt_128 (a : Array U8 4#usize)
    (h : (core.num.U32.from_le_bytes a).val < aspis_core.field.P.val) :
    (a.val[3]'(by simp)).val < 128 := by
  have hP : aspis_core.field.P.val = 2147483647 := by
    unfold aspis_core.field.P; decide
  rw [hP] at h
  have hbit31 : (core.num.U32.from_le_bytes a).bv[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]
    have hlt : (core.num.U32.from_le_bytes a).bv.toNat < 2 ^ 31 := by
      change (core.num.U32.from_le_bytes a).val < 2 ^ 31; omega
    exact Nat.testBit_lt_two_pow hlt
  have hbyte3 : (a.val[3]'(by simp)).bv[7] = false := by
    rw [← hbit31]
    unfold core.num.U32.from_le_bytes
    rw [BitVec.getElem_cast, ← getElem!_pos _ 31 (by simp), BitVec.fromLEBytes_getElem!]
    change (a.val[3]'(by simp)).bv[7] = Byte.testBit (List.map U8.bv a.val)[3]! 7
    have h3 : (List.map U8.bv a.val)[3]! = (a.val[3]'(by simp)).bv := by
      rw [getElem!_pos _ 3 (by simp), List.getElem_map]
    rw [h3]; rfl
  by_contra hge
  have hb3 : (a.val[3]'(by simp)).bv.toNat ≥ 128 := by
    change (a.val[3]'(by simp)).val ≥ 128; omega
  have hb3lt : (a.val[3]'(by simp)).bv.toNat < 256 := (a.val[3]'(by simp)).bv.isLt
  have htb : (a.val[3]'(by simp)).bv.toNat.testBit 7 = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (a.val[3]'(by simp)).bv.toNat / 2 ^ 7 = 1 := by omega
    rw [this]; decide
  rw [BitVec.getElem_eq_testBit_toNat] at hbyte3
  exact Bool.noConfusion (hbyte3.symm.trans htb)

private theorem m31_from_le_bytes_some_byte3 (a : Array U8 4#usize) (v : aspis_core.field.M31)
    (h : aspis_core.field.M31.from_le_bytes a = ok (some v)) :
    (a.val[3]'(by simp)).val < 128 := by
  unfold aspis_core.field.M31.from_le_bytes at h
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h
  by_cases hge : core.num.U32.from_le_bytes a ≥ aspis_core.field.P
  · rw [if_pos hge] at h
    exact absurd (res_ok_inj h) (by simp)
  · rw [if_neg hge] at h
    have hlt : (core.num.U32.from_le_bytes a).val < aspis_core.field.P.val := by
      have : ¬ (aspis_core.field.P.val ≤ (core.num.U32.from_le_bytes a).val) := hge
      omega
    exact u32_from_le_bytes_byte3_lt_128 a hlt

private theorem try_from_slice_array4_ok (s : Slice U8) (a : Array U8 4#usize)
    (h : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (core.result.Result.Ok a)) :
    a.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at h
  split at h
  · rename_i hlen
    have heq := res_ok_inj h
    cases heq
    simp
  · exact absurd (res_ok_inj h) (by simp)

private theorem slice_index_range_getElem (s : Slice U8) (lo hi : Usize) (sub : Slice U8)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := lo, «end» := hi } = ok sub) :
    sub.val = (s.val.drop lo.val).take (hi.val - lo.val) ∧ hi.val ≤ s.val.length ∧ lo.val ≤ hi.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hcond
    have hs := (res_ok_inj h).symm
    subst hs
    refine ⟨?_, hcond.2, hcond.1⟩
    simp [List.slice]
  · simp at h

private theorem slice_index_rangeTo_getElem (s : Slice U8) (hi : Usize) (sub : Slice U8)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := hi } = ok sub) :
    sub.val = s.val.take hi.val ∧ hi.val ≤ s.val.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rename_i hcond
    have hs := (res_ok_inj h).symm
    subst hs
    refine ⟨?_, hcond⟩
    simp [List.slice]
  · simp at h

private theorem cm31_from_le_bytes_some_byte7 (s : Slice U8) (v : aspis_core.field.CM31)
    (h : aspis_core.field.CM31.from_le_bytes s = ok (some v)) :
    ∃ hlen : 8 ≤ s.val.length, (s.val[7]'(by omega)).val < 128 := by
  unfold aspis_core.field.CM31.from_le_bytes at h
  obtain ⟨s0, _, h⟩ := res_bind_eq_ok h
  obtain ⟨r0, _, h⟩ := res_bind_eq_ok h
  cases r0 with
  | Err _ => exact absurd (res_ok_inj h) (by simp)
  | Ok a0 =>
    obtain ⟨o0, _, h⟩ := res_bind_eq_ok h
    cases o0 with
    | none => exact absurd (res_ok_inj h) (by simp)
    | some _ =>
      obtain ⟨s1, hs1, h⟩ := res_bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := res_bind_eq_ok h
      cases r1 with
      | Err _ => exact absurd (res_ok_inj h) (by simp)
      | Ok a1 =>
        obtain ⟨o1, ho1, h⟩ := res_bind_eq_ok h
        cases o1 with
        | none => exact absurd (res_ok_inj h) (by simp)
        | some v1 =>
          have hb3 := m31_from_le_bytes_some_byte3 a1 v1 ho1
          have ha1 := try_from_slice_array4_ok s1 a1 hr1
          obtain ⟨hs1v, hle, _⟩ := slice_index_range_getElem s 4#usize 8#usize s1 hs1
          refine ⟨by simpa using hle, ?_⟩
          have hle8 : 8 ≤ s.val.length := by simpa using hle
          have hs1v' : s1.val = (s.val.drop 4).take 4 := by simpa using hs1v
          have heq : a1.val[3]'(by simp) = s.val[7]'(by omega) := by
            simp only [ha1, hs1v', List.getElem_take, List.getElem_drop]
          rw [← heq]; exact hb3

private theorem qm31_from_le_bytes_some_byte15 (s : Slice U8) (v : aspis_core.field.QM31)
    (h : aspis_core.field.QM31.from_le_bytes s = ok (some v)) :
    ∃ hlen : 16 ≤ s.val.length, (s.val[15]'(by omega)).val < 128 := by
  unfold aspis_core.field.QM31.from_le_bytes at h
  obtain ⟨s0, _, h⟩ := res_bind_eq_ok h
  obtain ⟨o0, _, h⟩ := res_bind_eq_ok h
  cases o0 with
  | none => exact absurd (res_ok_inj h) (by simp)
  | some _ =>
    obtain ⟨s1, hs1, h⟩ := res_bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := res_bind_eq_ok h
    cases o1 with
    | none => exact absurd (res_ok_inj h) (by simp)
    | some v1 =>
      obtain ⟨_, hb7⟩ := cm31_from_le_bytes_some_byte7 s1 v1 ho1
      obtain ⟨hs1v, hle, _⟩ := slice_index_range_getElem s 8#usize 16#usize s1 hs1
      refine ⟨by simpa using hle, ?_⟩
      have hle16 : 16 ≤ s.val.length := by simpa using hle
      have hs1v' : s1.val = (s.val.drop 8).take 8 := by simpa using hs1v
      have heq : s1.val[7]'(by simp [hs1v']; omega) = s.val[15]'(by omega) := by
        simp only [hs1v', List.getElem_take, List.getElem_drop]
      rw [← heq]; exact hb7

private theorem wide_exact_from_limbs_some_limb7 (limbs : Array U32 8#usize)
    (v : aspis_core.field.wide_exact.WideExact)
    (h : aspis_core.field.wide_exact.WideExact.from_limbs limbs = ok (some v)) :
    (limbs.val[7]'(by simp)).val < aspis_core.field.P.val := by
  unfold aspis_core.field.wide_exact.WideExact.from_limbs at h
  obtain ⟨i0, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h0
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i1, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h1
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i2, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h2
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i3, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h3
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i4, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h4
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i5, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h5
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i6, _, h⟩ := res_bind_eq_ok h
  split_ifs at h with h6
  · exact absurd (res_ok_inj h) (by simp)
  obtain ⟨i7, hi7, h⟩ := res_bind_eq_ok h
  split_ifs at h with h7
  · exact absurd (res_ok_inj h) (by simp)
  have hval : i7 = limbs.val[7]'(by simp) := by
    simp only [Array.index_usize, Slice.index_usize] at hi7
    split at hi7
    · simp at hi7
    · rename_i x hx
      have h7 : limbs.val[7]? = some x := by simpa [Array.to_slice] using hx
      have hget := (List.getElem?_eq_some_iff.mp h7).2
      rw [← res_ok_inj hi7, hget]
  rw [← hval]
  have : ¬ (aspis_core.field.P.val ≤ i7.val) := h7
  omega

private theorem slice_index_usize_ok (s : Slice U8) (k : Usize) (b : U8)
    (h : Slice.index_usize s k = ok b) :
    ∃ hk : k.val < s.val.length, b = s.val[k.val]'hk := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i x hx
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hk, by rw [← res_ok_inj h, hget]⟩

private theorem wide_exact_from_le_bytes_some_byte31 (s : Slice U8)
    (v : aspis_core.field.wide_exact.WideExact)
    (h : aspis_core.field.wide_exact.WideExact.from_le_bytes s = ok (some v)) :
    ∃ hlen : 32 ≤ s.val.length, (s.val[31]'(by omega)).val < 128 := by
  unfold aspis_core.field.wide_exact.WideExact.from_le_bytes at h
  dsimp only at h
  split_ifs at h with hne
  · exact absurd (res_ok_inj h) (by simp)
  · have hlen : s.val.length = 32 := by
      have hbl : aspis_core.field.wide_exact.WideExact.BYTE_LEN.val = 32 := by
        unfold aspis_core.field.wide_exact.WideExact.BYTE_LEN; decide
      have : s.len.val = 32 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hne)
        simpa [hbl] using congrArg UScalar.val this
      simpa [Slice.len] using this
    refine ⟨by omega, ?_⟩
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h; obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨_, _, h⟩ := res_bind_eq_ok h
    obtain ⟨i36, _, h⟩ := res_bind_eq_ok h; obtain ⟨i37, _, h⟩ := res_bind_eq_ok h
    obtain ⟨i38, _, h⟩ := res_bind_eq_ok h; obtain ⟨i39, hi39, h⟩ := res_bind_eq_ok h
    obtain ⟨i40, hi40, h⟩ := res_bind_eq_ok h
    have hi40' := q_res_lift_eq_ok hi40; subst hi40'
    have h7 := wide_exact_from_limbs_some_limb7 _ v h
    have hlt := u32_from_le_bytes_byte3_lt_128 (Array.make 4#usize [i36, i37, i38, i39]) (by
      simpa [Array.make] using h7)
    obtain ⟨_, hi39_eq⟩ := slice_index_usize_ok s 31#usize i39 hi39
    rw [hi39_eq] at hlt
    exact hlt

private theorem loop_step_1 {α δ : Type} (f : α → Result (Aeneas.Std.ControlFlow α δ)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

/-! ## 2. `canonical_scan` ⇒ `LabelDead` on All 22 Openings × 3 Trees -/

/-- Property on an 832-byte opening `q` guaranteeing `LabelDead` for all three trees:
C1 (`q[0..480]`, byte 31), C2 (`q[480..608]`, byte 511), Folded (`q[672..800]`, byte 703). -/
def OpeningLabelDead (q : Slice U8) : Prop :=
  ∃ h : 800 ≤ q.val.length,
    (q.val[31]'(by omega)).val < 128 ∧
    (q.val[511]'(by omega)).val < 128 ∧
    (q.val[703]'(by omega)).val < 128

private theorem scan_slot_base_loop_ok_byte31 (platform : I1.PlatformWord64) (q : Slice U8) :
    ∀ (rem : Nat) (s : Usize),
      s.val + rem = 26 → s.val ≤ 7 →
      verifier.candidate.scan_slot_base_loop { start := s, «end» := 26#usize } q 0#usize =
        ok (core.result.Result.Ok ()) →
      ∃ hlen : 32 ≤ q.val.length, (q.val[31]'(by omega)).val < 128 := by
  intro rem
  induction rem with
  | zero => intro s hs hle; omega
  | succ m ih =>
    intro s hs hle hloop
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 26#usize (by simp; omega) (by simp)
    unfold verifier.candidate.scan_slot_base_loop at hloop
    rw [loop_step_1] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.scan_slot_base_loop.body at hbody
    simp only [Aeneas.Std.lift, bind_tc_eq, hnext, bind_ok] at hbody
    obtain ⟨s1, hs1, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨r, hr, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨a, ha, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨o1, ho1, hbody⟩ := res_bind_eq_ok hbody
    cases o1 with
    | none =>
      have hcf := (res_ok_inj hbody).symm; subst hcf
      exact absurd (res_ok_inj hcont) (by simp)
    | some v =>
      have hcf := (res_ok_inj hbody).symm; subst hcf
      by_cases hs7 : s.val = 7
      · have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
        have hpow : 1000 < 2 ^ UScalarTy.Usize.numBits :=
          lt_of_lt_of_le (by decide : 1000 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb)
        have hmul0 : (Std.Usize.wrapping_mul 0#usize 120#usize).val = 0 := by
          have h1 : (Std.Usize.wrapping_mul 0#usize 120#usize).val =
              ((0#usize).val * (120#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
            BitVec.toNat_mul (0#usize).bv (120#usize).bv
          simp [h1]
        have hmuls : (Std.Usize.wrapping_mul s 4#usize).val = 28 := by
          have h1 : (Std.Usize.wrapping_mul s 4#usize).val =
              (s.val * (4#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
            BitVec.toNat_mul s.bv (4#usize).bv
          rw [h1, hs7, show (4#usize).val = 4 by simp, Nat.mod_eq_of_lt (by omega)]
        have hi2v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 120#usize)
            (Std.Usize.wrapping_mul s 4#usize)).val = 28 := by
          have h1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 120#usize)
              (Std.Usize.wrapping_mul s 4#usize)).val =
              ((Std.Usize.wrapping_mul 0#usize 120#usize).val + (Std.Usize.wrapping_mul s 4#usize).val) %
                2 ^ UScalarTy.Usize.numBits :=
            BitVec.toNat_add _ _
          rw [h1, hmul0, hmuls, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hi6v : (Std.Usize.wrapping_add
            (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 120#usize)
              (Std.Usize.wrapping_mul s 4#usize)) 4#usize).val = 32 := by
          have h1 : (Std.Usize.wrapping_add
              (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 120#usize)
                (Std.Usize.wrapping_mul s 4#usize)) 4#usize).val =
              ((Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 120#usize)
                (Std.Usize.wrapping_mul s 4#usize)).val + (4#usize).val) %
                2 ^ UScalarTy.Usize.numBits :=
            BitVec.toNat_add _ _
          rw [h1, hi2v, show (4#usize).val = 4 by simp, Nat.mod_eq_of_lt (by omega)]
        cases r with
        | Err _ => simp [core.result.Result.unwrap] at ha
        | Ok a' =>
          simp only [core.result.Result.unwrap] at ha
          have ha_eq := res_ok_inj ha; subst ha_eq
          have ha' := try_from_slice_array4_ok s1 a' hr
          obtain ⟨hs1v, hle32, _⟩ := slice_index_range_getElem q _ _ s1 hs1
          rw [hi2v, hi6v] at hs1v
          rw [hi6v] at hle32
          have hb3 := m31_from_le_bytes_some_byte3 a' v ho1
          refine ⟨hle32, ?_⟩
          have heq : a'.val[3]'(by simp) = q.val[31]'(by omega) := by
            simp only [ha', hs1v, List.getElem_take, List.getElem_drop]
          rw [← heq]; exact hb3
      · exact ih s' (by omega) (by omega) hcont

private theorem toChunksExact_cons {α : Type} (n : Nat) (hn : 0 < n) (l : List α) (hle : n ≤ l.length) :
    (List.toChunksExact n hn l).1 = l.take n :: (List.toChunksExact n hn (l.drop n)).1 := by
  rw [List.toChunksExact]
  split
  · omega
  · rfl

private theorem echeck_ok_byte31 (s : Slice U8) (h32 : 32 ≤ s.val.length)
    (h : verifier.echeck s false = ok (core.result.Result.Ok ())) :
    (s.val[31]'(by omega)).val < 128 := by
  unfold verifier.echeck at h
  obtain ⟨iter, hiter, hloop⟩ := res_bind_eq_ok h
  unfold verifier.echeck_loop at hloop
  rw [loop_step_1] at hloop
  obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
  unfold verifier.echeck_loop.body at hbody
  obtain ⟨⟨o, iter1⟩, hnext, hbody⟩ := res_bind_eq_ok hbody
  unfold core.slice.iter.IteratorChunksExact.next at hnext
  have hiter_eq : iter.chunks.map (fun x => x.val) =
      (List.toChunksExact (32#usize).val (by simp) s.val).1 := by
    unfold core.slice.Slice.chunks_exact at hiter
    have hiter' := (res_ok_inj hiter).symm
    subst hiter'
    simp [List.map_map, Function.comp_def]
  cases hch : iter.chunks with
  | nil =>
    exfalso
    rw [hch, List.map_nil, toChunksExact_cons (32#usize).val (by simp) s.val (by simpa using h32)] at hiter_eq
    cases hiter_eq
  | cons hd tl =>
    rw [hch] at hnext
    have hnext' := Prod.mk.inj (res_ok_inj hnext)
    have ho : o = some hd := hnext'.1.symm
    subst ho
    have hhd : hd.val = s.val.take 32 := by
      rw [hch, List.map_cons, toChunksExact_cons (32#usize).val (by simp) s.val (by simpa using h32)] at hiter_eq
      simpa using (List.cons.inj hiter_eq).1
    obtain ⟨o1, ho1, hbody⟩ := res_bind_eq_ok hbody
    cases o1 with
    | none =>
      have hcf := (res_ok_inj hbody).symm; subst hcf
      exact absurd (res_ok_inj hcont) (by simp)
    | some v =>
      obtain ⟨_, hb31⟩ := wide_exact_from_le_bytes_some_byte31 hd v ho1
      have heq31 : hd.val[31]'(by omega) = s.val[31]'(by omega) := by
        simp only [hhd, List.getElem_take]
      rw [← heq31]; exact hb31

private theorem scan_opening_ok_labelDead (platform : I1.PlatformWord64) (q : Slice U8)
    (h : verifier.candidate.scan_opening q = ok (core.result.Result.Ok ())) :
    OpeningLabelDead q := by
  unfold verifier.candidate.scan_opening at h
  obtain ⟨r0, hr0, h⟩ := res_bind_eq_ok h
  obtain ⟨cf0, hcf0, h⟩ := res_bind_eq_ok h
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok inf => cases inf
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
  | Continue _ =>
    have hr0_ok : r0 = core.result.Result.Ok () := by
      cases r0 with
      | Ok _ => rfl
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
    subst hr0_ok
    have hslot0 : (∃ h32 : 32 ≤ q.val.length, (q.val[31]'(by omega)).val < 128) ∧
        (∃ h512 : 512 ≤ q.val.length, (q.val[511]'(by omega)).val < 128) := by
      unfold verifier.candidate.scan_slot at hr0
      obtain ⟨rb, hrb, hr0⟩ := res_bind_eq_ok hr0
      obtain ⟨cfb, hcfb, hr0⟩ := res_bind_eq_ok hr0
      cases cfb with
      | Break residual =>
        cases residual with
        | Ok inf => cases inf
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hr0
      | Continue _ =>
        have hrb_ok : rb = core.result.Result.Ok () := by
          cases rb with
          | Ok _ => rfl
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcfb
        subst hrb_ok
        have hb31 := scan_slot_base_loop_ok_byte31 platform q 26 0#usize (by simp) (by simp) hrb
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hr0
        obtain ⟨cfb2, _, hr0⟩ := res_bind_eq_ok hr0
        cases cfb2 with
        | Break residual =>
          dsimp only at hr0
          cases residual with
          | Ok inf => cases inf
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_tc_eq, bind_ok] at hr0
            exact absurd (res_ok_inj hr0) (by simp)
        | Continue _ =>
          dsimp only at hr0
          obtain ⟨_, _, hr0⟩ := res_bind_eq_ok hr0
          obtain ⟨o, _, hr0⟩ := res_bind_eq_ok hr0
          cases o with
          | none => exact absurd (res_ok_inj hr0) (by simp)
          | some _ =>
            simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hr0
            obtain ⟨_, _, hr0⟩ := res_bind_eq_ok hr0
            obtain ⟨o1, _, hr0⟩ := res_bind_eq_ok hr0
            cases o1 with
            | none => exact absurd (res_ok_inj hr0) (by simp)
            | some _ =>
              simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hr0
              obtain ⟨s3, hs3, hr0⟩ := res_bind_eq_ok hr0
              obtain ⟨o2, ho2, hr0⟩ := res_bind_eq_ok hr0
              cases o2 with
              | none => exact absurd (res_ok_inj hr0) (by simp)
              | some v2 =>
                have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
                have hpow : 1000 < 2 ^ UScalarTy.Usize.numBits :=
                  lt_of_lt_of_le (by decide : 1000 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb)
                have hmul0 : (Std.Usize.wrapping_mul 0#usize 32#usize).val = 0 := by
                  have h1 : (Std.Usize.wrapping_mul 0#usize 32#usize).val =
                      ((0#usize).val * (32#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
                    BitVec.toNat_mul (0#usize).bv (32#usize).bv
                  simp [h1]
                have h480 : (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)).val = 480 := by
                  have h1 : (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)).val =
                      ((480#usize).val + (Std.Usize.wrapping_mul 0#usize 32#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
                    BitVec.toNat_add _ _
                  rw [h1, hmul0, show (480#usize).val = 480 by simp, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
                have hi11v : (Std.Usize.wrapping_add (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)) 16#usize).val = 496 := by
                  have h1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)) 16#usize).val =
                      ((Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)).val + (16#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
                    BitVec.toNat_add _ _
                  rw [h1, h480, show (16#usize).val = 16 by simp, Nat.mod_eq_of_lt (by omega)]
                have hi14v : (Std.Usize.wrapping_add (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)) 32#usize).val = 512 := by
                  have h1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)) 32#usize).val =
                      ((Std.Usize.wrapping_add 480#usize (Std.Usize.wrapping_mul 0#usize 32#usize)).val + (32#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
                    BitVec.toNat_add _ _
                  rw [h1, h480, show (32#usize).val = 32 by simp, Nat.mod_eq_of_lt (by omega)]
                obtain ⟨hs3v, hle512, _⟩ := slice_index_range_getElem q _ _ s3 hs3
                rw [hi11v, hi14v] at hs3v
                rw [hi14v] at hle512
                obtain ⟨_, hb15⟩ := qm31_from_le_bytes_some_byte15 s3 v2 ho2
                refine ⟨hb31, hle512, ?_⟩
                have heq511 : s3.val[15]'(by simp [hs3v]; omega) = q.val[511]'(by omega) := by
                  simp only [hs3v, List.getElem_take, List.getElem_drop]
                rw [← heq511]; exact hb15
    obtain ⟨cf0_2, _, h⟩ := res_bind_eq_ok h
    cases cf0_2 with
    | Break residual =>
      dsimp only at h
      cases residual with
      | Ok inf => cases inf
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at h
        exact absurd (res_ok_inj h) (by simp)
    | Continue _ =>
      dsimp only at h
      obtain ⟨r1, _, h⟩ := res_bind_eq_ok h
      obtain ⟨cf1, _, h⟩ := res_bind_eq_ok h
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok inf => cases inf
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
      | Continue _ =>
        simp only [bind_tc_eq] at h
        obtain ⟨r2, _, h⟩ := res_bind_eq_ok h
        obtain ⟨cf2, _, h⟩ := res_bind_eq_ok h
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok inf => cases inf
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
        | Continue _ =>
          simp only [bind_tc_eq] at h
          obtain ⟨r3, _, h⟩ := res_bind_eq_ok h
          obtain ⟨cf3, _, h⟩ := res_bind_eq_ok h
          cases cf3 with
          | Break residual =>
            cases residual with
            | Ok inf => cases inf
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
          | Continue _ =>
            simp only [bind_tc_eq] at h
            obtain ⟨s, hs, h⟩ := res_bind_eq_ok h
            obtain ⟨hsv, hle800, _⟩ := slice_index_range_getElem q 672#usize 800#usize s hs
            have hle800' : 800 ≤ q.val.length := by simpa using hle800
            have hsv' : s.val = (q.val.drop 672).take 128 := by simpa using hsv
            have hslen : s.val.length = 128 := by simp [hsv']; omega
            have hb703 := echeck_ok_byte31 s (by omega) h
            have heq703 : s.val[31]'(by omega) = q.val[703]'(by omega) := by
              simp only [hsv', List.getElem_take, List.getElem_drop]
            rw [heq703] at hb703
            exact ⟨hle800', hslot0.1.2, hslot0.2.2, hb703⟩

private theorem canonical_scan_loop_ok_openings (platform : I1.PlatformWord64) (proof : Slice U8) :
    ∀ (rem : Nat) (s : Usize),
      s.val + rem = 22 →
      verifier.candidate.canonical_scan_loop { start := s, «end» := 22#usize } proof =
        ok (core.result.Result.Ok ()) →
      ∀ (i : Usize), s.val ≤ i.val → i.val < 22 →
        ∀ q, verifier.candidate.opening proof i = ok q → OpeningLabelDead q := by
  intro rem
  induction rem with
  | zero => intro s hs _ i hge hlt; omega
  | succ m ih =>
    intro s hs hloop i hge hlt q hq
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 22#usize (by simp; omega) (by simp)
    unfold verifier.candidate.canonical_scan_loop at hloop
    rw [loop_step_1] at hloop
    obtain ⟨cf_loop, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.canonical_scan_loop.body at hbody
    simp only [bind_tc_eq, hnext, bind_ok] at hbody
    obtain ⟨q0, hq0, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨r, hr, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨cf, hcf, hbody⟩ := res_bind_eq_ok hbody
    cases cf with
    | Break residual =>
      obtain ⟨r1, hr1, hdone⟩ := res_bind_eq_ok hbody
      cases residual with
      | Ok inf => cases inf
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at hr1
        have hr1' := (res_ok_inj hr1).symm; subst hr1'
        have hcf_eq := (res_ok_inj hdone).symm; subst hcf_eq
        exact absurd (res_ok_inj hcont) (by simp)
    | Continue _ =>
      have hcf_eq := (res_ok_inj hbody).symm; subst hcf_eq
      by_cases his : i.val = s.val
      · have hi_eq : i = s := by
          cases i; cases s; congr 1; exact BitVec.eq_of_toNat_eq his
        subst hi_eq
        rw [hq0] at hq
        have hqq := res_ok_inj hq; subst hqq
        have hr_ok : r = core.result.Result.Ok () := by
          cases r with
          | Ok _ => rfl
          | Err _ => exact absurd (res_ok_inj hcf) (by simp [core.result.Result.Insts.CoreOpsTry.branch])
        subst hr_ok
        exact scan_opening_ok_labelDead platform _ hr
      · exact ih s' (by omega) hcont i (by omega) hlt q hq

/-- If `canonical_scan proof = ok (Ok ())`, then EVERY opening `0..21` satisfies `OpeningLabelDead`. -/
theorem canonical_scan_ok_openings (platform : I1.PlatformWord64) (proof : Slice U8)
    (hscan : verifier.candidate.canonical_scan proof = ok (core.result.Result.Ok ())) :
    ∀ (i : Usize), i.val < 22 →
      ∀ q, verifier.candidate.opening proof i = ok q → OpeningLabelDead q := by
  unfold verifier.candidate.canonical_scan at hscan
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hscan
  have step_try : ∀ {α : Type} {r : core.result.Result α verifier.Error}
      {k : α → Result (core.result.Result Unit verifier.Error)},
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
        match cf with
        | core.ops.control_flow.ControlFlow.Continue v => k v
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual) = ok (core.result.Result.Ok ()) →
      ∃ v, k v = ok (core.result.Result.Ok ()) := by
    intro α r k hk
    obtain ⟨cf, _, hk⟩ := res_bind_eq_ok hk
    cases cf with
    | Continue v => exact ⟨v, hk⟩
    | Break residual =>
      cases residual with
      | Ok inf => cases inf
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at hk
        exact absurd (res_ok_inj hk) (by simp)
  obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
  obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
  obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
  obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
  obtain ⟨cf0, _, hscan⟩ := res_bind_eq_ok hscan
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok inf => cases inf
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hscan
      obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
      exact absurd (res_ok_inj hscan) (by simp)
  | Continue _ =>
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hscan
    obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
    obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
    obtain ⟨cf1, _, hscan⟩ := res_bind_eq_ok hscan
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok inf => cases inf
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at hscan
        exact absurd (res_ok_inj hscan) (by simp)
    | Continue _ =>
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hscan
      obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
      obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
      obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
      obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
      obtain ⟨cf2, _, hscan⟩ := res_bind_eq_ok hscan
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok inf => cases inf
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_tc_eq, bind_ok] at hscan
          exact absurd (res_ok_inj hscan) (by simp)
      | Continue _ =>
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hscan
        obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
        obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
        obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
        obtain ⟨_, _, hscan⟩ := res_bind_eq_ok hscan
        obtain ⟨cf3, _, hscan⟩ := res_bind_eq_ok hscan
        cases cf3 with
        | Break residual =>
          cases residual with
          | Ok inf => cases inf
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_tc_eq, bind_ok] at hscan
            exact absurd (res_ok_inj hscan) (by simp)
        | Continue _ =>
          intro i hi
          exact canonical_scan_loop_ok_openings platform proof 22 0#usize (by simp) hscan i (by simp) hi

/-! ## 3. `merged_keys` Invariant: Every Key Has `(key &&& 255#u64).val < 22` -/

def KeysPosLt22 (keys : List U64) : Prop :=
  ∀ k ∈ keys, (k &&& 255#u64).val < 22

private theorem shl8_or_low_and_255 (idx : U64) (j : Usize) (hj : j.val < 22) :
    (((Std.U64.wrapping_shl idx 8#u32) ||| (UScalar.cast .U64 j)) &&& 255#u64).val < 22 := by
  have hlt : ((UScalar.cast .U64 j) : U64).val = j.val := by
    have h1 : ((UScalar.cast .U64 j) : U64).val = j.val % 2 ^ 64 := by
      change (BitVec.setWidth 64 j.bv).toNat = j.bv.toNat % 2 ^ 64
      exact BitVec.toNat_setWidth 64 j.bv
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hshl : (Std.U64.wrapping_shl idx 8#u32).val % 256 = 0 := by
    have h1 : (Std.U64.wrapping_shl idx 8#u32).val = (idx.val * 2 ^ 8) % 2 ^ 64 := by
      have hbv : (Std.U64.wrapping_shl idx 8#u32).bv = idx.bv <<< (8 : Nat) := by
        unfold Std.U64.wrapping_shl UScalar.wrapping_shl; rfl
      change (Std.U64.wrapping_shl idx 8#u32).bv.toNat = (idx.bv.toNat * 2 ^ 8) % 2 ^ 64
      rw [hbv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [h1]; omega
  have hval : (((Std.U64.wrapping_shl idx 8#u32) ||| (UScalar.cast .U64 j)) &&& 255#u64).val =
      (((Std.U64.wrapping_shl idx 8#u32).val ||| ((UScalar.cast .U64 j) : U64).val) &&& 255) := by
    simp only [UScalar.val, BitVec.toNat_and, BitVec.toNat_or]
    rfl
  rw [hval, hlt]
  have hband : (((Std.U64.wrapping_shl idx 8#u32).val ||| j.val) &&& 255) =
      (((Std.U64.wrapping_shl idx 8#u32).val &&& 255) ||| (j.val &&& 255)) := by
    rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm, Nat.and_comm 255]
  rw [hband]
  have hx0 : (Std.U64.wrapping_shl idx 8#u32).val &&& 255 = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; exact hshl
  have hy0 : j.val &&& 255 = j.val := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; exact Nat.mod_eq_of_lt (by omega)
  rw [hx0, hy0, Nat.zero_or]
  exact hj

private theorem list_set_preserves_keysPosLt22 (l : List U64) (idx : Nat) (v : U64)
    (hl : KeysPosLt22 l) (hv : (v &&& 255#u64).val < 22) :
    KeysPosLt22 (l.set idx v) := by
  intro k hk
  rcases List.mem_or_eq_of_mem_set hk with hmem | rfl
  · exact hl k hmem
  · exact hv

private theorem merged_keys_loop0_preserves (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (folded : Bool) :
    ∀ (rem : Nat) (s : Usize) (keys keysOut : Array U64 22#usize),
      s.val + rem = 22 → KeysPosLt22 keys.val →
      verifier.candidate.one_tx.merged_keys_loop0 { start := s, «end» := 22#usize } queries folded keys =
        ok keysOut →
      KeysPosLt22 keysOut.val := by
  intro rem
  induction rem with
  | zero =>
    intro s keys keysOut hs hk hloop
    unfold verifier.candidate.one_tx.merged_keys_loop0 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop0.body at hbody
    have hge := pv_range_next_ge s 22#usize (by simp; omega)
    simp only [bind_tc_eq, hge, bind_ok] at hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hkeq := res_ok_inj hcont; subst hkeq; exact hk
  | succ m ih =>
    intro s keys keysOut hs hk hloop
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 22#usize (by simp; omega) (by simp)
    unfold verifier.candidate.one_tx.merged_keys_loop0 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop0.body at hbody
    simp only [Aeneas.Std.lift, bind_tc_eq, hnext, bind_ok] at hbody
    obtain ⟨index, _, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨a, ha, hbody⟩ := res_bind_eq_ok hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have ha_val : a.val = keys.val.set s.val
        ((Std.U64.wrapping_shl (core.convert.num.FromU64U32.from index) 8#u32) ||| (UScalar.cast .U64 s)) := by
      simp only [Array.update] at ha
      split at ha
      · simp at ha
      · have h1 := (res_ok_inj ha).symm; subst h1; simp [Array.set]
    have hka : KeysPosLt22 a.val := by
      rw [ha_val]
      exact list_set_preserves_keysPosLt22 keys.val s.val _ hk (shl8_or_low_and_255 _ s (by omega))
    exact ih s' a keysOut (by omega) hka hcont

private theorem slice_swap_preserves_keysPosLt22 (s s1 : Slice U64) (i j : Usize)
    (hs : KeysPosLt22 s.val)
    (hswap : core.slice.Slice.swap s i j = ok s1) :
    KeysPosLt22 s1.val ∧ s1.val.length = s.val.length := by
  unfold core.slice.Slice.swap at hswap
  obtain ⟨xi, hxi, hswap⟩ := res_bind_eq_ok hswap
  obtain ⟨xj, hxj, hswap⟩ := res_bind_eq_ok hswap
  obtain ⟨s0, hs0, hswap⟩ := res_bind_eq_ok hswap
  have hxi_mem : xi ∈ s.val := by
    simp only [Slice.index_usize] at hxi
    split at hxi
    · simp at hxi
    · rename_i x hx
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hx
      have h1 := res_ok_inj hxi; subst h1; rw [← hget]; exact List.getElem_mem _
  have hxj_mem : xj ∈ s.val := by
    simp only [Slice.index_usize] at hxj
    split at hxj
    · simp at hxj
    · rename_i x hx
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hx
      have h1 := res_ok_inj hxj; subst h1; rw [← hget]; exact List.getElem_mem _
  have hs0_k : KeysPosLt22 s0.val ∧ s0.val.length = s.val.length := by
    simp only [Slice.update] at hs0
    split at hs0
    · simp at hs0
    · have h1 := (res_ok_inj hs0).symm; subst h1
      exact ⟨by simpa [Slice.set] using list_set_preserves_keysPosLt22 s.val i.val xj hs (hs xj hxj_mem), by simp [Slice.set]⟩
  simp only [Slice.update] at hswap
  split at hswap
  · simp at hswap
  · have h1 := (res_ok_inj hswap).symm; subst h1
    exact ⟨by simpa [Slice.set] using list_set_preserves_keysPosLt22 s0.val j.val xi hs0_k.1 (hs xi hxi_mem), by simp [Slice.set, hs0_k.2]⟩

private theorem merged_keys_loop1_loop0_preserves (platform : I1.PlatformWord64) :
    ∀ (rem : Nat) (j : Usize) (keys keysOut : Array U64 22#usize),
      j.val = rem → KeysPosLt22 keys.val →
      verifier.candidate.one_tx.merged_keys_loop1_loop0 keys j = ok keysOut →
      KeysPosLt22 keysOut.val := by
  intro rem
  induction rem with
  | zero =>
    intro j keys keysOut hj hk hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1_loop0 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1_loop0.body at hbody
    have hng : ¬ (j > 0#usize) := by
      intro hlt; change (0#usize).val < j.val at hlt; simp at hlt; omega
    simp only [hng, ↓reduceIte] at hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hkeq := res_ok_inj hcont; subst hkeq; exact hk
  | succ m ih =>
    intro j keys keysOut hj hk hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1_loop0 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1_loop0.body at hbody
    have hgt : j > 0#usize := by change (0#usize).val < j.val; simp; omega
    rw [if_pos hgt] at hbody
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hbody
    obtain ⟨i1, _, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨i2, _, hbody⟩ := res_bind_eq_ok hbody
    by_cases hcmp : i1 > i2
    · rw [if_pos hcmp] at hbody
      obtain ⟨s1, hs1, hbody⟩ := res_bind_eq_ok hbody
      have hcf := (res_ok_inj hbody).symm; subst hcf
      have hs_val : (Array.to_slice_mut keys).1.val = keys.val := by
        unfold Array.to_slice_mut; simp [Array.to_slice]
      have hk1 : KeysPosLt22 ((Array.to_slice_mut keys).2 s1).val := by
        obtain ⟨hs1k, hlen⟩ := slice_swap_preserves_keysPosLt22 (Array.to_slice_mut keys).1 s1
          (Std.Usize.wrapping_sub j 1#usize) j (by rw [hs_val]; exact hk) hs1
        have hlen22 : s1.val.length = 22 := by rw [hlen, hs_val]; simp
        have hbv : ((Array.to_slice_mut keys).2 s1).val = s1.val := by
          simp [Array.to_slice_mut, hlen22]
        rw [hbv]; exact hs1k
      have hj1v : (Std.Usize.wrapping_sub j 1#usize).val = m := by
        have h1 : (Std.Usize.wrapping_sub j 1#usize).val =
            (2 ^ UScalarTy.Usize.numBits - (1#usize).val + j.val) % 2 ^ UScalarTy.Usize.numBits :=
          BitVec.toNat_sub j.bv (1#usize).bv
        have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
        have hpow : 100 < 2 ^ UScalarTy.Usize.numBits :=
          lt_of_lt_of_le (by decide : 100 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb)
        have hjlt : j.val < 2 ^ UScalarTy.Usize.numBits := j.bv.isLt
        rw [hj] at hjlt
        rw [h1, show (1#usize).val = 1 by simp, hj]
        rw [show 2 ^ UScalarTy.Usize.numBits - 1 + (m + 1) = m + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ih (Std.Usize.wrapping_sub j 1#usize) ((Array.to_slice_mut keys).2 s1) keysOut hj1v hk1 hcont
    · rw [if_neg hcmp] at hbody
      have hcf := (res_ok_inj hbody).symm; subst hcf
      have hkeq := res_ok_inj hcont; subst hkeq; exact hk

private theorem merged_keys_loop1_preserves (platform : I1.PlatformWord64) :
    ∀ (rem : Nat) (s : Usize) (keys keysOut : Array U64 22#usize),
      s.val + rem = 22 → KeysPosLt22 keys.val →
      verifier.candidate.one_tx.merged_keys_loop1 { start := s, «end» := 22#usize } keys =
        ok keysOut →
      KeysPosLt22 keysOut.val := by
  intro rem
  induction rem with
  | zero =>
    intro s keys keysOut hs hk hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1.body at hbody
    have hge := pv_range_next_ge s 22#usize (by simp; omega)
    simp only [bind_tc_eq, hge, bind_ok] at hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hkeq := res_ok_inj hcont; subst hkeq; exact hk
  | succ m ih =>
    intro s keys keysOut hs hk hloop
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 22#usize (by simp; omega) (by simp)
    unfold verifier.candidate.one_tx.merged_keys_loop1 at hloop
    rw [loop_step_2] at hloop
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
    unfold verifier.candidate.one_tx.merged_keys_loop1.body at hbody
    simp only [bind_tc_eq, hnext, bind_ok] at hbody
    obtain ⟨keys1, hkeys1, hbody⟩ := res_bind_eq_ok hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hk1 := merged_keys_loop1_loop0_preserves platform s.val s keys keys1 rfl hk hkeys1
    exact ih s' keys1 keysOut (by omega) hk1 hcont

theorem merged_keys_pos_lt_22 (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (folded : Bool) (keys : Array U64 22#usize)
    (h : verifier.candidate.one_tx.merged_keys queries folded = ok keys) :
    KeysPosLt22 keys.val := by
  unfold verifier.candidate.one_tx.merged_keys at h
  obtain ⟨keys1, h1, h2⟩ := res_bind_eq_ok h
  have hk0 : KeysPosLt22 (Array.repeat 22#usize 0#u64).val := by
    intro k hk
    simp [Array.repeat] at hk
    subst hk; decide
  have hk1 := merged_keys_loop0_preserves platform queries folded 22 0#usize _ keys1 (by simp) hk0 h1
  exact merged_keys_loop1_preserves platform 21 1#usize keys1 keys (by simp) hk1 h2

/-! ## 4. All 66 Class `L` Queries Are Dead (`merged_merkle` has 0 Non-Dead Queries) -/

private theorem obicRes_bind_id_sub_post_l {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂}
    {B1 B c1 c : Nat} {Post : α₁ → Prop}
    (hf : OracleBoundedInCountRes (idLift α₁) f B1 AnyQ isNonDead c1)
    (hPost : ∀ H a, f H = ok a → Post a)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, Post a → OracleBoundedInCountRes lift2 (fun H => k a H) (B - B1) AnyQ isNonDead (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun a => k a H) B AnyQ isNonDead c := by
  rcases hf with ⟨gf, ⟨pf, hfev, hfq, hfall, hfcnt⟩, hfeq⟩
  have hgf_eq : ∀ H, gf H = f H := fun H => by
    have := hfeq H; rw [resMap_id] at this; exact this.symm
  have hk_all : ∀ a, ∃ g : Hash → Result α₂,
      OracleBoundedInCount g (B - B1) AnyQ isNonDead (c - c1) ∧
      (Post a → ∀ H, k a H = resMap (fun x => lift2 x H) (g H)) := by
    intro a
    by_cases hpa : Post a
    · obtain ⟨g, hg, heq⟩ := hk a hpa
      exact ⟨g, hg, fun _ => heq⟩
    · exact ⟨fun _ => Result.div,
        obic_mono (obic_const Result.div AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _),
        fun h => absurd h hpa⟩
  choose g hg hgeq using hk_all
  refine ⟨fun H => gf H >>= fun a => g a H, ?_, fun H => ?_⟩
  · have hbind := (obicRes_iff_obic (fun H => gf H >>= fun a => g a H) (B1 + (B - B1)) AnyQ isNonDead (c1 + (c - c1))).1
      (obicRes_bind (lift1 := idLift α₁) (lift2 := idLift α₂)
        ((obicRes_iff_obic gf B1 AnyQ isNonDead c1).2 ⟨pf, hfev, hfq, hfall, hfcnt⟩)
        (fun a => (obicRes_iff_obic (g a) (B - B1) AnyQ isNonDead (c - c1)).2 (hg a)))
    rw [Nat.add_sub_cancel' hB, Nat.add_sub_cancel' hc] at hbind
    exact hbind
  · dsimp only
    rw [← hgf_eq H]
    simp only [resMap, bind_tc_eq, std_bind_assoc]
    apply res_bind_congr_ok'
    intro a ha
    exact hgeq a (hPost H a (by rw [← hgf_eq H]; exact ha)) H

private theorem obicRes_bind_const_eq_l {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B c : Nat}
    (hk : ∀ a, r = ok a → OracleBoundedInCountRes lift2 (fun H => k a H) B AnyQ isNonDead c) :
    OracleBoundedInCountRes lift2 (fun H => r >>= fun a => k a H) B AnyQ isNonDead c := by
  have h := obicRes_bind_id_sub_post_l (Post := fun a => r = ok a)
    (obicRes_const r AnyQ isNonDead) (fun _ a ha => ha) (Nat.zero_le B) (Nat.zero_le c) hk
  simpa only [Nat.sub_zero] using h

private theorem obicRes_bind_const_l {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B c : Nat}
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) B AnyQ isNonDead c) :
    OracleBoundedInCountRes lift2 (fun H => r >>= fun a => k a H) B AnyQ isNonDead c :=
  obicRes_bind_const_eq_l (fun a _ => hk a)

private theorem obicRes_bind_id_sub_l {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂}
    {B1 B c1 c : Nat}
    (hf : OracleBoundedInCountRes (idLift α₁) f B1 AnyQ isNonDead c1)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) (B - B1) AnyQ isNonDead (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun a => k a H) B AnyQ isNonDead c := by
  have h := obicRes_bind hf hk
  rw [Nat.add_sub_cancel' hB, Nat.add_sub_cancel' hc] at h
  exact h

private theorem obicRes_congr_l {α β : Type} {liftVal : α → Hash → β}
    {f g : Hash → Result β} {B c : Nat}
    (hfg : ∀ H, f H = g H) (hg : OracleBoundedInCountRes liftVal g B AnyQ isNonDead c) :
    OracleBoundedInCountRes liftVal f B AnyQ isNonDead c := by
  rcases hg with ⟨r, hr, heq⟩
  exact ⟨r, hr, fun H => (hfg H).trans (heq H)⟩

private theorem obiRes_to_obicRes_zero_l {α β : Type} {liftVal : α → Hash → β}
    {f : Hash → Result β} {B : Nat} {P : QBytes → Prop}
    (hf : OracleBoundedInRes liftVal f B P) (hdead : ∀ q, P q → DeadAddr NodeDec q) :
    OracleBoundedInCountRes liftVal f B AnyQ isNonDead 0 := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obic_mono (obi_to_obic_zero hg (fun q hq hnd => hnd (hdead q hq)))
    (le_refl _) (fun _ _ => trivial) (fun _ h => h) (le_refl _), heq⟩

private theorem labelDead_of_byte31_lt_128 (s : Slice U8) (h32 : 32 ≤ s.val.length)
    (hb : (s.val[31]'(by omega)).val < 128) :
    LabelDead (s.val.map Asm.sourceByte) := by
  apply labelDead_of_lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some]
  simpa [Asm.sourceByte] using hb

theorem batch_leaf_obic_nonDead_zero (tree : Usize) (q : Slice U8) (hq : OpeningLabelDead q) :
    OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => verifier.candidate.batch_leaf Asm.oracleDigest H tree q) 1 AnyQ isNonDead 0 := by
  rcases hq with ⟨hlen800, hb31, hb511, hb703⟩
  unfold verifier.candidate.batch_leaf
  rcases tree.val with _ | _ | _
  · apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro salt
    apply obicRes_bind_const_eq_l; intro s1 hs1
    obtain ⟨hs1v, _⟩ := slice_index_rangeTo_getElem q 480#usize s1 hs1
    have hs1len : s1.val.length = 480 := by simp [hs1v]; omega
    have hlab : LabelDead (s1.val.map Asm.sourceByte) := by
      apply labelDead_of_byte31_lt_128 s1 (by omega)
      simpa [hs1v, List.getElem_take] using hb31
    exact obiRes_to_obicRes_zero_l
      (private_leaf_hash_with_digest_obi aspis_core.r0.merkle.C1_TAG s1 salt)
      (fun x hx => by
        rw [hx]
        exact qSaltedLeafAddress_dead _ _ _ (by simp [hs1len]) (by simp [hs1len]) hlab)
  · apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro salt
    apply obicRes_bind_const_eq_l; intro s1 hs1
    obtain ⟨hs1v, _, _⟩ := slice_index_range_getElem q 480#usize 608#usize s1 hs1
    have hs1len : s1.val.length = 128 := by simp [hs1v]; omega
    have hlab : LabelDead (s1.val.map Asm.sourceByte) := by
      apply labelDead_of_byte31_lt_128 s1 (by omega)
      simpa [hs1v, List.getElem_take, List.getElem_drop] using hb511
    exact obiRes_to_obicRes_zero_l
      (private_leaf_hash_with_digest_obi aspis_core.r0.merkle.C2_TAG s1 salt)
      (fun x hx => by
        rw [hx]
        exact qSaltedLeafAddress_dead _ _ _ (by simp [hs1len]) (by simp [hs1len]) hlab)
  · apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro _
    apply obicRes_bind_const_l; intro salt
    apply obicRes_bind_const_eq_l; intro s1 hs1
    obtain ⟨hs1v, _, _⟩ := slice_index_range_getElem q 672#usize 800#usize s1 hs1
    have hs1len : s1.val.length = 128 := by simp [hs1v]; omega
    have hlab : LabelDead (s1.val.map Asm.sourceByte) := by
      apply labelDead_of_byte31_lt_128 s1 (by omega)
      simpa [hs1v, List.getElem_take, List.getElem_drop] using hb703
    exact obiRes_to_obicRes_zero_l
      (private_leaf_hash_with_digest_obi 114#u8 s1 salt)
      (fun x hx => by
        rw [hx]
        exact qSaltedLeafAddress_dead _ _ _ (by simp [hs1len]) (by simp [hs1len]) hlab)

theorem merged_tree_loop_obic_nonDead_zero (platform : I1.PlatformWord64)
    (proof : Slice U8) (root : Array U8 32#usize) (tree : Usize)
    (hopen : ∀ (i : Usize), i.val < 22 → ∀ q, verifier.candidate.opening proof i = ok q → OpeningLabelDead q) :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter U64)
      (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize) (d : Usize),
      iter.slice.len.val - iter.i ≤ rem →
      KeysPosLt22 iter.slice.val →
      OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => verifier.candidate.one_tx.merged_tree_loop Asm.oracleDigest iter proof root tree H idx val d)
        (rem + 396) AnyQ isNonDead 0 := by
  intro rem
  induction rem with
  | zero =>
    intro iter idx val d hrem _
    have hge : iter.slice.len.val ≤ iter.i := by omega
    have hbase : OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => do
          let i ← verifier.candidate.one_tx.format.slot_offset tree
          let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_add tree 1#usize)
          let i2 ← verifier.candidate.one_tx.format.slot_offset i1
          let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
            { start := i, «end» := i2 }
          let cv ← multiproof.verify_counting_merged Asm.oracleDigest H root idx val d nodes
          verifier.candidate.merkle_verdict cv.1 nodes) 396 AnyQ isNonDead 0 := by
      apply obicRes_bind_const_l; intro _
      apply obicRes_bind_const_l; intro _
      apply obicRes_bind_const_l; intro _
      apply obicRes_bind_const_l; intro nodes
      refine obicRes_bind_id_sub_l
        (obiRes_to_obicRes_zero_l (verify_counting_merged_obi platform root idx val d nodes)
          AspisRRPageOut2QClass.isClassN_dead)
        (by decide) (by decide) fun _ => ?_
      exact obicRes_const _ AnyQ isNonDead
    refine obicRes_congr_l (fun H => ?_)
      (obicRes_mono hbase (by omega) (fun _ h => h) (fun _ h => h) (le_refl _))
    unfold verifier.candidate.one_tx.merged_tree_loop
    rw [loop_step_4, merged_tree_loop_body_none Asm.oracleDigest proof root tree H iter hge idx val d]
    simp only [std_bind_assoc, bind_ok, res_bind_ok_right]
  | succ m ih =>
    intro iter idx val d hrem hkeys
    by_cases hlt : iter.i < iter.slice.len.val
    · obtain ⟨key, hnext⟩ := pv_slice_iter_next_lt iter hlt
      have hkey_mem : key ∈ iter.slice.val := by
        unfold core.slice.iter.IteratorSliceIter.next at hnext
        rw [dif_pos (by simpa [Slice.len] using hlt)] at hnext
        have hk := (Prod.mk.inj (res_ok_inj hnext)).1
        have hk' := Option.some.inj hk
        rw [← hk']
        exact List.getElem_mem _
      have hkey_lt : (key &&& 255#u64).val < 22 := hkeys key hkey_mem
      let iter1 : core.slice.iter.Iter U64 := { iter with i := iter.i + 1 }
      have hbody_ob :
          OracleBoundedInCountRes (idLift (Aeneas.Std.ControlFlow (core.slice.iter.Iter U64 × Array U32 22#usize ×
              Array (Array U8 32#usize) 22#usize × Usize) (core.result.Result Unit verifier.Error)))
            (fun H => verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d)
            1 AnyQ isNonDead 0 := by
        refine obicRes_congr_l (fun H => by
          unfold verifier.candidate.one_tx.merged_tree_loop.body
          rw [hnext, bind_ok]) ?_
        apply obicRes_bind_const_l; intro _
        apply obicRes_bind_const_l; intro _
        apply obicRes_bind_const_eq_l; intro i2 hi2
        have hi2' := q_res_lift_eq_ok hi2; subst hi2'
        apply obicRes_bind_const_eq_l; intro i3 hi3
        have hi3' := q_res_lift_eq_ok hi3; subst hi3'
        have hi3_lt : (UScalar.cast .Usize (key &&& 255#u64)).val < 22 := by
          have h1 : (UScalar.cast .Usize (key &&& 255#u64)).val =
              (key &&& 255#u64).val % 2 ^ UScalarTy.Usize.numBits := by
            change (BitVec.setWidth UScalarTy.Usize.numBits (key &&& 255#u64).bv).toNat = _
            exact BitVec.toNat_setWidth _ _
          have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
          have hpow : 22 < 2 ^ UScalarTy.Usize.numBits :=
            lt_of_lt_of_le (by decide : 22 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb)
          rw [h1, Nat.mod_eq_of_lt (by omega)]
          exact hkey_lt
        apply obicRes_bind_const_eq_l; intro s hs
        have hqs : OpeningLabelDead s := hopen _ hi3_lt s hs
        refine obicRes_bind_id_sub_l (batch_leaf_obic_nonDead_zero tree s hqs)
          (by decide) (by decide) fun _ => ?_
        exact obicRes_const _ AnyQ isNonDead
      have hbody_post : ∀ H cf,
          verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d = ok cf →
          match cf with
          | .done _ => True
          | .cont (iter', _, _, _) => iter' = iter1 := by
        intro H cf hbody
        unfold verifier.candidate.one_tx.merged_tree_loop.body at hbody
        rw [hnext, bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨index, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        by_cases hd : d > 0#usize
        · rw [if_pos hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨i4, _, hbody⟩ := res_bind_eq_ok hbody
          by_cases heq : i4 = index
          · rw [if_pos heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨b, _, hbody⟩ := res_bind_eq_ok hbody
            by_cases hb : b
            · rw [if_pos hb] at hbody; have := res_ok_inj hbody; cases this; trivial
            · rw [if_neg hb] at hbody; have := res_ok_inj hbody; cases this; rfl
          · rw [if_neg heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            have := res_ok_inj hbody; cases this; rfl
        · rw [if_neg hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          have := res_ok_inj hbody; cases this; rfl
      refine obicRes_congr_l (fun H => by
        unfold verifier.candidate.one_tx.merged_tree_loop
        rw [loop_step_4]) ?_
      refine obicRes_bind_id_sub_post_l (B1 := 1) (B := m + 1 + 396) (c1 := 0) (c := 0)
        hbody_ob hbody_post (by omega) (by decide) fun cf hpost => ?_
      cases cf with
      | done res =>
        exact obicRes_mono (obicRes_const (ok res) AnyQ isNonDead)
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | cont st =>
        rcases st with ⟨iter', idx', val', d'⟩
        dsimp only at hpost; subst hpost
        exact obicRes_mono (ih iter1 idx' val' d' (by dsimp [iter1]; omega) hkeys)
          (by omega) (fun _ h => h) (fun _ h => h) (le_refl _)
    · have hge : iter.slice.len.val ≤ iter.i := by omega
      exact obicRes_mono (ih iter idx val d (by omega) hkeys)
        (by omega) (fun _ h => h) (fun _ h => h) (le_refl _)

theorem merged_tree_obic_nonDead_zero (platform : I1.PlatformWord64)
    (proof : Slice U8) (keys : Array U64 22#usize) (root : Array U8 32#usize) (tree : Usize)
    (hopen : ∀ (i : Usize), i.val < 22 → ∀ q, verifier.candidate.opening proof i = ok q → OpeningLabelDead q)
    (hkeys : KeysPosLt22 keys.val) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_tree Asm.oracleDigest proof keys root tree H)
      418 AnyQ isNonDead 0 := by
  unfold verifier.candidate.one_tx.merged_tree
  dsimp +zeta +zetaHave only
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  have hlen : (Slice.from keys.val (by scalar_tac)).len.val = 22 := by
    have hkv : keys.val.length = 22 := by simp
    simp [Slice.len, hkv]
  exact obicRes_mono
    (merged_tree_loop_obic_nonDead_zero platform proof root tree hopen 22
      ⟨Slice.from keys.val (by scalar_tac), 0⟩ _ _ 0#usize (by simp [hlen])
      (by simpa using hkeys))
    (by decide) (fun _ h => h) (fun _ h => h) (le_refl _)

theorem merged_merkle_obic_nonDead_zero (platform : I1.PlatformWord64)
    (proof : Slice U8) (p : verifier.Prepared) (folded_root : Array U8 32#usize)
    (hopen : ∀ (i : Usize), i.val < 22 → ∀ q, verifier.candidate.opening proof i = ok q → OpeningLabelDead q) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H)
      1254 AnyQ isNonDead 0 := by
  unfold verifier.candidate.one_tx.merged_merkle
  apply obicRes_bind_const_eq_l; intro keys hkeys
  have hk := merged_keys_pos_lt_22 platform p.queries false keys hkeys
  apply obicRes_bind_const_l; intro a
  refine obicRes_bind_id_sub_l (merged_tree_obic_nonDead_zero platform proof keys a 0#usize hopen hk)
    (by decide) (by decide) fun _ => ?_
  apply obicRes_bind_const_l; intro cf
  cases cf with
  | Break _ =>
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const_l; intro a1
    refine obicRes_bind_id_sub_l (merged_tree_obic_nonDead_zero platform proof keys a1 1#usize hopen hk)
      (by decide) (by decide) fun _ => ?_
    apply obicRes_bind_const_l; intro cf1
    cases cf1 with
    | Break _ =>
      exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const_eq_l; intro keys1 hkeys1
      have hk1 := merged_keys_pos_lt_22 platform p.queries true keys1 hkeys1
      exact obicRes_mono
        (merged_tree_obic_nonDead_zero platform proof keys1 folded_root 2#usize hopen hk1)
        (by decide) (fun _ h => h) (fun _ h => h) (le_refl _)

/-! ## 5. Unconditional `kLive = 84` (`42` in `pack` + `42` in `verify_unobserved`) -/

theorem verify_hooked_obic_nonDead_42 (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.verify_hooked Asm.oracleDigest pub proof H hook)
      1390 AnyQ isNonDead 42 := by
  unfold verifier.candidate.one_tx.verify_hooked
  apply obicRes_bind_const_l; intro r
  apply obicRes_bind_const_l; intro cf
  cases cf with
  | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const_eq_l; intro r1 hr1
    apply obicRes_bind_const_eq_l; intro cf1 hcf1
    cases cf1 with
    | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      have hr1_ok : r1 = core.result.Result.Ok () := by
        cases r1 with
        | Ok _ => rfl
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      subst hr1_ok
      have hopen := canonical_scan_ok_openings platform proof hr1
      apply obicRes_bind_const_l; intro _
      dsimp +zeta +zetaHave only
      refine obicRes_bind_id_sub_l (prepare_packed_obic_nonDead platform pub proof hook _)
        (by decide) (by decide) fun pr2 => ?_
      rcases pr2 with ⟨r2, g1⟩
      apply obicRes_bind_const_l; intro cf2
      cases cf2 with
      | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | Continue val =>
        apply obicRes_bind_const_l; intro _
        apply obicRes_bind_const_l; intro r3
        apply obicRes_bind_const_l; intro cf3
        cases cf3 with
        | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
        | Continue val1 =>
          apply obicRes_bind_const_l; intro _
          apply obicRes_bind_const_l; intro _
          apply obicRes_bind_const_l; intro openings
          apply obicRes_bind_const_l; intro r4
          apply obicRes_bind_const_l; intro cf4
          cases cf4 with
          | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
          | Continue val2 =>
            apply obicRes_bind_const_l; intro b
            by_cases hb : b
            · simp only [hb, ↓reduceIte]
              exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
            · simp only [hb, ↓reduceIte]
              apply obicRes_bind_const_l; intro r5
              apply obicRes_bind_const_l; intro cf5
              cases cf5 with
              | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
              | Continue v =>
                apply obicRes_bind_const_l; intro _
                apply obicRes_bind_const_l; intro r6
                apply obicRes_bind_const_l; intro cf6
                cases cf6 with
                | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                | Continue val3 =>
                  apply obicRes_bind_const_l; intro _
                  apply obicRes_bind_const_l; intro r7
                  apply obicRes_bind_const_l; intro cf7
                  cases cf7 with
                  | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                  | Continue val4 =>
                    apply obicRes_bind_const_l; intro _
                    apply obicRes_bind_const_l; intro _
                    apply obicRes_bind_const_l; intro s
                    refine obicRes_bind_id_sub_l
                      (final_sumcheck_checks_obic_nonDead platform val v.final_message val4 val2.rhs2 val1 s hook)
                      (by decide) (by decide) fun r8 => ?_
                    apply obicRes_bind_const_l; intro cf8
                    cases cf8 with
                    | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                    | Continue _ =>
                      apply obicRes_bind_const_l; intro _
                      apply obicRes_bind_const_l; intro _
                      apply obicRes_bind_const_l; intro _
                      apply obicRes_bind_const_l; intro _
                      apply obicRes_bind_const_l; intro _
                      apply obicRes_bind_const_l; intro folded_root
                      refine obicRes_bind_id_sub_l
                        (merged_merkle_obic_nonDead_zero platform proof val folded_root hopen)
                        (by decide) (by decide) fun _ => ?_
                      exact obicRes_const _ AnyQ isNonDead


end AspisRRPageOut2LeafDead

#print axioms AspisRRPageOut2LeafDead.canonical_scan_ok_openings
#print axioms AspisRRPageOut2LeafDead.merged_keys_pos_lt_22
#print axioms AspisRRPageOut2LeafDead.verify_hooked_obic_nonDead_42
