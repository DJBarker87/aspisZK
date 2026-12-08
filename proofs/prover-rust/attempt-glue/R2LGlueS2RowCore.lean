import R2LGlueEncodeWord
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem bind_tc_eq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl

/-! ## 1. `transport.Variant.row .S2` equals `ProtocolRecords.s2Row` -/

private theorem usize_step_next (platform : I1.PlatformWord64) (a b : Usize)
    (hlt : a.val < b.val) (hb : b.val < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      ok (some a, { start := Usize.wrapping_add a 1#usize, «end» := b }) := by
  have hmax : a.val < UScalar.max .Usize := by
    have hm := PlatformWord.uscalar_usize_max_ge
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, hlt, bind_ok]
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, usize_add1_eval platform a (by omega)]

private theorem usize_step_done (a : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := a } =
      ok (none, { start := a, «end» := a }) := by
  have hnotlt : ¬ (a.val < a.val) := by omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, hnotlt]

private theorem row_loop_step_val (platform : I1.PlatformWord64)
    (j : Usize) (hj : j.val < 1024) (d : Usize) (hd : d.val < 5) (out : Usize) :
    ∃ out1 : Usize,
      transport.Variant.row_loop.body j { start := d, «end» := 5#usize } out =
        ok (ControlFlow.cont ({ start := Usize.wrapping_add d 1#usize, «end» := 5#usize }, out1)) ∧
      out1.val = out.val ||| (((j.val >>> (2 * d.val)) &&& 3) <<< (2 * (transport.TAU.val[d.val]!).val)) := by
  have h5v : (5#usize).val = 5 := rfl
  have hnext := usize_step_next platform d 5#usize (by omega) (by omega)
  have htau_len : transport.TAU.val.length = 5 := by
    unfold transport.TAU; simp [Array.make]
  have hidx : Array.index_usize transport.TAU d = ok transport.TAU.val[d.val]! := by
    obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec transport.TAU d
      (by change d.val < transport.TAU.val.length; omega))
    rw [hx, hxv, getElem!_pos transport.TAU.val d.val (by omega)]
  have htau_bd : (transport.TAU.val[d.val]!).val < 5 := by
    have : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by omega
    rcases this with h | h | h | h | h <;>
      (rw [h]; unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val])
  have h2d : (Usize.wrapping_mul 2#usize d).val = 2 * d.val := usize_mul2_eval platform d (by omega)
  have h2t : (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!).val = 2 * (transport.TAU.val[d.val]!).val :=
    usize_mul2_eval platform _ (by omega)
  have hsh1 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)).val = 2 * d.val := by
    have h1 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)).val = (Usize.wrapping_mul 2#usize d).val % 2 ^ 32 := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    rw [h1, h2d]; exact Nat.mod_eq_of_lt (by omega)
  have hsh2 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!)).val =
      2 * (transport.TAU.val[d.val]!).val := by
    have h1 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!)).val =
        (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!).val % 2 ^ 32 := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    rw [h1, h2t]; exact Nat.mod_eq_of_lt (by omega)
  let i2 := Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))
  let i3 := i2 &&& 3#usize
  let i7 := Usize.wrapping_shl i3 (UScalar.cast .U32 (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!))
  let out1 := out ||| i7
  refine ⟨out1, ?_, ?_⟩
  · unfold transport.Variant.row_loop.body
    simp [hnext, lift, bind_ok, hidx, out1, i7, i3, i2]
  · have hi2 : i2.val = j.val >>> (2 * d.val) := by
      have h := PlatformWord.usize_wrapping_shr_val j
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)) (by omega)
      rw [hsh1, ← Nat.shiftRight_eq_div_pow] at h
      exact h
    have h3v : (3#usize).val = 3 := rfl
    have hi3 : i3.val = (j.val >>> (2 * d.val)) &&& 3 := by
      have h1 : i3.val = i2.val &&& (3#usize).val := by
        simpa [i3] using (BitVec.toNat_and i2.bv (3#usize).bv)
      rw [h1, hi2, h3v]
    have hi7 : i7.val = ((j.val >>> (2 * d.val)) &&& 3) <<< (2 * (transport.TAU.val[d.val]!).val) := by
      have hi3_lt : i3.val < 4 := by
        rw [hi3, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
        exact Nat.mod_lt _ (by omega)
      have hpow_le : 2 ^ (2 * (transport.TAU.val[d.val]!).val) ≤ 2 ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_lt : i3.val * 2 ^ (UScalar.cast .U32 (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!)).val < 2 ^ 32 := by
        rw [hsh2]
        calc i3.val * 2 ^ (2 * (transport.TAU.val[d.val]!).val)
            ≤ 3 * 2 ^ 8 := Nat.mul_le_mul (by omega) hpow_le
          _ < 2 ^ 32 := by decide
      have h := PlatformWord.usize_wrapping_shl_val i3
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize transport.TAU.val[d.val]!))
        (by omega) hmul_lt
      rw [hsh2, hi3, ← Nat.shiftLeft_eq] at h
      exact h
    have hout1 : out1.val = out.val ||| i7.val := by
      simpa [out1] using BitVec.toNat_or out.bv i7.bv
    rw [hout1, hi7]

theorem variant_row_s2_eq (platform : I1.PlatformWord64) (j : Usize) (hj : j.val < 1024) :
    ∃ r : Usize, transport.Variant.row .S2 j = ok r ∧
      r.val = (ProtocolRecords.s2Row ⟨j.val, hj⟩).val := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h5v : (5#usize).val = 5 := rfl
  obtain ⟨o1, hs0, ho1⟩ := row_loop_step_val platform j hj 0#usize (by omega) 0#usize
  have ha01 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_add1_eval platform 0#usize (by omega), h0v, h1v]
  rw [ha01] at hs0
  obtain ⟨o2, hs1, ho2⟩ := row_loop_step_val platform j hj 1#usize (by omega) o1
  have ha12 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_add1_eval platform 1#usize (by omega), h1v, h2v]
  rw [ha12] at hs1
  obtain ⟨o3, hs2, ho3⟩ := row_loop_step_val platform j hj 2#usize (by omega) o2
  have ha23 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_add1_eval platform 2#usize (by omega), h2v, h3v]
  rw [ha23] at hs2
  obtain ⟨o4, hs3, ho4⟩ := row_loop_step_val platform j hj 3#usize (by omega) o3
  have ha34 : Usize.wrapping_add 3#usize 1#usize = 4#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_add1_eval platform 3#usize (by omega), h3v, h4v]
  rw [ha34] at hs3
  obtain ⟨o5, hs4, ho5⟩ := row_loop_step_val platform j hj 4#usize (by omega) o4
  have ha45 : Usize.wrapping_add 4#usize 1#usize = 5#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_add1_eval platform 4#usize (by omega), h4v, h5v]
  rw [ha45] at hs4
  have hs5 : transport.Variant.row_loop.body j { start := 5#usize, «end» := 5#usize } o5 =
      ok (ControlFlow.done o5) := by
    unfold transport.Variant.row_loop.body
    simp [usize_step_done, bind_ok]
  have hloop : transport.Variant.row_loop { start := 0#usize, «end» := 5#usize } j 0#usize = ok o5 := by
    unfold transport.Variant.row_loop
    rw [loop]; dsimp only; rw [hs0]; simp only [bind_tc_eq, bind_ok]
    rw [loop]; dsimp only; rw [hs1]; simp only [bind_tc_eq, bind_ok]
    rw [loop]; dsimp only; rw [hs2]; simp only [bind_tc_eq, bind_ok]
    rw [loop]; dsimp only; rw [hs3]; simp only [bind_tc_eq, bind_ok]
    rw [loop]; dsimp only; rw [hs4]; simp only [bind_tc_eq, bind_ok]
    rw [loop]; dsimp only; rw [hs5]; simp only [bind_tc_eq, bind_ok]
  have ht0 : (transport.TAU.val[0]!).val = 3 := by
    unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
  have ht1 : (transport.TAU.val[1]!).val = 4 := by
    unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
  have ht2 : (transport.TAU.val[2]!).val = 2 := by
    unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
  have ht3 : (transport.TAU.val[3]!).val = 0 := by
    unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
  have ht4 : (transport.TAU.val[4]!).val = 1 := by
    unfold transport.TAU; simp [Array.make, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
  refine ⟨o5, ?_, ?_⟩
  · have heq : transport.Variant.Insts.CoreCmpPartialEqVariant.eq .S2 .D = ok false := by
      unfold transport.Variant.Insts.CoreCmpPartialEqVariant.eq transport.Variant.read_discriminant
      dsimp only
      congr 1
      rw [decide_eq_false_iff_not]
      intro h
      have h1 : (1#isize).bv.toNat = 1 := by
        change (BitVec.ofNat System.Platform.numBits 1).toNat = 1
        rw [BitVec.toNat_ofNat]
        exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by decide)
      have h2 : (2#isize).bv.toNat = 2 := by
        change (BitVec.ofNat System.Platform.numBits 2).toNat = 2
        rw [BitVec.toNat_ofNat]
        exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by decide)
      have hv := congrArg (fun x : Isize => x.bv.toNat) h
      rw [h1, h2] at hv; omega
    unfold transport.Variant.row
    rw [heq]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact hloop
  · rw [ho5, ho4, ho3, ho2, ho1, h0v, h1v, h2v, h3v, h4v, ht0, ht1, ht2, ht3, ht4]
    unfold ProtocolRecords.s2Row
    dsimp only
    -- Check equality of 10-bit naturals by `Nat.eq_of_testBit_eq` or direct `Nat.or` on disjoint 2-bit blocks
    set a0 := j.val % 4
    set a1 := j.val / 4 % 4
    set a2 := j.val / 16 % 4
    set a3 := j.val / 64 % 4
    set a4 := j.val / 256 % 4
    have ha0 : a0 < 4 := Nat.mod_lt _ (by omega)
    have ha1 : a1 < 4 := Nat.mod_lt _ (by omega)
    have ha2 : a2 < 4 := Nat.mod_lt _ (by omega)
    have ha3 : a3 < 4 := Nat.mod_lt _ (by omega)
    have ha4 : a4 < 4 := Nat.mod_lt _ (by omega)
    have he0 : (j.val >>> 0) &&& 3 = a0 := by simp [a0, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    have he1 : (j.val >>> 2) &&& 3 = a1 := by
      rw [Nat.shiftRight_eq_div_pow]; simp [a1, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    have he2 : (j.val >>> 4) &&& 3 = a2 := by
      rw [Nat.shiftRight_eq_div_pow]; simp [a2, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    have he3 : (j.val >>> 6) &&& 3 = a3 := by
      rw [Nat.shiftRight_eq_div_pow]; simp [a3, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    have he4 : (j.val >>> 8) &&& 3 = a4 := by
      rw [Nat.shiftRight_eq_div_pow]; simp [a4, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    rw [show 2 * 0 = 0 by rfl, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl,
        show 2 * 3 = 6 by rfl, show 2 * 4 = 8 by rfl, he0, he1, he2, he3, he4]
    have hdisj : ∀ (x0 x1 x2 x3 x4 : Nat), x0 < 4 → x1 < 4 → x2 < 4 → x3 < 4 → x4 < 4 →
        ((((0 ||| (x0 <<< 6)) ||| (x1 <<< 8)) ||| (x2 <<< 4)) ||| (x3 <<< 0)) ||| (x4 <<< 2) =
          x0 * 64 + x1 * 256 + x2 * 16 + x3 + x4 * 4 := by
      intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
      -- Only 4^5 = 1024 cases, or `Nat.eq_of_testBit_eq`!
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.false_or, Nat.testBit_shiftLeft]
      have hsum : x0 * 64 + x1 * 256 + x2 * 16 + x3 + x4 * 4 =
          x3 + 4 * (x4 + 4 * (x2 + 4 * (x0 + 4 * x1))) := by ring
      rw [hsum]
      have htb : ∀ (c r k : Nat), c < 4 →
          (c + 4 * r).testBit k = if k < 2 then c.testBit k else r.testBit (k - 2) := by
        intro c r k hc
        by_cases hk : k < 2
        · simp only [hk, ↓reduceIte]
          have h1 : (c + 4 * r) / 2 ^ k = c / 2 ^ k + (4 / 2 ^ k) * r := by
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp [Nat.and_one_is_mod] <;> omega
        · simp only [hk, ↓reduceIte]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
            conv_lhs => rw [show k = 2 + (k - 2) by omega]
            rw [Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul,
              show (c + 4 * r) / 4 = r by omega]
      rw [htb x3 _ b h3]
      by_cases hb0 : b < 2
      · simp only [hb0, ↓reduceIte, show ¬ (6 ≤ b) by omega, show ¬ (8 ≤ b) by omega,
          show ¬ (4 ≤ b) by omega, show ¬ (2 ≤ b) by omega, decide_false, Bool.false_and,
          Bool.false_or, Bool.or_false, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero]
      · simp only [hb0, ↓reduceIte]
        rw [htb x4 _ (b - 2) h4]
        by_cases hb1 : b - 2 < 2
        · simp only [hb1, ↓reduceIte, show ¬ (6 ≤ b) by omega, show ¬ (8 ≤ b) by omega,
            show ¬ (4 ≤ b) by omega, show 2 ≤ b by omega, decide_false, decide_true,
            Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Nat.zero_le, Nat.sub_zero,
            Nat.testBit_lt_two_pow (show x3 < 2 ^ b by
              calc x3 < 4 := h3
                _ = 2 ^ 2 := by decide
                _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega))]
        · simp only [hb1, ↓reduceIte]
          rw [htb x2 _ (b - 2 - 2) h2]
          by_cases hb2 : b - 2 - 2 < 2
          · simp only [hb2, show b - 4 < 2 by omega, ↓reduceIte, show ¬ (6 ≤ b) by omega, show ¬ (8 ≤ b) by omega,
              show 4 ≤ b by omega, show 2 ≤ b by omega, show b - 2 - 2 = b - 4 by omega,
              decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
              Nat.zero_le, Nat.sub_zero,
              Nat.testBit_lt_two_pow (show x3 < 2 ^ b by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b); omega),
              Nat.testBit_lt_two_pow (show x4 < 2 ^ (b - 2) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 2); omega)]
          · simp only [hb2, ↓reduceIte]
            rw [htb x0 _ (b - 2 - 2 - 2) h0]
            by_cases hb3 : b - 2 - 2 - 2 < 2
            · simp only [hb3, show b - 6 < 2 by omega, ↓reduceIte, show 6 ≤ b by omega, show ¬ (8 ≤ b) by omega,
                show 4 ≤ b by omega, show 2 ≤ b by omega, show b - 2 - 2 - 2 = b - 6 by omega,
                decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
                Nat.zero_le, Nat.sub_zero,
                Nat.testBit_lt_two_pow (show x3 < 2 ^ b by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b); omega),
                Nat.testBit_lt_two_pow (show x4 < 2 ^ (b - 2) by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 2); omega),
                Nat.testBit_lt_two_pow (show x2 < 2 ^ (b - 4) by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 4); omega)]
            · simp only [hb3, ↓reduceIte, show 6 ≤ b by omega, show 8 ≤ b by omega,
                show 4 ≤ b by omega, show 2 ≤ b by omega, show b - 2 - 2 - 2 - 2 = b - 8 by omega,
                decide_true, Bool.true_and, Nat.zero_le, Nat.sub_zero,
                Nat.testBit_lt_two_pow (show x3 < 2 ^ b by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b); omega),
                Nat.testBit_lt_two_pow (show x4 < 2 ^ (b - 2) by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 2); omega),
                Nat.testBit_lt_two_pow (show x2 < 2 ^ (b - 4) by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 4); omega),
                Nat.testBit_lt_two_pow (show x0 < 2 ^ (b - 6) by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ b - 6); omega),
                Bool.false_or, Bool.or_false]
    exact hdisj a0 a1 a2 a3 a4 ha0 ha1 ha2 ha3 ha4

/-! ## 2. `transport.Variant.coefficients .S2`, `write_base`/`write_extension`, `base_coefficients`/`secure_coefficients` -/


end PTOP.R2L.Glue
