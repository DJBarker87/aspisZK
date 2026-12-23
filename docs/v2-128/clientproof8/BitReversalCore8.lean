import AspisV2Client.Funs
import Priv3.P9.Node

noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std Result
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## Faithful bit-reversal & `Result::is_err` lemmas (independent of `B12*`)

With `_root_.core.num.U8.reverse_bits` and `_root_.core.num.U32.reverse_bits`
defined in `AspisV2Prover/FunsExternal.lean` via bit-level `reverseBitsBv`,
and `_root_.core.result.Result.is_err` defined by pattern matching in
`AspisV2/FunsExternal.lean`, involution, spot checks, agreement with
`V2.ZK3.Honest.Trial.Domain.rev`, and `is_err` specification hold without
external axioms and can be imported into both the `coupling15`/`B12*` and
`compose.Experiment`/`AttemptComposeRefine` environments. -/

theorem reverseBitsBv_getLsbD {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) :
    (_root_.reverseBitsBv x).getLsbD i = x.getLsbD (w - 1 - i) := by
  unfold _root_.reverseBitsBv
  simp [hi]

theorem reverseBitsBv_involutive {w : Nat} (x : BitVec w) :
    _root_.reverseBitsBv (_root_.reverseBitsBv x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [reverseBitsBv_getLsbD _ i hi]
  have h1 : w - 1 - i < w := by omega
  rw [reverseBitsBv_getLsbD x (w - 1 - i) h1]
  have h2 : w - 1 - (w - 1 - i) = i := by omega
  rw [h2]

theorem u8_reverse_bits_involutive (x : U8) :
    (do let y ← _root_.core.num.U8.reverse_bits x; _root_.core.num.U8.reverse_bits y) = ok x := by
  cases x with
  | mk bv =>
    rw [_root_.core.num.U8.reverse_bits, bind_ok, _root_.core.num.U8.reverse_bits]
    congr 1
    exact congrArg (UScalar.mk (ty := .U8)) (reverseBitsBv_involutive bv)

theorem u32_reverse_bits_involutive (x : U32) :
    (do let y ← _root_.core.num.U32.reverse_bits x; _root_.core.num.U32.reverse_bits y) = ok x := by
  cases x with
  | mk bv =>
    rw [_root_.core.num.U32.reverse_bits, bind_ok, _root_.core.num.U32.reverse_bits]
    congr 1
    exact congrArg (UScalar.mk (ty := .U32)) (reverseBitsBv_involutive bv)

/-- Involution specialized to the exact input ranges invoked by the prover:
`1024 * i` (`i < 2048`) and `0..1023` on `u32`, and `2*i`, `2*i+1` (`i < 128`) on `u8`. -/
theorem reverse_bits_involutive_on_used_ranges :
    (∀ i : Usize, i.val < 2048 →
      let x := UScalar.cast .U32 (Usize.wrapping_mul i 1024#usize)
      (do let y ← AspisV2Client.core.num.U32.reverse_bits x; AspisV2Client.core.num.U32.reverse_bits y) = ok x) ∧
    (∀ i : Usize, i.val < 1024 →
      let x := UScalar.cast .U32 i
      (do let y ← AspisV2Client.core.num.U32.reverse_bits x; AspisV2Client.core.num.U32.reverse_bits y) = ok x) ∧
    (∀ i : Usize, i.val < 128 →
      let x0 := UScalar.cast .U8 (Usize.wrapping_mul 2#usize i)
      let x1 := UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize)
      (do let y ← AspisV2Client.core.num.U8.reverse_bits x0; AspisV2Client.core.num.U8.reverse_bits y) = ok x0 ∧
      (do let y ← AspisV2Client.core.num.U8.reverse_bits x1; AspisV2Client.core.num.U8.reverse_bits y) = ok x1) :=
  ⟨fun _ _ => u32_reverse_bits_involutive _,
   fun _ _ => u32_reverse_bits_involutive _,
   fun _ _ => ⟨u8_reverse_bits_involutive _, u8_reverse_bits_involutive _⟩⟩

/-- Concrete bit-reversal spot checks verifying endianness/bit-order agreement with Rust. -/
theorem reverse_bits_spot_checks :
    _root_.core.num.U32.reverse_bits 0#u32 = ok 0#u32 ∧
    _root_.core.num.U32.reverse_bits 1#u32 = ok 2147483648#u32 ∧
    _root_.core.num.U32.reverse_bits 1024#u32 = ok 2097152#u32 ∧
    _root_.core.num.U8.reverse_bits 1#u8 = ok 128#u8 ∧
    _root_.core.num.U8.reverse_bits 177#u8 = ok 141#u8 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact arithmetic correspondence between bit-level `reverseBitsBv` and the
recursive domain bit-reversal `V2.ZK3.Honest.Trial.Domain.rev`. -/
theorem reverseBitsBv_toNat_eq_rev :
    ∀ {w : Nat} (x : BitVec w),
      (_root_.reverseBitsBv x).toNat = V2.ZK3.Honest.Trial.Domain.rev w x.toNat
  | 0, x => by
    simp only [V2.ZK3.Honest.Trial.Domain.rev]
    have hlt := (_root_.reverseBitsBv x).isLt
    omega
  | w + 1, x => by
    rw [V2.ZK3.Honest.Trial.Domain.rev]
    have hsplit : ∀ (y : BitVec (w + 1)),
        y.toNat = (if y.getLsbD w then 1 else 0) * 2 ^ w + (y.setWidth w).toNat := by
      intro y
      have hdiv : y.toNat / 2 ^ w = if y.getLsbD w then 1 else 0 := by
        have hbit : y.getLsbD w = Nat.testBit y.toNat w := rfl
        rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt2 : y.toNat < 2 ^ w * 2 := by
          have h := y.isLt
          rw [Nat.pow_succ] at h
          exact h
        have hq : y.toNat / 2 ^ w < 2 := Nat.div_lt_of_lt_mul hlt2
        cases hq_val : y.toNat / 2 ^ w with
        | zero => simp
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          simp
      have hmod : (y.setWidth w).toNat = y.toNat % 2 ^ w := BitVec.toNat_setWidth w y
      have hdm := (Nat.div_add_mod y.toNat (2 ^ w)).symm
      rw [hdiv, mul_comm] at hdm
      rw [hmod]
      exact hdm
    rw [hsplit (_root_.reverseBitsBv x)]
    have hmsb : (_root_.reverseBitsBv x).getLsbD w = (x.toNat % 2 == 1) := by
      rw [reverseBitsBv_getLsbD x w (by omega)]
      have h0 : w + 1 - 1 - w = 0 := by omega
      rw [h0]
      change Nat.testBit x.toNat 0 = (x.toNat % 2 == 1)
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
    have hfirst : (if (_root_.reverseBitsBv x).getLsbD w then 1 else 0) = x.toNat % 2 := by
      rw [hmsb]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
    rw [hfirst]
    let x' : BitVec w := (x >>> 1).setWidth w
    have htrunc : (_root_.reverseBitsBv x).setWidth w = _root_.reverseBitsBv x' := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
          reverseBitsBv_getLsbD x i (by omega),
          reverseBitsBv_getLsbD x' i hi]
      have hsub1 : w + 1 - 1 - i = (w - 1 - i) + 1 := by omega
      have hsub2 : w - 1 - i < w := by omega
      rw [hsub1]
      simp only [x', BitVec.getLsbD_setWidth, decide_eq_true hsub2, Bool.true_and,
        BitVec.getLsbD_ushiftRight]
      simp [Nat.add_comm]
    have hx' : x'.toNat = x.toNat / 2 := by
      change ((x >>> 1).setWidth w).toNat = x.toNat / 2
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hlt2 : x.toNat < 2 ^ w * 2 := by
        have h := x.isLt
        rw [Nat.pow_succ] at h
        exact h
      have hlt : x.toNat / 2 < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
      exact Nat.mod_eq_of_lt hlt
    rw [htrunc, reverseBitsBv_toNat_eq_rev x', hx']

theorem u8_reverse_bits_eq_rev (x : U8)
    (hlt : V2.ZK3.Honest.Trial.Domain.rev 8 x.val < 2 ^ 8) :
    _root_.core.num.U8.reverse_bits x =
      Result.ok (UScalar.ofNatCore (ty := .U8) (V2.ZK3.Honest.Trial.Domain.rev 8 x.val) hlt) := by
  unfold _root_.core.num.U8.reverse_bits UScalar.ofNatCore
  apply congrArg Result.ok
  apply congrArg (UScalar.mk (ty := .U8))
  apply BitVec.eq_of_toNat_eq
  rw [reverseBitsBv_toNat_eq_rev x.bv]
  rfl

theorem u32_reverse_bits_eq_rev (x : U32)
    (hlt : V2.ZK3.Honest.Trial.Domain.rev 32 x.val < 2 ^ 32) :
    _root_.core.num.U32.reverse_bits x =
      Result.ok (UScalar.ofNatCore (ty := .U32) (V2.ZK3.Honest.Trial.Domain.rev 32 x.val) hlt) := by
  unfold _root_.core.num.U32.reverse_bits UScalar.ofNatCore
  apply congrArg Result.ok
  apply congrArg (UScalar.mk (ty := .U32))
  apply BitVec.eq_of_toNat_eq
  rw [reverseBitsBv_toNat_eq_rev x.bv]
  rfl

/-- Faithful pattern-match specification of `_root_.core.result.Result.is_err`. -/
theorem result_is_err_eq {T E : Type} (r : core.result.Result T E) :
    _root_.core.result.Result.is_err r =
      Result.ok (match r with | .Err _ => true | .Ok _ => false) := by
  cases r <;> rfl

#print axioms reverseBitsBv_involutive
#print axioms u8_reverse_bits_involutive
#print axioms u32_reverse_bits_involutive
#print axioms reverse_bits_involutive_on_used_ranges
#print axioms reverse_bits_spot_checks
#print axioms reverseBitsBv_toNat_eq_rev
#print axioms u8_reverse_bits_eq_rev
#print axioms u32_reverse_bits_eq_rev
#print axioms result_is_err_eq
end V2.ClientProof
