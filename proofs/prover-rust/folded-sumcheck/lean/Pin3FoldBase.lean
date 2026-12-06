import ProverAspis.Funs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev M31P : Nat := 2147483647
abbrev M31Exact := ZMod M31P
abbrev CM31Exact := QuadraticAlgebra M31Exact (-1 : M31Exact) 0
abbrev QM31Exact := QuadraticAlgebra CM31Exact (⟨2, 1⟩ : CM31Exact) 0

def CanonM31 (x : aspis_core.field.M31) : Prop := x.val < M31P
def CanonCM31 (x : aspis_core.field.CM31) : Prop := CanonM31 x.a ∧ CanonM31 x.b
def CanonQM31 (x : aspis_core.field.QM31) : Prop := CanonCM31 x.c0 ∧ CanonCM31 x.c1

def absM31 (x : aspis_core.field.M31) : M31Exact := (x.val : M31Exact)
def absCM31 (x : aspis_core.field.CM31) : CM31Exact := ⟨absM31 x.a, absM31 x.b⟩
def absQM31 (x : aspis_core.field.QM31) : QM31Exact := ⟨absCM31 x.c0, absCM31 x.c1⟩

def ColumnShape (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) : Prop :=
  ∀ lane : Nat, lane < 29 → (columns.val[lane]!).val.length = 1024

/-! ### Loop stepping lemmas -/

theorem loop_cont_step {α β : Type} (body : α → Result (ControlFlow α β))
    (x y : α) (z : Result β) (h : body x = ok (.cont y))
    (rest : loop body y = z) : loop body x = z := by
  unfold loop
  rw [h]
  simpa only [bind_tc_eq, bind_ok] using rest

theorem loop_done_step {α β : Type} (body : α → Result (ControlFlow α β))
    (x : α) (y : β) (h : body x = ok (.done y)) : loop body x = ok y := by
  unfold loop
  rw [h]
  simp only [bind_tc_eq, bind_ok]

/-! ### Usize / U32 / U64 arithmetic helpers -/

theorem usize_numBits_cases :
    UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
  simp [UScalarTy.numBits, System.Platform.numBits_eq]

theorem usize_size_ge : 4294967296 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  rcases usize_numBits_cases with h | h <;> rw [h] <;> norm_num

theorem usize_wrapping_add_val (a b : Usize) (h : a.val + b.val < 4294967296) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs := usize_size_ge
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_wrapping_mul_val (a b : Usize) (h : a.val * b.val < 4294967296) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have hs := usize_size_ge
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_wrapping_shl_val (a : Usize) (s : U32) (hs : s.val < 32)
    (hbound : a.val * 2 ^ s.val < 4294967296) :
    (Usize.wrapping_shl a s).val = a.val * 2 ^ s.val := by
  have hmod : s.val % UScalarTy.Usize.numBits = s.val := by
    rcases usize_numBits_cases with h | h <;> rw [h] <;> omega
  have hsize := usize_size_ge
  rw [UScalar.size_def] at hsize
  change (a.bv <<< (s.val % UScalarTy.Usize.numBits)).toNat = a.val * 2 ^ s.val
  rw [hmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (a.val * 2 ^ s.val) % 2 ^ UScalarTy.Usize.numBits = a.val * 2 ^ s.val
  exact Nat.mod_eq_of_lt (by omega)

theorem nat_or_eq_add_of_mul_pow (q b k : Nat) (hb : b < 2 ^ k) :
    (q * 2 ^ k) ||| b = q * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hq : q * 2 ^ (k + 1) = 2 * (q * 2 ^ k) := by ring
    have hbd : b / 2 < 2 ^ k := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have h1 : (q * 2 ^ (k + 1)) % 2 = 0 := by rw [hq]; omega
      have h2 : (q * 2 ^ (k + 1) + b) % 2 = b % 2 := by rw [hq]; omega
      simp [h1, h2]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (q * 2 ^ (k + 1)) / 2 = q * 2 ^ k := by rw [hq]; omega
      have h2 : (q * 2 ^ (k + 1) + b) / 2 = q * 2 ^ k + b / 2 := by rw [hq]; omega
      rw [h1, h2, ← ih (b / 2) hbd, Nat.testBit_or]

theorem usize_or_val_of_lt (a b : Usize) (k : Nat)
    (ha : a.val % 2 ^ k = 0) (hb : b.val < 2 ^ k) :
    (a ||| b).val = a.val + b.val := by
  change (a.bv ||| b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_or]
  have hmul : a.bv.toNat = (a.bv.toNat / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod a.bv.toNat (2 ^ k)
    have ha' : a.bv.toNat % 2 ^ k = 0 := ha
    rw [ha', add_zero] at this
    rw [Nat.mul_comm]; exact this.symm
  rw [hmul]
  exact nat_or_eq_add_of_mul_pow (a.bv.toNat / 2 ^ k) b.bv.toNat k hb

theorem u32_wrapping_add_val (a b : U32) (h : a.val + b.val < 4294967296) :
    (U32.wrapping_add a b).val = a.val + b.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  change (a.val + b.val) % 4294967296 = a.val + b.val
  omega

theorem u32_wrapping_sub_val (a b : U32) (h : b.val ≤ a.val) :
    (U32.wrapping_sub a b).val = a.val - b.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  have ha : a.val < 4294967296 := a.hBounds
  change (a.val + (4294967296 - b.val)) % 4294967296 = a.val - b.val
  omega

/-! ### Canonical injectivity and constants -/

theorem m31_decode_injective (a b : aspis_core.field.M31)
    (ca : CanonM31 a) (cb : CanonM31 b) (he : absM31 a = absM31 b) : a = b := by
  have h := congrArg ZMod.val he
  simp only [absM31, ZMod.val_natCast] at h
  rw [Nat.mod_eq_of_lt ca, Nat.mod_eq_of_lt cb] at h
  exact UScalar.eq_of_val_eq h

theorem cm31_decode_injective (a b : aspis_core.field.CM31)
    (ca : CanonCM31 a) (cb : CanonCM31 b) (he : absCM31 a = absCM31 b) : a = b := by
  have h0 : a.a = b.a := m31_decode_injective _ _ ca.1 cb.1 (congrArg QuadraticAlgebra.re he)
  have h1 : a.b = b.b := m31_decode_injective _ _ ca.2 cb.2 (congrArg QuadraticAlgebra.im he)
  cases a; cases b; simp only at h0 h1; subst h0; subst h1; rfl

theorem qm31_decode_injective (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (he : absQM31 a = absQM31 b) : a = b := by
  have h0 : a.c0 = b.c0 := cm31_decode_injective _ _ ca.1 cb.1 (congrArg QuadraticAlgebra.re he)
  have h1 : a.c1 = b.c1 := cm31_decode_injective _ _ ca.2 cb.2 (congrArg QuadraticAlgebra.im he)
  cases a; cases b; simp only at h0 h1; subst h0; subst h1; rfl

theorem qm31_zero_canon : CanonQM31 aspis_core.field.QM31.ZERO := by
  unfold aspis_core.field.QM31.ZERO
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [CanonM31, M31P]

theorem qm31_zero_abs : absQM31 aspis_core.field.QM31.ZERO = 0 := by
  unfold aspis_core.field.QM31.ZERO
  ext <;> simp [absQM31, absCM31, absM31]

theorem qm31_one_canon : CanonQM31 aspis_core.field.QM31.ONE := by
  unfold aspis_core.field.QM31.ONE
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [CanonM31, M31P]

theorem qm31_one_abs : absQM31 aspis_core.field.QM31.ONE = 1 := by
  unfold aspis_core.field.QM31.ONE
  ext <;> simp [absQM31, absCM31, absM31]

theorem qm31_eq_spec (a b : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b =
      ok (decide (a.c0.a = b.c0.a ∧ a.c0.b = b.c0.b ∧ a.c1.a = b.c1.a ∧ a.c1.b = b.c1.b)) := by
  cases a with | mk a0 a1 =>
  cases a0 with | mk a00 a01 =>
  cases a1 with | mk a10 a11 =>
  cases b with | mk b0 b1 =>
  cases b0 with | mk b00 b01 =>
  cases b1 with | mk b10 b11 =>
  unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  by_cases h1 : a00 = b00 <;> by_cases h2 : a01 = b01 <;>
    by_cases h3 : a10 = b10 <;> by_cases h4 : a11 = b11 <;>
    simp [h1, h2, h3, h4, bind_tc_eq, bind_ok]

theorem qm31_eq_canon_spec (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b =
      ok (decide (absQM31 a = absQM31 b)) := by
  rw [qm31_eq_spec]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · have hne : absQM31 a ≠ absQM31 b := fun he => h (qm31_decode_injective a b ca cb he)
    have hneq : ¬ (a.c0.a = b.c0.a ∧ a.c0.b = b.c0.b ∧ a.c1.a = b.c1.a ∧ a.c1.b = b.c1.b) := by
      intro ⟨h1, h2, h3, h4⟩
      apply h
      cases a with | mk a0 a1 =>
      cases a0; cases a1
      cases b with | mk b0 b1 =>
      cases b0; cases b1
      simp only at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; rfl
    simp [hneq, hne]

/-! ### M31 operational specs -/

private theorem m31p_val : aspis_core.field.P.val = M31P := by
  unfold aspis_core.field.P M31P; decide

theorem m31_add_spec (a b : aspis_core.field.M31) (ca : CanonM31 a) (cb : CanonM31 b) :
    ∃ r, aspis_core.field.M31.add a b = ok r ∧ CanonM31 r ∧ absM31 r = absM31 a + absM31 b := by
  unfold aspis_core.field.M31.add
  simp only [lift, bind_tc_eq, bind_ok]
  have hp := m31p_val
  have hca : a.val < M31P := ca
  have hcb : b.val < M31P := cb
  have hs : (U32.wrapping_add a b).val = a.val + b.val :=
    u32_wrapping_add_val a b (by unfold M31P at hca hcb; omega)
  by_cases hge : U32.wrapping_add a b ≥ aspis_core.field.P
  · simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok]
    have hge' : M31P ≤ a.val + b.val := by
      have : aspis_core.field.P.val ≤ (U32.wrapping_add a b).val := hge
      omega
    have hsub : (U32.wrapping_sub (U32.wrapping_add a b) aspis_core.field.P).val = a.val + b.val - M31P := by
      rw [u32_wrapping_sub_val (U32.wrapping_add a b) aspis_core.field.P (by rw [hs, hp]; omega), hs, hp]
    refine ⟨U32.wrapping_sub (U32.wrapping_add a b) aspis_core.field.P, rfl, ?_, ?_⟩
    · show (U32.wrapping_sub (U32.wrapping_add a b) aspis_core.field.P).val < M31P
      rw [hsub]; omega
    · simp only [absM31, hsub]
      have hcast : ((a.val + b.val - M31P : Nat) : M31Exact) + (M31P : M31Exact) =
          ((a.val + b.val : Nat) : M31Exact) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hge']
      have hp0 : (M31P : M31Exact) = 0 := ZMod.natCast_self M31P
      rw [hp0, add_zero, Nat.cast_add] at hcast
      exact hcast
  · simp only [hge, ↓reduceIte]
    refine ⟨U32.wrapping_add a b, rfl, ?_, ?_⟩
    · have hlt : (U32.wrapping_add a b).val < aspis_core.field.P.val := by
        by_contra h; exact hge (Nat.le_of_not_lt h)
      show (U32.wrapping_add a b).val < M31P
      omega
    · simp only [absM31, hs, Nat.cast_add]

theorem m31_double_spec (a : aspis_core.field.M31) (ca : CanonM31 a) :
    ∃ r, aspis_core.field.M31.double a = ok r ∧ CanonM31 r ∧ absM31 r = absM31 a + absM31 a := by
  unfold aspis_core.field.M31.double
  exact m31_add_spec a a ca ca

theorem m31_sub_spec (a b : aspis_core.field.M31) (ca : CanonM31 a) (cb : CanonM31 b) :
    ∃ r, aspis_core.field.M31.sub a b = ok r ∧ CanonM31 r ∧ absM31 r = absM31 a - absM31 b := by
  unfold aspis_core.field.M31.sub
  simp only [lift, bind_tc_eq, bind_ok]
  have hp := m31p_val
  have hca : a.val < M31P := ca
  have hcb : b.val < M31P := cb
  have hi : (U32.wrapping_add a aspis_core.field.P).val = a.val + M31P := by
    rw [u32_wrapping_add_val a aspis_core.field.P (by rw [hp]; unfold M31P at hca ⊢; omega), hp]
  have hs : (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val = a.val + M31P - b.val := by
    rw [u32_wrapping_sub_val _ b (by rw [hi]; omega), hi]
  by_cases hge : U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b ≥ aspis_core.field.P
  · simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok]
    have hge' : M31P ≤ a.val + M31P - b.val := by
      have : aspis_core.field.P.val ≤ (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val := hge
      omega
    have hsub : (U32.wrapping_sub (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b)
        aspis_core.field.P).val = a.val + M31P - b.val - M31P := by
      rw [u32_wrapping_sub_val _ aspis_core.field.P (by rw [hs, hp]; omega), hs, hp]
    refine ⟨_, rfl, ?_, ?_⟩
    · show (U32.wrapping_sub (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b)
        aspis_core.field.P).val < M31P
      rw [hsub]; omega
    · simp only [absM31, hsub]
      have hba : b.val ≤ a.val := by omega
      have hval : a.val + M31P - b.val - M31P = a.val - b.val := by omega
      rw [hval]
      have hcast : ((a.val - b.val : Nat) : M31Exact) + (b.val : M31Exact) = (a.val : M31Exact) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hba]
      exact eq_sub_of_add_eq hcast
  · simp only [hge, ↓reduceIte]
    have hlt : a.val + M31P - b.val < M31P := by
      have : ¬ aspis_core.field.P.val ≤ (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val := hge
      omega
    refine ⟨_, rfl, ?_, ?_⟩
    · show (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val < M31P
      rw [hs]; exact hlt
    · simp only [absM31, hs]
      have hcast : ((a.val + M31P - b.val : Nat) : M31Exact) + (b.val : M31Exact) =
          (a.val : M31Exact) + (M31P : M31Exact) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add]
      have hp0 : (M31P : M31Exact) = 0 := ZMod.natCast_self M31P
      rw [hp0, add_zero] at hcast
      exact eq_sub_of_add_eq hcast

theorem reduce_u64_spec (x : U64) (hx : x.val < (2 * M31P) * (2 * M31P)) :
    ∃ r, aspis_core.field.reduce_u64 x = ok r ∧ CanonM31 r ∧ absM31 r = (x.val : M31Exact) := by
  unfold aspis_core.field.reduce_u64
  simp only [lift, bind_tc_eq, bind_ok]
  have hp := m31p_val
  let p64 : U64 := UScalar.cast .U64 aspis_core.field.P
  have hcastP : p64.val = M31P := by
    show (UScalar.cast .U64 aspis_core.field.P).val = M31P
    rw [UScalar.cast_val_eq, hp]
    unfold M31P; decide
  have hmask : ∀ y : U64, (y &&& p64).val = y.val % 2 ^ 31 := by
    intro y
    change (y.bv &&& p64.bv).toNat = y.bv.toNat % 2 ^ 31
    rw [BitVec.toNat_and, show p64.bv.toNat = 2 ^ 31 - 1 by
      have := hcastP; unfold M31P at this; exact this]
    exact Nat.and_two_pow_sub_one_eq_mod y.bv.toNat 31
  have hshr : ∀ y : U64, (U64.wrapping_shr y 31#u32).val = y.val / 2 ^ 31 := by
    intro y
    change (y.bv >>> ((31#u32).val % UScalarTy.U64.numBits)).toNat = y.bv.toNat / 2 ^ 31
    have hm : (31#u32).val % UScalarTy.U64.numBits = 31 := by decide
    rw [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hadd64 : ∀ a b : U64, a.val + b.val < 2 ^ 64 → (U64.wrapping_add a b).val = a.val + b.val := by
    intro a b hab
    rw [U64.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt hab
  set x1 := U64.wrapping_add (x &&& p64) (U64.wrapping_shr x 31#u32)
  have hx1_val : x1.val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
    rw [hadd64 _ _ (by rw [hmask, hshr]; unfold M31P at hx; omega), hmask, hshr]
  have hx1_lt : x1.val < 2 ^ 31 + 2 ^ 33 := by unfold M31P at hx; omega
  set x2 := U64.wrapping_add (x1 &&& p64) (U64.wrapping_shr x1 31#u32)
  have hx2_val : x2.val = x1.val % 2 ^ 31 + x1.val / 2 ^ 31 := by
    rw [hadd64 _ _ (by rw [hmask, hshr]; omega), hmask, hshr]
  have hx2_lt : x2.val < 2 * M31P := by unfold M31P; omega
  set x3 : U32 := UScalar.cast .U32 x2
  have hx3_val : x3.val = x2.val := by
    rw [UScalar.cast_val_eq]
    have h32 : 2 ^ UScalarTy.U32.numBits = 4294967296 := by decide
    rw [h32]
    exact Nat.mod_eq_of_lt (by unfold M31P at hx2_lt; omega)
  have hp0 : (M31P : M31Exact) = 0 := ZMod.natCast_self M31P
  have hpow : ((2 ^ 31 : Nat) : M31Exact) = 1 := by
    have h231 : (2 ^ 31 : Nat) = M31P + 1 := by unfold M31P; decide
    rw [h231, Nat.cast_add, hp0, zero_add, Nat.cast_one]
  have hred : ∀ n : Nat, ((n % 2 ^ 31 + n / 2 ^ 31 : Nat) : M31Exact) = (n : M31Exact) := by
    intro n
    have hdiv := Nat.div_add_mod n (2 ^ 31)
    calc ((n % 2 ^ 31 + n / 2 ^ 31 : Nat) : M31Exact)
        = ((n % 2 ^ 31 : Nat) : M31Exact) + ((n / 2 ^ 31 : Nat) : M31Exact) := by rw [Nat.cast_add]
      _ = ((2 ^ 31 : Nat) : M31Exact) * ((n / 2 ^ 31 : Nat) : M31Exact) +
            ((n % 2 ^ 31 : Nat) : M31Exact) := by rw [hpow, one_mul, add_comm]
      _ = ((2 ^ 31 * (n / 2 ^ 31) + n % 2 ^ 31 : Nat) : M31Exact) := by
          rw [Nat.cast_add, Nat.cast_mul]
      _ = (n : M31Exact) := by rw [hdiv]
  have hx3_mod : (x3.val : M31Exact) = (x.val : M31Exact) := by
    rw [hx3_val, hx2_val, hred x1.val, hx1_val, hred x.val]
  by_cases hge : x3 ≥ aspis_core.field.P
  · simp only [hge, ↓reduceIte]
    have hge' : M31P ≤ x3.val := by
      have : aspis_core.field.P.val ≤ x3.val := hge
      omega
    have hsub : (U32.wrapping_sub x3 aspis_core.field.P).val = x3.val - M31P := by
      rw [u32_wrapping_sub_val x3 aspis_core.field.P (by rw [hp]; omega), hp]
    refine ⟨U32.wrapping_sub x3 aspis_core.field.P, rfl, ?_, ?_⟩
    · show (U32.wrapping_sub x3 aspis_core.field.P).val < M31P
      rw [hsub]; omega
    · simp only [absM31, hsub]
      have hcast : ((x3.val - M31P : Nat) : M31Exact) + (M31P : M31Exact) = (x3.val : M31Exact) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hge']
      rw [hp0, add_zero] at hcast
      exact hcast.trans hx3_mod
  · simp only [hge, ↓reduceIte]
    have hlt : x3.val < M31P := by
      have : ¬ aspis_core.field.P.val ≤ x3.val := hge
      omega
    exact ⟨x3, rfl, hlt, hx3_mod⟩

theorem m31_mul_spec (a b : aspis_core.field.M31) (ca : CanonM31 a) (cb : CanonM31 b) :
    ∃ r, aspis_core.field.M31.mul a b = ok r ∧ CanonM31 r ∧ absM31 r = absM31 a * absM31 b := by
  unfold aspis_core.field.M31.mul
  simp only [lift, bind_tc_eq, bind_ok]
  have hca : a.val < M31P := ca
  have hcb : b.val < M31P := cb
  have h64 : 2 ^ UScalarTy.U64.numBits = 2 ^ 64 := by decide
  have ha : (UScalar.cast .U64 a).val = a.val := by
    rw [UScalar.cast_val_eq, h64]
    exact Nat.mod_eq_of_lt (by unfold M31P at hca; omega)
  have hb : (UScalar.cast .U64 b).val = b.val := by
    rw [UScalar.cast_val_eq, h64]
    exact Nat.mod_eq_of_lt (by unfold M31P at hcb; omega)
  have hmul : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [U64.wrapping_mul_val_eq, UScalar.size_def, ha, hb]
    have : a.val * b.val < 2 ^ 64 := by unfold M31P at hca hcb; nlinarith
    exact Nat.mod_eq_of_lt this
  have hlt : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val < (2 * M31P) * (2 * M31P) := by
    rw [hmul]; unfold M31P at hca hcb; nlinarith
  obtain ⟨r, hr, hcr, har⟩ := reduce_u64_spec _ hlt
  refine ⟨r, by simp only [hr, bind_tc_eq, bind_ok], hcr, ?_⟩
  rw [har, hmul, Nat.cast_mul]; rfl

/-! ### CM31 and QM31 operational specs -/

theorem cm31_add_spec (a b : aspis_core.field.CM31) (ca : CanonCM31 a) (cb : CanonCM31 b) :
    ∃ r, aspis_core.field.CM31.add a b = ok r ∧ CanonCM31 r ∧ absCM31 r = absCM31 a + absCM31 b := by
  unfold aspis_core.field.CM31.add
  obtain ⟨ra, hra, hca, haa⟩ := m31_add_spec a.a b.a ca.1 cb.1
  obtain ⟨rb, hrb, hcb, hab⟩ := m31_add_spec a.b b.b ca.2 cb.2
  refine ⟨{ a := ra, b := rb }, by simp only [hra, hrb, bind_tc_eq, bind_ok], ⟨hca, hcb⟩, ?_⟩
  ext <;> simp [absCM31, haa, hab]

theorem cm31_sub_spec (a b : aspis_core.field.CM31) (ca : CanonCM31 a) (cb : CanonCM31 b) :
    ∃ r, aspis_core.field.CM31.sub a b = ok r ∧ CanonCM31 r ∧ absCM31 r = absCM31 a - absCM31 b := by
  unfold aspis_core.field.CM31.sub
  obtain ⟨ra, hra, hca, haa⟩ := m31_sub_spec a.a b.a ca.1 cb.1
  obtain ⟨rb, hrb, hcb, hab⟩ := m31_sub_spec a.b b.b ca.2 cb.2
  refine ⟨{ a := ra, b := rb }, by simp only [hra, hrb, bind_tc_eq, bind_ok], ⟨hca, hcb⟩, ?_⟩
  ext <;> simp [absCM31, haa, hab]

theorem mul_by_r_spec (x : aspis_core.field.CM31) (cx : CanonCM31 x) :
    ∃ r, aspis_core.field.mul_by_r x = ok r ∧ CanonCM31 r ∧
      absCM31 r = (⟨2, 1⟩ : CM31Exact) * absCM31 x := by
  unfold aspis_core.field.mul_by_r
  obtain ⟨m, hm, hcm, ham⟩ := m31_double_spec x.a cx.1
  obtain ⟨m1, hm1, hcm1, ham1⟩ := m31_sub_spec m x.b hcm cx.2
  obtain ⟨m2, hm2, hcm2, ham2⟩ := m31_double_spec x.b cx.2
  obtain ⟨m3, hm3, hcm3, ham3⟩ := m31_add_spec x.a m2 cx.1 hcm2
  refine ⟨{ a := m1, b := m3 },
    by simp only [hm, hm1, hm2, hm3, bind_tc_eq, bind_ok], ⟨hcm1, hcm3⟩, ?_⟩
  ext <;> simp [absCM31, ham1, ham3, ham, ham2] <;> ring

theorem cm31_mul_spec (a b : aspis_core.field.CM31) (ca : CanonCM31 a) (cb : CanonCM31 b) :
    ∃ r, aspis_core.field.CM31.mul a b = ok r ∧ CanonCM31 r ∧ absCM31 r = absCM31 a * absCM31 b := by
  unfold aspis_core.field.CM31.mul
  obtain ⟨m0, hm0, hcm0, ham0⟩ := m31_mul_spec a.a b.a ca.1 cb.1
  obtain ⟨m1, hm1, hcm1, ham1⟩ := m31_mul_spec a.b b.b ca.2 cb.2
  simp only [hm0, hm1, lift, bind_ok]
  have hfrom : ∀ u : U32, (core.convert.num.FromU64U32.from u).val = u.val := fun u => by
    unfold core.convert.num.FromU64U32.from
    change (BitVec.setWidth 64 u.bv).toNat = u.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have : u.bv.toNat < 2 ^ 32 := u.bv.isLt; omega)
  have hadd64 : ∀ u v : U64, u.val + v.val < 2 ^ 64 → (U64.wrapping_add u v).val = u.val + v.val := by
    intro u v huv; rw [U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt huv
  have ha0 : a.a.val < M31P := ca.1
  have ha1 : a.b.val < M31P := ca.2
  have hb0 : b.a.val < M31P := cb.1
  have hb1 : b.b.val < M31P := cb.2
  set s1 := U64.wrapping_add (core.convert.num.FromU64U32.from a.a) (core.convert.num.FromU64U32.from a.b)
  set s2 := U64.wrapping_add (core.convert.num.FromU64U32.from b.a) (core.convert.num.FromU64U32.from b.b)
  have hs1 : s1.val = a.a.val + a.b.val := by
    rw [hadd64 _ _ (by rw [hfrom, hfrom]; unfold M31P at ha0 ha1; omega), hfrom, hfrom]
  have hs2 : s2.val = b.a.val + b.b.val := by
    rw [hadd64 _ _ (by rw [hfrom, hfrom]; unfold M31P at hb0 hb1; omega), hfrom, hfrom]
  have hprod : (U64.wrapping_mul s1 s2).val = (a.a.val + a.b.val) * (b.a.val + b.b.val) := by
    rw [U64.wrapping_mul_val_eq, UScalar.size_def, hs1, hs2]
    have : (a.a.val + a.b.val) * (b.a.val + b.b.val) < 2 ^ 64 := by
      unfold M31P at ha0 ha1 hb0 hb1; nlinarith
    exact Nat.mod_eq_of_lt this
  have hlt : (U64.wrapping_mul s1 s2).val < (2 * M31P) * (2 * M31P) := by
    rw [hprod]; unfold M31P at ha0 ha1 hb0 hb1; nlinarith
  obtain ⟨m2, hm2, hcm2, ham2⟩ := reduce_u64_spec (U64.wrapping_mul s1 s2) hlt
  have hm2' : aspis_core.field.M31.reduce_u64 (U64.wrapping_mul s1 s2) = ok m2 := by
    unfold aspis_core.field.M31.reduce_u64; simp only [hm2, bind_tc_eq, bind_ok]
  obtain ⟨m, hm, hcm, ham⟩ := m31_sub_spec m0 m1 hcm0 hcm1
  obtain ⟨m3, hm3, hcm3, ham3⟩ := m31_sub_spec m2 m0 hcm2 hcm0
  obtain ⟨m4, hm4, hcm4, ham4⟩ := m31_sub_spec m3 m1 hcm3 hcm1
  refine ⟨{ a := m, b := m4 }, ?_, ⟨hcm, hcm4⟩, ?_⟩
  · simp only [hm2', hm, hm3, hm4, bind_tc_eq, bind_ok]
  · ext
    · simp only [absCM31, QuadraticAlgebra.re_mul, ham, ham0, ham1]; ring
    · simp only [absCM31, QuadraticAlgebra.im_mul, ham4, ham3, ham2, hprod, ham0, ham1]
      simp only [absM31, Nat.cast_mul, Nat.cast_add]; ring

theorem qm31_add_spec (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    ∃ r, aspis_core.field.QM31.add a b = ok r ∧ CanonQM31 r ∧ absQM31 r = absQM31 a + absQM31 b := by
  unfold aspis_core.field.QM31.add
  obtain ⟨r0, hr0, hc0, ha0⟩ := cm31_add_spec a.c0 b.c0 ca.1 cb.1
  obtain ⟨r1, hr1, hc1, ha1⟩ := cm31_add_spec a.c1 b.c1 ca.2 cb.2
  refine ⟨{ c0 := r0, c1 := r1 }, by simp only [hr0, hr1, bind_tc_eq, bind_ok], ⟨hc0, hc1⟩, ?_⟩
  ext <;> simp [absQM31, ha0, ha1]

theorem qm31_sub_spec (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    ∃ r, aspis_core.field.QM31.sub a b = ok r ∧ CanonQM31 r ∧ absQM31 r = absQM31 a - absQM31 b := by
  unfold aspis_core.field.QM31.sub
  obtain ⟨r0, hr0, hc0, ha0⟩ := cm31_sub_spec a.c0 b.c0 ca.1 cb.1
  obtain ⟨r1, hr1, hc1, ha1⟩ := cm31_sub_spec a.c1 b.c1 ca.2 cb.2
  refine ⟨{ c0 := r0, c1 := r1 }, by simp only [hr0, hr1, bind_tc_eq, bind_ok], ⟨hc0, hc1⟩, ?_⟩
  ext <;> simp [absQM31, ha0, ha1]

theorem qm31_mul_spec (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    ∃ r, aspis_core.field.QM31.mul a b = ok r ∧ CanonQM31 r ∧ absQM31 r = absQM31 a * absQM31 b := by
  unfold aspis_core.field.QM31.mul
  obtain ⟨m0, hm0, hcm0, ham0⟩ := cm31_mul_spec a.c0 b.c0 ca.1 cb.1
  obtain ⟨m1, hm1, hcm1, ham1⟩ := cm31_mul_spec a.c1 b.c1 ca.2 cb.2
  obtain ⟨c, hc, hcc, hac⟩ := cm31_add_spec a.c0 a.c1 ca.1 ca.2
  obtain ⟨c1, hc1, hcc1, hac1⟩ := cm31_add_spec b.c0 b.c1 cb.1 cb.2
  obtain ⟨m2, hm2, hcm2, ham2⟩ := cm31_mul_spec c c1 hcc hcc1
  obtain ⟨c2, hc2, hcc2, hac2⟩ := mul_by_r_spec m1 hcm1
  obtain ⟨c3, hc3, hcc3, hac3⟩ := cm31_add_spec m0 c2 hcm0 hcc2
  obtain ⟨c4, hc4, hcc4, hac4⟩ := cm31_sub_spec m2 m0 hcm2 hcm0
  obtain ⟨c5, hc5, hcc5, hac5⟩ := cm31_sub_spec c4 m1 hcc4 hcm1
  refine ⟨{ c0 := c3, c1 := c5 },
    by simp only [hm0, hm1, hc, hc1, hm2, hc2, hc3, hc4, hc5, bind_tc_eq, bind_ok], ⟨hcc3, hcc5⟩, ?_⟩
  ext <;> simp [absQM31, hac3, hac5, hac4, hac2, ham2, hac, hac1, ham0, ham1] <;> ring

#print axioms qm31_add_spec
#print axioms qm31_sub_spec
#print axioms qm31_mul_spec
#print axioms qm31_eq_canon_spec

end Pin3Fold
