import AspisV2.Funs
import Sound.Field

/- Adapted from the scalar and Mersenne reduction proofs at 1b85fbcc301. -/
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound

def CanonM31 (x : U32) : Prop := x.val < p
def absM31 (x : U32) : M := x.val

theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := U32.le_max x
  have hy := U32.le_max y
  have he : x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 4294967296 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

theorem emitted_P_val : aspis_core.field.P.val = p := by
  unfold aspis_core.field.P
  decide

theorem m31_add_no_wrap (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  apply u32_add_no_wrap
  unfold CanonM31 at hx hy
  simp only [p, Nat.reducePow, Nat.reduceSub] at *
  omega

theorem m31_sub_add_no_wrap (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (U32.wrapping_add x aspis_core.field.P).val = x.val + p := by
  rw [u32_add_no_wrap, emitted_P_val]
  unfold CanonM31 at hx
  rw [emitted_P_val]
  simp only [p, Nat.reducePow, Nat.reduceSub] at *
  omega

theorem m31_sub_no_underflow (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val =
      x.val + p - y.val := by
  rw [u32_sub_no_wrap, m31_sub_add_no_wrap x hx]
  rw [m31_sub_add_no_wrap x hx]
  unfold CanonM31 at hy
  simp only [p, Nat.reducePow, Nat.reduceSub] at *
  omega

theorem m31_cond_sub_no_wrap (s : U32) (h : aspis_core.field.P ≤ s) :
    (U32.wrapping_sub s aspis_core.field.P).val = s.val - p := by
  rw [u32_sub_no_wrap s aspis_core.field.P h, emitted_P_val]

theorem m31_cond_sub (s : U32) (hs : s.val < 2 * p) :
    let y := if s ≥ aspis_core.field.P then U32.wrapping_sub s aspis_core.field.P else s
    CanonM31 y ∧ absM31 y = (s.val : M) := by
  dsimp only
  split_ifs with h
  · have hv := m31_cond_sub_no_wrap s h
    have hg : p ≤ s.val := by
      change aspis_core.field.P.val ≤ s.val at h
      rwa [emitted_P_val] at h
    constructor
    · unfold CanonM31
      rw [hv]
      simp only [p, Nat.reducePow, Nat.reduceSub] at *
      omega
    · unfold absM31
      rw [hv, Nat.cast_sub hg, ZMod.natCast_self, sub_zero]
  · constructor
    · unfold CanonM31
      have hg : ¬ p ≤ s.val := by
        change ¬ aspis_core.field.P.val ≤ s.val at h
        rwa [emitted_P_val] at h
      simp only [p, Nat.reducePow, Nat.reduceSub] at *
      omega
    · rfl

theorem m31_add_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.add x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 y := by
  have hv := m31_add_no_wrap x y hx hy
  have hb : (U32.wrapping_add x y).val < 2 * p := by
    rw [hv]
    unfold CanonM31 at hx hy
    simp only [p, Nat.reducePow, Nat.reduceSub] at *
    omega
  have hc := m31_cond_sub (U32.wrapping_add x y) hb
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.M31.add, bind_lift]
    split_ifs <;> rfl
  · rw [hc.2, hv, Nat.cast_add]
    rfl

theorem m31_double_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, aspis_core.field.M31.double x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 x := by
  simpa only [aspis_core.field.M31.double] using m31_add_refines x x hx hx

theorem m31_sub_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.sub x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x - absM31 y := by
  have hv := m31_sub_no_underflow x y hx hy
  have hg : y.val ≤ x.val + p := by unfold CanonM31 at hy; omega
  have hb : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val < 2*p := by
    rw [hv]
    unfold CanonM31 at hx hy
    simp only [p, Nat.reducePow, Nat.reduceSub] at *
    omega
  have hc := m31_cond_sub _ hb
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.M31.sub, bind_lift]
    split_ifs <;> rfl
  · rw [hc.2, hv, Nat.cast_sub hg, Nat.cast_add, ZMod.natCast_self, add_zero]
    rfl

def mersenneFold (n : Nat) : Nat := n % 2147483648 + n / 2147483648

theorem mersenneFold_residue (n : Nat) :
    (mersenneFold n : M) = (n : M) := by
  have he := Nat.mod_add_div n 2147483648
  have hc := congrArg (fun k : Nat => (k : M)) he
  have hb : ((2147483648 : Nat) : M) = 1 := by
    change ((p + 1 : Nat) : ZMod p) = 1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  simpa only [mersenneFold, Nat.cast_add, Nat.cast_mul, hb, one_mul] using hc

theorem mersenneFold_u64_bound (n : Nat) (hn : n < 18446744073709551616) :
    mersenneFold n ≤ 10737418238 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold
  omega

theorem mersenneFold_second_bound (n : Nat) (hn : n ≤ 10737418238) :
    mersenneFold n ≤ p + 3 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  have he := Nat.mod_add_div n 2147483648
  unfold mersenneFold p
  omega

theorem canonical_limb_product_bound (a b : Nat) (ha : a < p) (hb : b < p) :
    a * b ≤ 4611686009837453316 := by
  have h := Nat.mul_le_mul
    (show a ≤ 2147483646 by unfold p at ha; omega)
    (show b ≤ 2147483646 by simp only [p, Nat.reducePow, Nat.reduceSub] at hb; omega)
  exact h

theorem mersenneFold_twoPP_bound (n : Nat) (hn : n ≤ 9223372028264841218) :
    mersenneFold n ≤ 6442450941 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold
  omega

theorem u64_add_no_wrap (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u32_wide_sum_no_wrap (x y : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from x)
      (core.convert.num.FromU64U32.from y)).val = x.val + y.val := by
  rw [u64_add_no_wrap, core.convert.num.FromU64U32.from_val_eq,
    core.convert.num.FromU64U32.from_val_eq]
  rw [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq]
  have hx := U32.le_max x
  have hy := U32.le_max y
  omega

theorem u64_mul_no_wrap (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u64_shr31_value (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
  change (x.bv.ushiftRight (31 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem u64_maskP_value (x : U64) :
    (x &&& UScalar.cast .U64 aspis_core.field.P).val = x.val % 2147483648 := by
  rw [UScalar.val_and, U32.cast_U64_val_eq, emitted_P_val]
  change x.val &&& (2^31 - 1) = x.val % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem u64_fold_value (x : U64) (h : mersenneFold x.val < 18446744073709551616) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val := by
  have hb : (x &&& UScalar.cast .U64 aspis_core.field.P).val +
      (U64.wrapping_shr x 31#u32).val < 18446744073709551616 := by
    rw [u64_maskP_value, u64_shr31_value]
    exact h
  rw [u64_add_no_wrap _ _ hb, u64_maskP_value, u64_shr31_value]
  rfl

theorem reduce_first_no_wrap (x : U64) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val := by
  apply u64_fold_value
  have hb := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  omega

theorem reduce_second_no_wrap (x : U64) :
    let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)
    (U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x1 31#u32)).val = mersenneFold (mersenneFold x.val) := by
  dsimp only
  rw [u64_fold_value, reduce_first_no_wrap]
  rw [reduce_first_no_wrap]
  have hb := mersenneFold_second_bound (mersenneFold x.val)
    (mersenneFold_u64_bound x.val (by have := U64.le_max x; omega))
  change mersenneFold (mersenneFold x.val) < 18446744073709551616
  simp only [p, Nat.reducePow, Nat.reduceSub] at hb
  omega

theorem reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M) := by
  let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x1 31#u32)
  have hv : x2.val = mersenneFold (mersenneFold x.val) := reduce_second_no_wrap x
  have hb := mersenneFold_second_bound (mersenneFold x.val)
    (mersenneFold_u64_bound x.val (by have := U64.le_max x; omega))
  have hn : x2.val < 2^UScalarTy.U32.numBits := by
    rw [hv]
    change mersenneFold (mersenneFold x.val) < 4294967296
    simp only [p, Nat.reducePow, Nat.reduceSub] at hb
    omega
  have hcst := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 hn
  have hc := m31_cond_sub (UScalar.cast .U32 x2) (by
    rw [hcst, hv]
    unfold p at *
    omega)
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.reduce_u64, bind_lift]
    change (if UScalar.cast .U32 x2 ≥ aspis_core.field.P then _ else _) = _
    split_ifs <;> rfl
  · rw [hc.2, hcst, hv, mersenneFold_residue, mersenneFold_residue]

theorem m31_reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.M31.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M) := by
  obtain ⟨y, he, hy, ha⟩ := reduce_u64_refines x
  exact ⟨y, by simp only [aspis_core.field.M31.reduce_u64, he, bind_ok], hy, ha⟩

theorem u32_wide_product_no_wrap (x y : U32) :
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val =
      x.val * y.val := by
  rw [u64_mul_no_wrap, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  have hx := U32.le_max x
  have hy := U32.le_max y
  have hp := Nat.mul_le_mul hx hy
  change x.val * y.val ≤ 4294967295 * 4294967295 at hp
  omega

theorem m31_mul_refines (x y : aspis_core.field.M31)
    (_hx : CanonM31 x) (_hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.mul x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  obtain ⟨z, he, hz, ha⟩ := reduce_u64_refines
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))
  refine ⟨z, ?_, hz, ?_⟩
  · simp only [aspis_core.field.M31.mul, bind_lift, he, bind_ok]
  · rw [ha, u32_wide_product_no_wrap, Nat.cast_mul]
    rfl

#print axioms u32_add_no_wrap
#print axioms u32_sub_no_wrap
#print axioms bind_lift
#print axioms emitted_P_val
#print axioms m31_add_no_wrap
#print axioms m31_sub_add_no_wrap
#print axioms m31_sub_no_underflow
#print axioms m31_cond_sub_no_wrap
#print axioms m31_cond_sub
#print axioms m31_add_refines
#print axioms m31_double_refines
#print axioms m31_sub_refines
#print axioms mersenneFold_residue
#print axioms mersenneFold_u64_bound
#print axioms mersenneFold_second_bound
#print axioms canonical_limb_product_bound
#print axioms mersenneFold_twoPP_bound
#print axioms u64_add_no_wrap
#print axioms u32_wide_sum_no_wrap
#print axioms u64_mul_no_wrap
#print axioms u64_shr31_value
#print axioms u64_maskP_value
#print axioms u64_fold_value
#print axioms reduce_first_no_wrap
#print axioms reduce_second_no_wrap
#print axioms reduce_u64_refines
#print axioms m31_reduce_u64_refines
#print axioms u32_wide_product_no_wrap
#print axioms m31_mul_refines
end V2.Refine
