import Base

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound AspisV2.aspis_core.field.quintic

theorem u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (18446744073709551616 - y.val)) % 18446744073709551616 = _
  have hx := U64.le_max x
  have hy := U64.le_max y
  rw [show x.val + (18446744073709551616 - y.val) =
      x.val - y.val + 18446744073709551616 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

def fold64 (x : U64) := U64.wrapping_add (x &&& P_U64) (U64.wrapping_shr x 31#u32)

theorem fold_eq (x : U64) : fold_m31 x = Result.ok (fold64 x) := by
  simp only [fold_m31, bind_lift, fold64]

theorem fold_val (x : U64) : (fold64 x).val = mersenneFold x.val := by
  have eq : P_U64 = UScalar.cast .U64 aspis_core.field.P := by
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq, emitted_P_val, P_U64]
    rfl
  rw [fold64, eq, reduce_first_no_wrap]

theorem red1_refines (x : U64) (h : x.val ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M) := by
  let v := fold64 x
  have hv : v.val < 2*p := by
    rw [show v = fold64 x from rfl, fold_val, mersenneFold]
    change _ < 4294967294
    omega
  have he : (v.val : M) = (x.val : M) := by rw [show v = fold64 x from rfl, fold_val, mersenneFold_residue]
  have hp : P_U64.val = p := by rw [P_U64]; rfl
  by_cases hg : v ≥ P_U64
  · have hl : p ≤ v.val := hp ▸ (show P_U64.val ≤ v.val from hg)
    let w := U64.wrapping_sub v P_U64
    have hw : w.val = v.val - p := by rw [show w = _ from rfl, u64_sub_no_wrap _ _ hg, hp]
    have hc : w.val < p := by omega
    have hn : w.val < 2^UScalarTy.U32.numBits := by
      change w.val < 4294967296
      change w.val < 2147483647 at hc
      omega
    refine ⟨UScalar.cast .U32 w, ?_, ?_, ?_⟩
    · simp only [red1, fold_eq, bind_ok]; rw [if_pos hg, bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]
      exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, hw,
          Nat.cast_sub hl, ZMod.natCast_self, sub_zero, he]
  · have hc : v.val < p := by rw [← hp]; exact lt_of_not_ge hg
    have hn : v.val < 2^UScalarTy.U32.numBits := by
      change v.val < 4294967296
      change v.val < 2147483647 at hc
      omega
    refine ⟨UScalar.cast .U32 v, ?_, ?_, ?_⟩
    · simp only [red1, fold_eq, bind_ok]; rw [if_neg hg, bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]
      exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, he]

theorem fast_mul (x y : U32) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  obtain ⟨z,e,c,r⟩ := red1_refines
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))
    (by rw [u32_wide_product_no_wrap]; exact canonical_limb_product_bound _ _ hx hy)
  refine ⟨z, by simp only [m31_mul_fast, bind_lift, e, bind_ok], c, ?_⟩
  rw [r, u32_wide_product_no_wrap, Nat.cast_mul]
  rfl

#print axioms u64_sub_no_wrap
#print axioms fold_eq
#print axioms fold_val
#print axioms red1_refines
#print axioms fast_mul
end V2.Refine
