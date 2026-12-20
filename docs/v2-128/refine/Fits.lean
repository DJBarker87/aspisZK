import Five

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

def Fits (v : U64) (n : ℕ) (a : M) := v.val ≤ n ∧ (v.val : M) = a

abbrev cap := 137438953408
abbrev wide (a b : U32) :=
  U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)

theorem product_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    Fits (wide a b) 4611686009837453316 (absM31 a * absM31 b) := by
  rw [Fits,wide,u32_wide_product_no_wrap,Nat.cast_mul]
  exact ⟨canonical_limb_product_bound _ _ ha hb,rfl⟩

theorem sum_fit {x y : U64} {n m : ℕ} {a b : M} (hx : Fits x n a) (hy : Fits y m b)
    (h : n+m < 18446744073709551616) :
    Fits (U64.wrapping_add x y) (n+m) (a+b) := by
  have hb := Nat.add_le_add hx.1 hy.1
  rw [Fits,u64_add_no_wrap _ _ (lt_of_le_of_lt hb h), Nat.cast_add, hx.2, hy.2]
  exact ⟨hb,rfl⟩

theorem fold_fit {x : U64} {n : ℕ} {a : M} (hx : Fits x n a) :
    Fits (fold64 x) 10737418238 a := by
  rw [Fits,fold_val,mersenneFold_residue,hx.2]
  exact ⟨mersenneFold_u64_bound _ (by have := U64.le_max x; omega),rfl⟩

theorem six_fit {x : U64} {a : M} (hx : Fits x 10737418238 a) :
    Fits (U64.wrapping_mul 6#u64 x) 64424509428 (6*a) := by
  have h := hx.1
  have e : (6#u64).val = 6 := rfl
  rw [Fits,u64_mul_no_wrap _ _ (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega,rfl⟩

theorem widen {x : U64} {a : M} {n : ℕ} (hx : Fits x n a) (h : n ≤ cap) :
    Fits x cap a := ⟨le_trans hx.1 h,hx.2⟩

theorem reduce_fit {x : U64} {a : M} {n : ℕ} (hx : Fits x n a)
    (h : n ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = a := by
  obtain ⟨z,e,c,r⟩ := red1_refines x (le_trans hx.1 h)
  exact ⟨z,e,c,r.trans hx.2⟩

def Raw (x : Array U64 5#usize) (a : F) : Prop :=
  ∃ b c d e f : M, Fits (limb x 0) cap b ∧ Fits (limb x 1) cap c ∧
    Fits (limb x 2) cap d ∧ Fits (limb x 3) cap e ∧ Fits (limb x 4) cap f ∧
    eval5 b c d e f = a

#print axioms product_fit
#print axioms sum_fit
#print axioms fold_fit
#print axioms six_fit
#print axioms widen
#print axioms reduce_fit
end
end V2.Refine
