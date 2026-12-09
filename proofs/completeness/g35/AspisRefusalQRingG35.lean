import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FieldSimp

/-! # G35 Generic `QRing` (`QM31`-shaped quartic extension over any `CommRing`), `mulMat4`
denominator clearing over `M31`, `qdeg` degree calculus, and row-split inverse certificate bridge.

Pure Mathlib module (developed on Mac, compiled on host as part of G35). -/

set_option autoImplicit false

namespace AspisG35.QRingGeneric

abbrev M31Q := ZMod 2147483647

/-- Four-limb quartic ring `R[i, u] / (i^2 + 1, u^2 - (2 + i))` matching `QM31`. -/
@[ext]
structure QRing (R : Type*) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R

namespace QRing

variable {R S : Type*}

def limb (x : QRing R) : Fin 4 → R := ![x.a0, x.a1, x.a2, x.a3]

def ofLimb (v : Fin 4 → R) : QRing R := ⟨v 0, v 1, v 2, v 3⟩

@[simp] theorem limb_ofLimb (v : Fin 4 → R) : (ofLimb v).limb = v := by
  funext i; fin_cases i <;> rfl

@[simp] theorem ofLimb_limb (x : QRing R) : ofLimb x.limb = x := by
  cases x; rfl

section CommRingInst
variable [CommRing R]

instance : Zero (QRing R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (QRing R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (QRing R) := ⟨fun x y => ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩⟩
instance : Neg (QRing R) := ⟨fun x => ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩⟩
instance : Sub (QRing R) := ⟨fun x y => ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩⟩
instance : Mul (QRing R) := ⟨fun x y =>
  let e0 := x.a2 * y.a2 - x.a3 * y.a3
  let e1 := x.a2 * y.a3 + x.a3 * y.a2
  ⟨(x.a0 * y.a0 - x.a1 * y.a1) + ((e0 + e0) - e1),
   (x.a0 * y.a1 + x.a1 * y.a0) + ((e1 + e1) + e0),
   (x.a0 * y.a2 - x.a1 * y.a3) + (x.a2 * y.a0 - x.a3 * y.a1),
   (x.a0 * y.a3 + x.a1 * y.a2) + (x.a2 * y.a1 + x.a3 * y.a0)⟩⟩

instance : NatCast (QRing R) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (QRing R) := ⟨fun z => ⟨z, 0, 0, 0⟩⟩
instance : SMul ℕ (QRing R) := ⟨fun n x => ⟨n • x.a0, n • x.a1, n • x.a2, n • x.a3⟩⟩
instance : SMul ℤ (QRing R) := ⟨fun z x => ⟨z • x.a0, z • x.a1, z • x.a2, z • x.a3⟩⟩

@[simp] theorem zero_a0 : (0 : QRing R).a0 = 0 := rfl
@[simp] theorem zero_a1 : (0 : QRing R).a1 = 0 := rfl
@[simp] theorem zero_a2 : (0 : QRing R).a2 = 0 := rfl
@[simp] theorem zero_a3 : (0 : QRing R).a3 = 0 := rfl
@[simp] theorem one_a0 : (1 : QRing R).a0 = 1 := rfl
@[simp] theorem one_a1 : (1 : QRing R).a1 = 0 := rfl
@[simp] theorem one_a2 : (1 : QRing R).a2 = 0 := rfl
@[simp] theorem one_a3 : (1 : QRing R).a3 = 0 := rfl
@[simp] theorem add_a0 (x y : QRing R) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] theorem add_a1 (x y : QRing R) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] theorem add_a2 (x y : QRing R) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] theorem add_a3 (x y : QRing R) : (x + y).a3 = x.a3 + y.a3 := rfl
@[simp] theorem neg_a0 (x : QRing R) : (-x).a0 = -x.a0 := rfl
@[simp] theorem neg_a1 (x : QRing R) : (-x).a1 = -x.a1 := rfl
@[simp] theorem neg_a2 (x : QRing R) : (-x).a2 = -x.a2 := rfl
@[simp] theorem neg_a3 (x : QRing R) : (-x).a3 = -x.a3 := rfl
@[simp] theorem sub_a0 (x y : QRing R) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] theorem sub_a1 (x y : QRing R) : (x - y).a1 = x.a1 - y.a1 := rfl
@[simp] theorem sub_a2 (x y : QRing R) : (x - y).a2 = x.a2 - y.a2 := rfl
@[simp] theorem sub_a3 (x y : QRing R) : (x - y).a3 = x.a3 - y.a3 := rfl
@[simp] theorem natCast_a0 (n : ℕ) : ((n : QRing R)).a0 = (n : R) := rfl
@[simp] theorem natCast_a1 (n : ℕ) : ((n : QRing R)).a1 = 0 := rfl
@[simp] theorem natCast_a2 (n : ℕ) : ((n : QRing R)).a2 = 0 := rfl
@[simp] theorem natCast_a3 (n : ℕ) : ((n : QRing R)).a3 = 0 := rfl
@[simp] theorem intCast_a0 (z : ℤ) : ((z : QRing R)).a0 = (z : R) := rfl
@[simp] theorem intCast_a1 (z : ℤ) : ((z : QRing R)).a1 = 0 := rfl
@[simp] theorem intCast_a2 (z : ℤ) : ((z : QRing R)).a2 = 0 := rfl
@[simp] theorem intCast_a3 (z : ℤ) : ((z : QRing R)).a3 = 0 := rfl

theorem mul_a0 (x y : QRing R) :
    (x * y).a0 = (x.a0 * y.a0 - x.a1 * y.a1) +
      (((x.a2 * y.a2 - x.a3 * y.a3) + (x.a2 * y.a2 - x.a3 * y.a3)) -
        (x.a2 * y.a3 + x.a3 * y.a2)) := rfl

theorem mul_a1 (x y : QRing R) :
    (x * y).a1 = (x.a0 * y.a1 + x.a1 * y.a0) +
      (((x.a2 * y.a3 + x.a3 * y.a2) + (x.a2 * y.a3 + x.a3 * y.a2)) +
        (x.a2 * y.a2 - x.a3 * y.a3)) := rfl

theorem mul_a2 (x y : QRing R) :
    (x * y).a2 = (x.a0 * y.a2 - x.a1 * y.a3) + (x.a2 * y.a0 - x.a3 * y.a1) := rfl

theorem mul_a3 (x y : QRing R) :
    (x * y).a3 = (x.a0 * y.a3 + x.a1 * y.a2) + (x.a2 * y.a1 + x.a3 * y.a0) := rfl

instance : CommRing (QRing R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3] <;> ring
  one_mul a := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, one_a0, one_a1, one_a2, one_a3] <;> ring
  mul_one a := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, one_a0, one_a1, one_a2, one_a3] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, add_a0, add_a1, add_a2, add_a3] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, add_a0, add_a1, add_a2, add_a3] <;> ring
  zero_mul a := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, zero_a0, zero_a1, zero_a2, zero_a3] <;> ring
  mul_zero a := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, zero_a0, zero_a1, zero_a2, zero_a3] <;> ring
  mul_comm a b := by ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

def map [CommRing S] (f : R →+* S) : QRing R →+* QRing S where
  toFun x := ⟨f x.a0, f x.a1, f x.a2, f x.a3⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_a0, mul_a1, mul_a2, mul_a3]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem map_limb [CommRing S] (f : R →+* S) (x : QRing R) (l : Fin 4) :
    (map f x).limb l = f (x.limb l) := by
  fin_cases l <;> rfl

/-- The `4×4` `R`-matrix of left multiplication by `z : QRing R` in the limb basis. -/
def mulMat4 (z : QRing R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![
    ![z.a0, -z.a1, 2 * z.a2 - z.a3, -z.a2 - 2 * z.a3],
    ![z.a1,  z.a0, z.a2 + 2 * z.a3, 2 * z.a2 - z.a3],
    ![z.a2, -z.a3, z.a0, -z.a1],
    ![z.a3,  z.a2, z.a1,  z.a0]
  ]

theorem mulMat4_mulVec (z w : QRing R) :
    (mulMat4 z).mulVec w.limb = (z * w).limb := by
  funext i
  fin_cases i <;>
    simp [mulMat4, limb, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      mul_a0, mul_a1, mul_a2, mul_a3] <;>
    ring

theorem mulMat4_one : mulMat4 (1 : QRing R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat4]

theorem mulMat4_mul (z₁ z₂ : QRing R) :
    mulMat4 (z₁ * z₂) = mulMat4 z₁ * mulMat4 z₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulMat4, Matrix.mul_apply, Fin.sum_univ_four, mul_a0, mul_a1, mul_a2, mul_a3] <;>
    ring

/-- Block-diagonal `46×46` `R`-matrix `diag(I_16, mulMat4 z0, mulMat4 z1, I_22)`. -/
def blockDiagClear46 (z0 z1 : QRing R) : Matrix (Fin 46) (Fin 46) R :=
  Matrix.of fun i k =>
    if h1 : 16 ≤ i.val ∧ i.val < 20 then
      if hk1 : 16 ≤ k.val ∧ k.val < 20 then
        mulMat4 z0 ⟨i.val - 16, by omega⟩ ⟨k.val - 16, by omega⟩
      else 0
    else if h2 : 20 ≤ i.val ∧ i.val < 24 then
      if hk2 : 20 ≤ k.val ∧ k.val < 24 then
        mulMat4 z1 ⟨i.val - 20, by omega⟩ ⟨k.val - 20, by omega⟩
      else 0
    else if i = k then 1 else 0

theorem blockDiagClear46_one : blockDiagClear46 (1 : QRing R) 1 = 1 := by
  ext i k
  unfold blockDiagClear46
  simp only [Matrix.of_apply, Matrix.one_apply, mulMat4_one]
  by_cases h1 : 16 ≤ i.val ∧ i.val < 20
  · rw [dite_eq_left h1]
    by_cases hk1 : 16 ≤ k.val ∧ k.val < 20
    · rw [dite_eq_left hk1]
      have hiff : (⟨i.val - 16, by omega⟩ : Fin 4) = ⟨k.val - 16, by omega⟩ ↔ i = k := by
        constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; subst h; rfl
      simp [hiff]
    · rw [dite_eq_right hk1]
      have hne : i ≠ k := fun h => hk1 (h ▸ h1)
      simp [hne]
  · rw [dite_eq_right h1]
    by_cases h2 : 20 ≤ i.val ∧ i.val < 24
    · rw [dite_eq_left h2]
      by_cases hk2 : 20 ≤ k.val ∧ k.val < 24
      · rw [dite_eq_left hk2]
        have hiff : (⟨i.val - 20, by omega⟩ : Fin 4) = ⟨k.val - 20, by omega⟩ ↔ i = k := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro h; subst h; rfl
        simp [hiff]
      · rw [dite_eq_right hk2]
        have hne : i ≠ k := fun h => hk2 (h ▸ h2)
        simp [hne]
    · rw [dite_eq_right h2]

theorem blockDiagClear46_mul_lt16 (z0 z1 : QRing R) (M : Matrix (Fin 46) (Fin 46) R)
    (i j : Fin 46) (hi : i.val < 16) :
    (blockDiagClear46 z0 z1 * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · unfold blockDiagClear46; simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬(20 ≤ i.val ∧ i.val < 24) by omega]
  · intro k _ hk
    unfold blockDiagClear46
    simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬(20 ≤ i.val ∧ i.val < 24) by omega, hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem blockDiagClear46_mul_ge24 (z0 z1 : QRing R) (M : Matrix (Fin 46) (Fin 46) R)
    (i j : Fin 46) (hi : 24 ≤ i.val) :
    (blockDiagClear46 z0 z1 * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · unfold blockDiagClear46; simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬(20 ≤ i.val ∧ i.val < 24) by omega]
  · intro k _ hk
    unfold blockDiagClear46
    simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬(20 ≤ i.val ∧ i.val < 24) by omega, hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem blockDiagClear46_mul_16_19 (z0 z1 : QRing R) (M : Matrix (Fin 46) (Fin 46) R)
    (l : Fin 4) (j : Fin 46) :
    (blockDiagClear46 z0 z1 * M) ⟨16 + l.val, by omega⟩ j =
      (mulMat4 z0).mulVec (fun t : Fin 4 => M ⟨16 + t.val, by omega⟩ j) l := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsplit : ∑ k : Fin 46, blockDiagClear46 z0 z1 ⟨16 + l.val, by omega⟩ k * M k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 46 => 16 ≤ k.val ∧ k.val < 20),
        blockDiagClear46 z0 z1 ⟨16 + l.val, by omega⟩ k * M k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold blockDiagClear46
    simp [show 16 ≤ 16 + l.val ∧ 16 + l.val < 20 by omega, hk]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (t : Fin 4) _ => (⟨16 + t.val, by omega⟩ : Fin 46))
    ?_ ?_ ?_ ?_
  · intro t _; simp [show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega]
  · intro t₁ _ t₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val - 16, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro t _
    unfold blockDiagClear46
    simp only [Matrix.of_apply, show 16 ≤ 16 + l.val ∧ 16 + l.val < 20 by omega,
      show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, and_self, ↓reduceDIte]
    have hl : (⟨16 + l.val - 16, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp; omega)
    have ht : (⟨16 + t.val - 16, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hl, ht]

theorem blockDiagClear46_mul_20_23 (z0 z1 : QRing R) (M : Matrix (Fin 46) (Fin 46) R)
    (l : Fin 4) (j : Fin 46) :
    (blockDiagClear46 z0 z1 * M) ⟨20 + l.val, by omega⟩ j =
      (mulMat4 z1).mulVec (fun t : Fin 4 => M ⟨20 + t.val, by omega⟩ j) l := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsplit : ∑ k : Fin 46, blockDiagClear46 z0 z1 ⟨20 + l.val, by omega⟩ k * M k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 46 => 20 ≤ k.val ∧ k.val < 24),
        blockDiagClear46 z0 z1 ⟨20 + l.val, by omega⟩ k * M k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold blockDiagClear46
    simp [show ¬(16 ≤ 20 + l.val ∧ 20 + l.val < 20) by omega,
      show 20 ≤ 20 + l.val ∧ 20 + l.val < 24 by omega, hk]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (t : Fin 4) _ => (⟨20 + t.val, by omega⟩ : Fin 46))
    ?_ ?_ ?_ ?_
  · intro t _; simp [show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega]
  · intro t₁ _ t₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val - 20, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro t _
    unfold blockDiagClear46
    simp only [Matrix.of_apply, show ¬(16 ≤ 20 + l.val ∧ 20 + l.val < 20) by omega,
      show 20 ≤ 20 + l.val ∧ 20 + l.val < 24 by omega,
      show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, and_self, ↓reduceDIte]
    have hl : (⟨20 + l.val - 20, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp; omega)
    have ht : (⟨20 + t.val - 20, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hl, ht]

theorem blockDiagClear46_mul_self (z0 z1 w0 w1 : QRing R) :
    blockDiagClear46 z0 z1 * blockDiagClear46 w0 w1 =
      blockDiagClear46 (z0 * w0) (z1 * w1) := by
  ext i j
  by_cases hi16 : i.val < 16
  · rw [blockDiagClear46_mul_lt16 _ _ _ _ _ hi16]
    unfold blockDiagClear46
    simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬(20 ≤ i.val ∧ i.val < 24) by omega]
  · by_cases hi20 : i.val < 20
    · have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
      conv_lhs => rw [hi_eq]
      rw [blockDiagClear46_mul_16_19 z0 z1 _ ⟨i.val - 16, by omega⟩ j]
      by_cases hj : 16 ≤ j.val ∧ j.val < 20
      · have hvec : (fun t : Fin 4 => blockDiagClear46 w0 w1 ⟨16 + t.val, by omega⟩ j) =
            (fun t : Fin 4 => mulMat4 w0 t ⟨j.val - 16, by omega⟩) := by
          funext t
          unfold blockDiagClear46
          simp only [Matrix.of_apply, show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, hj,
            and_self, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hvec]
        unfold blockDiagClear46
        simp only [Matrix.of_apply, show 16 ≤ i.val ∧ i.val < 20 by omega, hj, and_self, ↓reduceDIte,
          mulMat4_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      · have hvec : (fun t : Fin 4 => blockDiagClear46 w0 w1 ⟨16 + t.val, by omega⟩ j) = 0 := by
          funext t; unfold blockDiagClear46
          simp [show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, hj]
        rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
        unfold blockDiagClear46
        simp [show 16 ≤ i.val ∧ i.val < 20 by omega, hj]
    · by_cases hi24 : i.val < 24
      · have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hi_eq]
        rw [blockDiagClear46_mul_20_23 z0 z1 _ ⟨i.val - 20, by omega⟩ j]
        by_cases hj : 20 ≤ j.val ∧ j.val < 24
        · have hvec : (fun t : Fin 4 => blockDiagClear46 w0 w1 ⟨20 + t.val, by omega⟩ j) =
              (fun t : Fin 4 => mulMat4 w1 t ⟨j.val - 20, by omega⟩) := by
            funext t
            unfold blockDiagClear46
            simp only [Matrix.of_apply, show ¬(16 ≤ 20 + t.val ∧ 20 + t.val < 20) by omega,
              show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, hj, and_self, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [hvec]
          unfold blockDiagClear46
          simp only [Matrix.of_apply, show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
            show 20 ≤ i.val ∧ i.val < 24 by omega, hj, and_self, ↓reduceDIte,
            mulMat4_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        · have hvec : (fun t : Fin 4 => blockDiagClear46 w0 w1 ⟨20 + t.val, by omega⟩ j) = 0 := by
            funext t; unfold blockDiagClear46
            simp [show ¬(16 ≤ 20 + t.val ∧ 20 + t.val < 20) by omega,
              show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, hj]
          rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
          unfold blockDiagClear46
          simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
            show 20 ≤ i.val ∧ i.val < 24 by omega, hj]
      · rw [blockDiagClear46_mul_ge24 _ _ _ _ _ (by omega)]
        unfold blockDiagClear46
        simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
          show ¬(20 ≤ i.val ∧ i.val < 24) by omega]

theorem blockDiagClear46_det_ne_zero [Nontrivial R] (z0 z1 w0 w1 : QRing R)
    (h0 : z0 * w0 = 1) (h1 : z1 * w1 = 1) :
    (blockDiagClear46 z0 z1).det ≠ 0 := by
  intro hd
  have hmul : (blockDiagClear46 z0 z1 * blockDiagClear46 w0 w1).det = 1 := by
    rw [blockDiagClear46_mul_self, h0, h1, blockDiagClear46_one, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at hmul
  exact zero_ne_one hmul

end CommRingInst
end QRing

/-! ## 2. `qdeg` degree calculus on `QRing (MvPolynomial σ R)` -/

section QDeg
variable {R σ : Type*} [CommRing R]

def qdeg (p : QRing (MvPolynomial σ R)) : ℕ :=
  max (max p.a0.totalDegree p.a1.totalDegree) (max p.a2.totalDegree p.a3.totalDegree)

theorem totalDegree_qLimb_le (p : QRing (MvPolynomial σ R)) (l : Fin 4) :
    (p.limb l).totalDegree ≤ qdeg p := by
  unfold qdeg QRing.limb
  fin_cases l <;> simp <;> omega

theorem qdeg_le_iff (p : QRing (MvPolynomial σ R)) (d : ℕ) :
    qdeg p ≤ d ↔
      p.a0.totalDegree ≤ d ∧ p.a1.totalDegree ≤ d ∧
      p.a2.totalDegree ≤ d ∧ p.a3.totalDegree ≤ d := by
  unfold qdeg; omega

theorem qdeg_zero : qdeg (0 : QRing (MvPolynomial σ R)) = 0 := by
  simp [qdeg]

theorem qdeg_one : qdeg (1 : QRing (MvPolynomial σ R)) = 0 := by
  simp [qdeg]

theorem qdeg_natCast (n : ℕ) : qdeg (n : QRing (MvPolynomial σ R)) = 0 := by
  unfold qdeg
  have h0 : ((n : MvPolynomial σ R)).totalDegree = 0 := by
    rw [← MvPolynomial.C_eq_natCast]; exact MvPolynomial.totalDegree_C _
  simp [h0]

theorem qdeg_intCast (z : ℤ) : qdeg (z : QRing (MvPolynomial σ R)) = 0 := by
  unfold qdeg
  have h0 : ((z : MvPolynomial σ R)).totalDegree = 0 := by
    have hz : (z : MvPolynomial σ R) = MvPolynomial.C (z : R) := by simp
    rw [hz]; exact MvPolynomial.totalDegree_C _
  simp [h0]

private theorem mv_deg_add {p q : MvPolynomial σ R} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)

private theorem mv_deg_neg {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (-p).totalDegree ≤ d := by
  rw [show -p = (-1 : ℤ) • p by simp]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans hp

private theorem mv_deg_sub {p q : MvPolynomial σ R} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d := by
  rw [sub_eq_add_neg]; exact mv_deg_add hp (mv_deg_neg hq)

private theorem mv_deg_mul {p q : MvPolynomial σ R} {dp dq : ℕ}
    (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) : (p * q).totalDegree ≤ dp + dq :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

theorem qdeg_add_le (p q : QRing (MvPolynomial σ R)) :
    qdeg (p + q) ≤ max (qdeg p) (qdeg q) := by
  rw [qdeg_le_iff]
  have hp := (qdeg_le_iff p (max (qdeg p) (qdeg q))).mp (le_max_left _ _)
  have hq := (qdeg_le_iff q (max (qdeg p) (qdeg q))).mp (le_max_right _ _)
  exact ⟨mv_deg_add hp.1 hq.1, mv_deg_add hp.2.1 hq.2.1,
    mv_deg_add hp.2.2.1 hq.2.2.1, mv_deg_add hp.2.2.2 hq.2.2.2⟩

theorem qdeg_neg_le (p : QRing (MvPolynomial σ R)) : qdeg (-p) ≤ qdeg p := by
  rw [qdeg_le_iff]
  have hp := (qdeg_le_iff p (qdeg p)).mp le_rfl
  exact ⟨mv_deg_neg hp.1, mv_deg_neg hp.2.1, mv_deg_neg hp.2.2.1, mv_deg_neg hp.2.2.2⟩

theorem qdeg_sub_le (p q : QRing (MvPolynomial σ R)) :
    qdeg (p - q) ≤ max (qdeg p) (qdeg q) := by
  rw [sub_eq_add_neg]
  exact (qdeg_add_le p (-q)).trans (max_le (le_max_left _ _) ((qdeg_neg_le q).trans (le_max_right _ _)))

theorem qdeg_mul_le (p q : QRing (MvPolynomial σ R)) :
    qdeg (p * q) ≤ qdeg p + qdeg q := by
  rw [qdeg_le_iff]
  have hp := (qdeg_le_iff p (qdeg p)).mp le_rfl
  have hq := (qdeg_le_iff q (qdeg q)).mp le_rfl
  have he0 : (p.a2 * q.a2 - p.a3 * q.a3).totalDegree ≤ qdeg p + qdeg q :=
    mv_deg_sub (mv_deg_mul hp.2.2.1 hq.2.2.1) (mv_deg_mul hp.2.2.2 hq.2.2.2)
  have he1 : (p.a2 * q.a3 + p.a3 * q.a2).totalDegree ≤ qdeg p + qdeg q :=
    mv_deg_add (mv_deg_mul hp.2.2.1 hq.2.2.2) (mv_deg_mul hp.2.2.2 hq.2.2.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mv_deg_add (mv_deg_sub (mv_deg_mul hp.1 hq.1) (mv_deg_mul hp.2.1 hq.2.1))
      (mv_deg_sub (mv_deg_add he0 he0) he1)
  · exact mv_deg_add (mv_deg_add (mv_deg_mul hp.1 hq.2.1) (mv_deg_mul hp.2.1 hq.1))
      (mv_deg_add (mv_deg_add he1 he1) he0)
  · exact mv_deg_add (mv_deg_sub (mv_deg_mul hp.1 hq.2.2.1) (mv_deg_mul hp.2.1 hq.2.2.2))
      (mv_deg_sub (mv_deg_mul hp.2.2.1 hq.1) (mv_deg_mul hp.2.2.2 hq.2.1))
  · exact mv_deg_add (mv_deg_add (mv_deg_mul hp.1 hq.2.2.2) (mv_deg_mul hp.2.1 hq.2.2.1))
      (mv_deg_add (mv_deg_mul hp.2.2.1 hq.2.1) (mv_deg_mul hp.2.2.2 hq.1))

theorem qdeg_pow_le (p : QRing (MvPolynomial σ R)) : ∀ n : ℕ, qdeg (p ^ n) ≤ n * qdeg p
  | 0 => by simp [qdeg_one]
  | n + 1 => by
    rw [pow_succ]
    refine (qdeg_mul_le _ _).trans ?_
    have ih := qdeg_pow_le p n
    rw [Nat.succ_mul]
    omega

theorem qdeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → QRing (MvPolynomial σ R)) (d : ℕ)
    (hf : ∀ i ∈ s, qdeg (f i) ≤ d) :
    qdeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qdeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (qdeg_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem qdeg_prod_le {ι : Type*} (s : Finset ι) (f : ι → QRing (MvPolynomial σ R)) (d : ι → ℕ)
    (hf : ∀ i ∈ s, qdeg (f i) ≤ d i) :
    qdeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qdeg_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (qdeg_mul_le _ _).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end QDeg

/-! ## 3. Generic integer-coefficient `linePolyUniZ` and denominator-cleared `clearedLinePolyGen` -/

noncomputable section

def linePolyUniZ : ℕ → Polynomial ℤ
  | n =>
    if hn : n = 0 then 1
    else
      have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      (if n % 2 = 0 then 1 else Polynomial.X) *
        (linePolyUniZ (n / 2)).comp (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1)

theorem linePolyUniZ_natDegree_le (n : ℕ) : (linePolyUniZ n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [linePolyUniZ]
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; simp
    · rw [dite_eq_right hn]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have ih' := ih (n / 2) hlt
      have hdeg2 : (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      have hcomp : ((linePolyUniZ (n / 2)).comp
          (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1)).natDegree ≤ 2 * (n / 2) := by
        rw [Polynomial.natDegree_comp]
        calc (linePolyUniZ (n / 2)).natDegree * (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1).natDegree
            ≤ (n / 2) * 2 := Nat.mul_le_mul ih' hdeg2
          _ = 2 * (n / 2) := Nat.mul_comm _ _
      refine (Polynomial.natDegree_mul_le).trans ?_
      split_ifs with hev
      · simp only [Polynomial.natDegree_one, zero_add]; omega
      · have hX : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by simp
        omega

/-- Generic denominator-cleared evaluation of `f(u)` at `u = (1 - 6 t^2 + t^4) / (1 + t^2)^2`,
multiplied by `(1 + t^2)^(2 * D)`. Works over ANY `CommRing R`. -/
def clearedLinePolyGen {R : Type*} [CommRing R] (f : Polynomial ℤ) (D : ℕ) (t : R) : R :=
  let num : R := 1 - 6 * t ^ 2 + t ^ 4
  let den : R := (1 + t ^ 2) ^ 2
  ∑ i ∈ Finset.range (D + 1), (f.coeff i : R) * num ^ i * den ^ (D - i)

theorem clearedLinePolyGen_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : Polynomial ℤ) (D : ℕ) (t : R) :
    φ (clearedLinePolyGen f D t) = clearedLinePolyGen f D (φ t) := by
  unfold clearedLinePolyGen
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_intCast]

theorem qdeg_clearedLinePolyGen {R σ : Type*} [CommRing R]
    (f : Polynomial ℤ) (D : ℕ) (t : QRing (MvPolynomial σ R)) (ht : qdeg t ≤ 1) :
    qdeg (clearedLinePolyGen f D t) ≤ 4 * D := by
  unfold clearedLinePolyGen
  have ht2 : qdeg (t ^ 2) ≤ 2 := (qdeg_pow_le t 2).trans (by omega)
  have ht4 : qdeg (t ^ 4) ≤ 4 := (qdeg_pow_le t 4).trans (by omega)
  have h6 : qdeg (6 : QRing (MvPolynomial σ R)) = 0 := by
    change qdeg ((6 : ℕ) : QRing (MvPolynomial σ R)) = 0
    exact qdeg_natCast 6
  have h6t2 : qdeg ((6 : QRing (MvPolynomial σ R)) * t ^ 2) ≤ 2 :=
    (qdeg_mul_le _ _).trans (by rw [h6]; omega)
  have hnum : qdeg (1 - (6 : QRing (MvPolynomial σ R)) * t ^ 2 + t ^ 4) ≤ 4 := by
    refine (qdeg_add_le _ _).trans (max_le ?_ ht4)
    exact (qdeg_sub_le _ _).trans (max_le (by rw [qdeg_one]; omega) (by omega))
  have hden1 : qdeg (1 + t ^ 2) ≤ 2 :=
    (qdeg_add_le _ _).trans (max_le (by rw [qdeg_one]; omega) ht2)
  have hden : qdeg ((1 + t ^ 2) ^ 2) ≤ 4 := (qdeg_pow_le _ 2).trans (by omega)
  refine qdeg_sum_le _ _ (4 * D) fun i hi => ?_
  have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : qdeg (((f.coeff i : QRing (MvPolynomial σ R)) *
      (1 - 6 * t ^ 2 + t ^ 4) ^ i)) ≤ 4 * i := by
    refine (qdeg_mul_le _ _).trans ?_
    rw [qdeg_intCast, zero_add]
    exact (qdeg_pow_le _ i).trans (by have := Nat.mul_le_mul_left i hnum; omega)
  have h2 : qdeg (((1 + t ^ 2) ^ 2) ^ (D - i)) ≤ 4 * (D - i) :=
    (qdeg_pow_le _ (D - i)).trans (by have := Nat.mul_le_mul_left (D - i) hden; omega)
  refine (qdeg_mul_le _ _).trans ?_
  have := Nat.add_le_add h1 h2
  omega

theorem clearedLinePolyGen_eval_field {K : Type*} [Field K]
    (f : Polynomial ℤ) (D : ℕ) (hf : f.natDegree ≤ D) (t : K) (ht : 1 + t ^ 2 ≠ 0) :
    clearedLinePolyGen f D t =
      (1 + t ^ 2) ^ (2 * D) *
        Polynomial.eval (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) (f.map (Int.castRingHom K)) := by
  have hu : 2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1 =
      (1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2 := by
    field_simp [ht]; ring
  have hdeg_map : (f.map (Int.castRingHom K)).natDegree < D + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hf) (Nat.lt_succ_self D)
  rw [hu, Polynomial.eval_eq_sum_range' hdeg_map]
  rw [Finset.mul_sum]
  unfold clearedLinePolyGen
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, eq_intCast]
  have hden_ne : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [div_pow, show (1 + t ^ 2) ^ (2 * D) = ((1 + t ^ 2) ^ 2) ^ D by rw [pow_mul]]
  have hsplit : ((1 + t ^ 2) ^ 2) ^ D = ((1 + t ^ 2) ^ 2) ^ i * ((1 + t ^ 2) ^ 2) ^ (D - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hsplit]
  have hdi : ((1 + t ^ 2) ^ 2) ^ i ≠ 0 := pow_ne_zero i hden_ne
  field_simp [hdi]

/-! ## 4. 48-limb `QRing (MvPolynomial (Fin 48) M31Q)` challenge polynomials -/

abbrev ChalQPoly := QRing (MvPolynomial (Fin 48) M31Q)

def qVar (k : Fin 12) : ChalQPoly :=
  ⟨MvPolynomial.X ⟨4 * k.val, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 1, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 2, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 3, by omega⟩⟩

theorem qdeg_qVar (k : Fin 12) : qdeg (qVar k) ≤ 1 := by
  rw [qdeg_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (change (MvPolynomial.X _).totalDegree ≤ 1;
     rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))

def qAlpha (i : Fin 10) : ChalQPoly := qVar ⟨i.val, by omega⟩
def qT0 : ChalQPoly := qVar ⟨10, by omega⟩
def qT1 : ChalQPoly := qVar ⟨11, by omega⟩

def qSuccCarry : ℕ → ChalQPoly
  | 0 => 1
  | k + 1 => (if h : k < 10 then qAlpha ⟨9 - k, by omega⟩ else 0) * qSuccCarry k

def qSuccPoint (c : Fin 10) : ChalQPoly :=
  let carry := qSuccCarry (9 - c.val)
  qAlpha c + carry - (qAlpha c * carry + qAlpha c * carry)

def qXor12Point (c : Fin 10) : ChalQPoly :=
  if c.val = 7 ∨ c.val = 6 then 1 - qAlpha c else qAlpha c

def qEqPoly (r : ℕ) (pts : Fin 10 → ChalQPoly) : ChalQPoly :=
  ∏ i : Fin 10, if r.testBit (9 - i.val) then pts i else 1 - pts i

def qExtraPoly (d : ℕ) : ChalQPoly :=
  if d < 28 then qAlpha ⟨8, by omega⟩ ^ d
  else if d < 56 then qAlpha ⟨9, by omega⟩ ^ (d - 28)
  else 0

theorem qdeg_qSuccCarry : ∀ k : ℕ, qdeg (qSuccCarry k) ≤ k
  | 0 => by simp [qSuccCarry, qdeg_one]
  | k + 1 => by
    rw [qSuccCarry]
    refine (qdeg_mul_le _ _).trans ?_
    have h1 : qdeg (if h : k < 10 then qAlpha ⟨9 - k, by omega⟩ else 0) ≤ 1 := by
      split_ifs
      · exact qdeg_qVar _
      · simp [qdeg_zero]
    have ih := qdeg_qSuccCarry k
    omega

theorem qdeg_qSuccPoint (c : Fin 10) : qdeg (qSuccPoint c) ≤ 10 - c.val := by
  unfold qSuccPoint
  have hc := qdeg_qSuccCarry (9 - c.val)
  have ha : qdeg (qAlpha c) ≤ 1 := qdeg_qVar _
  have hm : qdeg (qAlpha c * qSuccCarry (9 - c.val)) ≤ 10 - c.val :=
    (qdeg_mul_le _ _).trans (by omega)
  have hadd : qdeg (qAlpha c + qSuccCarry (9 - c.val)) ≤ 10 - c.val :=
    (qdeg_add_le _ _).trans (max_le (by omega) (by omega))
  have h2 : qdeg (qAlpha c * qSuccCarry (9 - c.val) + qAlpha c * qSuccCarry (9 - c.val)) ≤ 10 - c.val :=
    (qdeg_add_le _ _).trans (max_le hm hm)
  exact (qdeg_sub_le _ _).trans (max_le hadd h2)

theorem qdeg_qXor12Point (c : Fin 10) : qdeg (qXor12Point c) ≤ 1 := by
  unfold qXor12Point
  split_ifs
  · exact (qdeg_sub_le _ _).trans (max_le (by rw [qdeg_one]; omega) (qdeg_qVar _))
  · exact qdeg_qVar _

theorem qdeg_qEqPoly (r : ℕ) (pts : Fin 10 → ChalQPoly) (d : Fin 10 → ℕ)
    (hd : ∀ i, qdeg (pts i) ≤ d i) :
    qdeg (qEqPoly r pts) ≤ ∑ i : Fin 10, d i := by
  unfold qEqPoly
  refine qdeg_prod_le _ _ d fun i _ => ?_
  split_ifs
  · exact hd i
  · exact (qdeg_sub_le _ _).trans (max_le (by rw [qdeg_one]; omega) (hd i))

theorem qdeg_qExtraPoly (d : ℕ) : qdeg (qExtraPoly d) ≤ 27 := by
  unfold qExtraPoly
  split_ifs with h1 h2
  · exact (qdeg_pow_le _ d).trans
      ((Nat.mul_le_mul_left d (qdeg_qVar ⟨8, by omega⟩)).trans (by omega))
  · exact (qdeg_pow_le _ (d - 28)).trans
      ((Nat.mul_le_mul_left (d - 28) (qdeg_qVar ⟨9, by omega⟩)).trans (by omega))
  · simp [qdeg_zero]

end

/-! ## 5. Row-split `List Nat` inverse certificate bridge -/

def dotModQ (P : ℕ) (a b : List ℕ) : ℕ :=
  (List.zipWith (· * ·) a b).foldl (fun acc x => (acc + x) % P) 0

private theorem foldl_add_modQ (P : ℕ) : ∀ (xs : List ℕ) (acc : ℕ),
    xs.foldl (fun a x => (a + x) % P) acc % P = (acc + xs.sum) % P
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_add_modQ P xs, Nat.mod_add_mod, Nat.add_assoc]

private theorem list_sum_zipWith_eq_fin_sumQ : ∀ (n : ℕ) (a b : List ℕ),
    a.length = n → b.length = n →
    (List.zipWith (· * ·) a b).sum = ∑ k : Fin n, a.getD k.val 0 * b.getD k.val 0
  | 0, [], [], _, _ => by simp
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h => by simp at h
  | n + 1, x :: xs, y :: ys, hx, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    change x * y + (List.zipWith (· * ·) xs ys).sum =
      x * y + ∑ k : Fin n, xs.getD k.val 0 * ys.getD k.val 0
    rw [list_sum_zipWith_eq_fin_sumQ n xs ys hx hy]
  | n + 1, [], _, hx, _ => by simp at hx
  | n + 1, _, [], _, hy => by simp at hy

theorem det_ne_zero_of_rowfn_inv {P n : ℕ} [Fact (Nat.Prime P)]
    (rowA rowBT : ℕ → List ℕ)
    (hA : ∀ i : Fin n, (rowA i.val).length = n)
    (hBT : ∀ j : Fin n, (rowBT j.val).length = n)
    (hok : ∀ i : Fin n,
      (List.range n).all (fun j =>
        dotModQ P (rowA i.val) (rowBT j) == if i.val == j then 1 else 0) = true) :
    (Matrix.of fun i j : Fin n => (((rowA i.val).getD j.val 0 : ℕ) : ZMod P)).det ≠ 0 := by
  have hPgt : 1 < P := (Fact.out : Nat.Prime P).one_lt
  set MA : Matrix (Fin n) (Fin n) (ZMod P) :=
    Matrix.of fun i j => (((rowA i.val).getD j.val 0 : ℕ) : ZMod P)
  set MB : Matrix (Fin n) (Fin n) (ZMod P) :=
    Matrix.of fun k j => (((rowBT j.val).getD k.val 0 : ℕ) : ZMod P)
  have hmul : MA * MB = 1 := by
    ext i j
    simp only [MA, MB, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hi := hok i
    rw [List.all_eq_true] at hi
    have hij := hi j.val (List.mem_range.mpr j.isLt)
    simp only [beq_iff_eq] at hij
    have hdot := foldl_add_modQ P (List.zipWith (· * ·) (rowA i.val) (rowBT j.val)) 0
    rw [zero_add, list_sum_zipWith_eq_fin_sumQ n _ _ (hA i) (hBT j)] at hdot
    have hnat : (∑ k : Fin n, (((rowA i.val).getD k.val 0 : ℕ) : ZMod P) *
        (((rowBT j.val).getD k.val 0 : ℕ) : ZMod P)) =
        (((∑ k : Fin n, (rowA i.val).getD k.val 0 * (rowBT j.val).getD k.val 0) % P : ℕ) : ZMod P) := by
      rw [ZMod.natCast_mod, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul]
    rw [hnat, ← hdot]
    change ((dotModQ P (rowA i.val) (rowBT j.val) % P : ℕ) : ZMod P) = _
    rw [hij]
    by_cases h : i = j
    · subst h; simp [Nat.mod_eq_of_lt hPgt]
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  intro hd
  have h1 : (MA * MB).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at h1
  exact zero_ne_one h1

end AspisG35.QRingGeneric
