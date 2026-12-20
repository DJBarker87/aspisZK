import Priv.P11.Digit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace V2.ZK.Packed
open V2.Sound
set_option autoImplicit false

/-- Check a bounded range, one row or one column at a time. -/
def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem each {n : ℕ} {f : ℕ → Bool} (h : every f n = true) (i : Fin n) : f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    obtain lt|eq := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt)
    · exact ih h.2 ⟨_,lt⟩
    · rw [eq]; exact h.1

abbrev Table := ℕ → ℕ

def row (n : ℕ) (a b : Table) (i : ℕ) :=
  every (fun j => cell n (a i) (b j) == (if i = j then 1 else 0)) n

def valid (n : ℕ) (a b : Table) :=
  every (fun i => small n (a i) && small n (b i) && row n a b i) n

def matrix (n : ℕ) (a : Table) : Matrix (Fin n) (Fin n) M :=
  fun i j => digit (a i.val) j.val

theorem certified (n : ℕ) (a b : Table) (nz : 0 < n) (hn : n ≤ 319)
    (ok : valid n a b = true) : (matrix n a).det ≠ 0 := by
  let C : Matrix (Fin n) (Fin n) M := fun i j => digit (b j.val) (n-1-i.val)
  have h (i : Fin n) : (small n (a i.val) = true ∧ small n (b i.val) = true) ∧
      row n a b i.val = true := by
    simpa only [Bool.and_eq_true] using (each ok i)
  have eq : matrix n a * C = 1 := by
    ext i j
    have e : cell n (a i.val) (b j.val) = (if i.val = j.val then 1 else 0) :=
      eq_of_beq (each (h i).2 j)
    rw [Matrix.mul_apply,Matrix.one_apply]
    refine (central nz hn (h i).1.1 (h j).1.2).symm.trans ?_
    simp only [e,Fin.val_inj]
    split <;> simp
  intro z
  have r := congrArg Matrix.det eq
  rw [Matrix.det_mul,z,zero_mul,Matrix.det_one] at r
  exact zero_ne_one r

#print axioms each
#print axioms certified
end V2.ZK.Packed
