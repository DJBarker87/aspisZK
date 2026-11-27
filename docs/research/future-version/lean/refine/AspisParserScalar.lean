import AspisX1.Funs
namespace AspisRefine.Parser
open Aeneas Aeneas.Std
 theorem usize_add_result (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z := by
  change UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1
 theorem usize_mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1
theorem usize_sub_result (x y z : Usize) (hy : y.val ≤ x.val)
    (h : x.val - y.val = z.val) : (x - y : Result Usize) = .ok z := by
  change UScalar.sub x y = _
  unfold UScalar.sub
  rw [if_neg (by omega)]
  congr 1
  apply UScalar.val_eq_imp
  simp [h, Nat.mod_eq_of_lt (UScalar.hBounds z)]

theorem usize_wrapping_add_eq (x y z : Usize) (h : x.val + y.val = z.val) :
    Usize.wrapping_add x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, h]
  exact Nat.mod_eq_of_lt (UScalar.hSize z)

theorem usize_wrapping_mul_eq (x y z : Usize) (h : x.val * y.val = z.val) :
    Usize.wrapping_mul x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_mul_val_eq, h]
  exact Nat.mod_eq_of_lt (UScalar.hSize z)

#print axioms usize_wrapping_add_eq
#print axioms usize_wrapping_mul_eq
#print axioms usize_sub_result
#print axioms usize_add_result
#print axioms usize_mul_result
end AspisRefine.Parser
