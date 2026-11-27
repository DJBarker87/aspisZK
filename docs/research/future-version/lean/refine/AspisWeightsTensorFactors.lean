import AspisAcceptanceAlgebra

/-! Symbolic finite-support radix-four tensors. No concrete table reduction. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisWeightsFactors
open AspisFuture.StageD AspisR1.RoundPairing

variable {K E : Type} [Field K] [Field E]

/-- Low digit first, with zero extension beyond the tensor's support. -/
def tensor : List (Fin 4 → E) → Nat → E
  | [], j => if j = 0 then 1 else 0
  | f :: fs, j => f ⟨j % 4, Nat.mod_lt _ (by omega)⟩ * tensor fs (j / 4)

theorem tensor_at_digit (f : Fin 4 → E) (fs : List (Fin 4 → E))
    (j : Nat) (a : Fin 4) :
    tensor (f :: fs) (4 * j + a.val) = f a * tensor fs j := by
  have hmod : (4 * j + a.val) % 4 = a.val := by have := a.isLt; omega
  have hdiv : (4 * j + a.val) / 4 = j := by have := a.isLt; omega
  simp only [tensor, hmod, hdiv]

def digitDot (iota : K →+* E) (r0 r1 : K) (f : Fin 4 → E) : E :=
  ∑ a : Fin 4, eqw iota [r0, r1] a.val * f a

/-- A pair of binary folds contracts exactly one radix-four tensor factor. -/
theorem fold_pair_tensor (iota : K →+* E) (r0 r1 : K)
    (f : Fin 4 → E) (fs : List (Fin 4 → E)) (j : Nat) :
    fold (iota r1) (fold (iota r0) (tensor (f :: fs))) j =
      digitDot iota r0 r1 f * tensor fs j := by
  have hv0 : tensor (f :: fs) (4 * j) = f 0 * tensor fs j := by
    simpa using tensor_at_digit f fs j 0
  have hv1 : tensor (f :: fs) (4 * j + 1) = f 1 * tensor fs j := by
    simpa using tensor_at_digit f fs j 1
  have hv2 : tensor (f :: fs) (4 * j + 2) = f 2 * tensor fs j := by
    simpa using tensor_at_digit f fs j 2
  have hv3 : tensor (f :: fs) (4 * j + 3) = f 3 * tensor fs j := by
    simpa using tensor_at_digit f fs j 3
  simp only [fold]
  rw [show 2 * (2 * j) = 4 * j by omega,
    show 2 * (2 * j + 1) = 4 * j + 2 by omega,
    show 4 * j + 2 + 1 = 4 * j + 3 by omega]
  simp only [hv0, hv1, hv2, hv3]
  simp only [digitDot, Fin.sum_univ_four, eqw]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, mul_one]
  ring

/-- Each entry supplies its two binary challenges and its tensor factor. -/
def challenges : List (K × K × (Fin 4 → E)) → List K
  | [] => []
  | x :: xs => x.1 :: x.2.1 :: challenges xs

def factors (xs : List (K × K × (Fin 4 → E))) : List (Fin 4 → E) :=
  xs.map (fun x => x.2.2)

def productDigits (iota : K →+* E) : List (K × K × (Fin 4 → E)) → E
  | [] => 1
  | x :: xs => digitDot iota x.1 x.2.1 x.2.2 * productDigits iota xs

/-- Repeated folding contracts a tensor to the product of its digit sums. -/
theorem foldAll_tensor (iota : K →+* E) (xs : List (K × K × (Fin 4 → E)))
    (c : E) (j : Nat) :
    foldAll iota (challenges xs) (fun m => c * tensor (factors xs) m) j =
      c * productDigits iota xs * tensor [] j := by
  induction xs generalizing c j with
  | nil => simp [challenges, factors, foldAll, productDigits]
  | cons x xs ih =>
    simp only [challenges, foldAll]
    change foldAll iota (challenges xs)
      (fold (iota x.2.1) (fold (iota x.1)
        (fun m => c * tensor (x.2.2 :: factors xs) m))) j = _
    have hscale : fold (iota x.2.1) (fold (iota x.1)
        (fun m => c * tensor (x.2.2 :: factors xs) m)) =
        fun m => (c * digitDot iota x.1 x.2.1 x.2.2) * tensor (factors xs) m := by
      funext m
      calc
        _ = c * fold (iota x.2.1) (fold (iota x.1)
            (tensor (x.2.2 :: factors xs))) m := by simp only [fold]; ring
        _ = _ := by rw [fold_pair_tensor]; ring
    rw [hscale, ih]
    simp only [productDigits]
    ring

/-- A dual fold contracts one factor against its permuted alpha powers. -/
theorem dualFold_tensor {n : Nat} (alpha : E) (f : Fin 4 → E)
    (fs : List (Fin 4 → E)) (j : Fin n) :
    dualFold alpha (fun i : Fin (4 * n) => tensor (f :: fs) i.val) j =
      (quarter * ∑ a : Fin 4, f a * alpha ^ ((4 - a.val) % 4)) * tensor fs j.val := by
  simp only [dualFold, AspisR1.childIndex_val, tensor_at_digit, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

#print axioms tensor_at_digit
#print axioms fold_pair_tensor
#print axioms foldAll_tensor
#print axioms dualFold_tensor
end AspisWeightsFactors
