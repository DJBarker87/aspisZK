import AspisPinnedInput
import R1OpeningPolynomialView

/-! Symbolic arithmetic certificate interface. Horner composition is proved
for arbitrary coefficients and points; concrete consumers supply one bounded
field operation at a time. No recurrence on a generated field value unfolds. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open scoped BigOperators

def word (a b c d e f g h : Nat) : WideExact :=
  ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩

def horner {K : Type} [Semiring K] (x : K) : List K → K
  | [] => 0
  | c :: cs => c + x * horner x cs

/-- Certificate step: previous work is opaque and reused once. -/
theorem horner_step {K : Type} [Semiring K] (x c a b : K) (cs : List K)
    (tail : horner x cs = a) (cell : c + x*a = b) :
    horner x (c::cs) = b := by rw [horner,tail,cell]

/-- Generic bridge to the model's finite coefficient sum. -/
theorem horner_ofFn {K : Type} [CommSemiring K] (n : Nat) (c : Fin n → K) (x : K) :
    horner x (List.ofFn c) = ∑ j : Fin n, c j * x^j.val := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.ofFn_succ,horner,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Existing model polynomial evaluator, by the generic sum bridge. -/
theorem polynomial_eval {n : Nat} (c : Fin n → WideExact) (x : WideExact) :
    (AspisR1.OpeningPolynomialView.polynomial c).eval x = horner x (List.ofFn c) := by
  rw [AspisR1.OpeningPolynomialView.polynomial_eval,horner_ofFn]

#print axioms horner_step
#print axioms horner_ofFn
#print axioms polynomial_eval
end AspisRefine.PinnedArithmetic
