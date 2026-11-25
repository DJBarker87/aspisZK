import OracleMaskLinear41e
import OracleMaskLinear41f
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows

/-- ADDED: each model weight is the emitted selected-mask polynomial applied
    to the corresponding unit lane. This includes zero weights for unused lanes. -/
def MaskWeights41 (w : Fin 29 → List QM31Exact → QM31Exact)
    (x : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact) : Prop :=
  ∀ l : Fin 29, w l x = (selectedMaskMap41 coord (Pi.single l 1)).eval z

/-- ADDED: the encoded unshifted claims match every model column MLE. -/
def MaskClaims41 (columns : Columns QM31Exact 10) (encoded : QColumns)
    (x : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact) : Prop :=
  ∀ l : Fin 29, mle (columns l) x =
    (claimAtPolynomial encoded (fun i : Fin 10 => coord i.val) 0 l.val).eval z

theorem mask_match41 (w : Fin 29 → List QM31Exact → QM31Exact)
    (columns : Columns QM31Exact 10) (encoded : QColumns)
    (x : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (added_weights : MaskWeights41 w x coord z)
    (added_claims : MaskClaims41 columns encoded x coord z) :
    mask w columns x = (actualMaskPolynomial encoded coord).eval z := by
  classical
  calc
    mask w columns x = ∑ l : Fin 29, w l x * mle (columns l) x := rfl
    _ = ∑ l : Fin 29,
      (claimAtPolynomial encoded (fun i : Fin 10 => coord i.val) 0 l.val).eval z *
      (selectedMaskMap41 coord (Pi.single l 1)).eval z := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [added_weights l, added_claims l]
        exact mul_comm _ _
    _ = (selectedMaskMap41 coord
      (fun l => claimAtPolynomial encoded (fun i : Fin 10 => coord i.val) 0 l.val)).eval z := by
        rw [selectedMaskMap_sum41]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
    _ = (actualMaskPolynomial encoded coord).eval z :=
      congrArg (fun p : Polynomial QM31Exact => p.eval z) (selectedMaskMap_actual41 encoded coord)

#print axioms mask_match41
end I3
