import ValidJoin43c
import I3CopyOraclePolynomial

noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- A field row uses the emitted polynomial's order: pv,pw,cv,cw. -/
def genuineHelper44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) : F :=
  helperTerm43 chi (row 0 0) (row 1 0) + helperTerm43 chi (row 0 1) (row 1 1) -
  helperTerm43 chi (row 2 0) (row 3 0) - helperTerm43 chi (row 2 1) (row 3 1)

def rowClear44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) : Prop :=
  (∀ i, row 1 i ≠ 0 → chi ≠ row 0 i) ∧ (∀ i, row 3 i ≠ 0 → chi ≠ row 2 i)

theorem genuine_helper_residual44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F)
    (clear : rowClear44 chi row) :
    copyResidualFormula chi (genuineHelper44 chi row)
      (row 0 0) (row 0 1) (row 2 0) (row 2 1)
      (row 1 0) (row 1 1) (row 3 0) (row 3 1) = 0 := by
  exact residual_zero_clear43 chi (row 0 0) (row 0 1) (row 2 0) (row 2 1)
    (row 1 0) (row 1 1) (row 3 0) (row 3 1)
    (clear.1 0) (clear.1 1) (clear.2 0) (clear.2 1)

theorem copy_residual_eval44 (chi : QM31Exact) (helper : Polynomial QM31Exact)
    (row : Fin 4 → Fin 2 → Polynomial QM31Exact) (x : QM31Exact) :
    (copyResidualPolynomial chi helper row).eval x =
      copyResidualFormula chi (helper.eval x)
        ((row 0 0).eval x) ((row 0 1).eval x) ((row 2 0).eval x) ((row 2 1).eval x)
        ((row 1 0).eval x) ((row 1 1).eval x) ((row 3 0).eval x) ((row 3 1).eval x) := by
  simp only [copyResidualPolynomial, copyResidualFormula, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- Challenge-general copy result: helper is the genuine helper at exactly
this chi and this evaluated fold. Zero-weight poles are allowed. -/
theorem copy_oracle_genuine_zero44 (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (x : QM31Exact)
    (clear : rowClear44 chi (fun s i =>
      (copyPolyRow (copyFoldPolynomial high low (compressedPatternPolynomial lambda opening)
        append variant 136) s i).eval x))
    (added_genuine_helper44 : helper.eval x = genuineHelper44 chi (fun s i =>
      (copyPolyRow (copyFoldPolynomial high low (compressedPatternPolynomial lambda opening)
        append variant 136) s i).eval x)) :
    (copyOraclePolynomial lambda chi high low opening helper append variant).eval x = 0 := by
  unfold copyOraclePolynomial
  rw [Polynomial.eval_mul, copy_residual_eval44, added_genuine_helper44,
    genuine_helper_residual44 chi _ clear, mul_zero]

#print axioms genuine_helper_residual44
#print axioms copy_residual_eval44
#print axioms copy_oracle_genuine_zero44
end I3
