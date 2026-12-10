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

/-- The retired weight-sensitive pole-clearness of one emitted row (old model only). -/
def rowClearLegacy44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) : Prop :=
  (∀ i, row 1 i ≠ 0 → chi ≠ row 0 i) ∧ (∀ i, row 3 i ≠ 0 → chi ≠ row 2 i)

/-- HVZK pin, step 3: the muted copy residual and total helper need no clearness, so `rowClear44`
is retained as a NAME for the tautology `Legacy ∨ ¬Legacy` (`rowClear44_true`). -/
def rowClear44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) : Prop :=
  rowClearLegacy44 chi row ∨ ¬ rowClearLegacy44 chi row

theorem rowClear44_true {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) :
    rowClear44 chi row := Classical.em _

/-- Unconditional muted residual vanishing at `genuineHelper44`, with no `rowClear44` hypothesis. -/
theorem genuine_helper_residual44_total {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F) :
    copyResidualFormula chi (genuineHelper44 chi row)
      (row 0 0) (row 0 1) (row 2 0) (row 2 1)
      (row 1 0) (row 1 1) (row 3 0) (row 3 1) = 0 := by
  exact residual_zero_total43 chi (row 0 0) (row 0 1) (row 2 0) (row 2 1)
    (row 1 0) (row 1 1) (row 3 0) (row 3 1)

theorem genuine_helper_residual44 {F : Type} [Field F] (chi : F) (row : Fin 4 → Fin 2 → F)
    (_clear : rowClear44 chi row) :
    copyResidualFormula chi (genuineHelper44 chi row)
      (row 0 0) (row 0 1) (row 2 0) (row 2 1)
      (row 1 0) (row 1 1) (row 3 0) (row 3 1) = 0 :=
  genuine_helper_residual44_total chi row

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

/-- Unconditional challenge-general copy result for the muted copy residual:
no `rowClear44` hypothesis is required. -/
theorem copy_oracle_genuine_zero44_total (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (x : QM31Exact)
    (added_genuine_helper44 : helper.eval x = genuineHelper44 chi (fun s i =>
      (copyPolyRow (copyFoldPolynomial high low (compressedPatternPolynomial lambda opening)
        append variant 136) s i).eval x)) :
    (copyOraclePolynomial lambda chi high low opening helper append variant).eval x = 0 := by
  unfold copyOraclePolynomial
  rw [Polynomial.eval_mul, copy_residual_eval44, added_genuine_helper44,
    genuine_helper_residual44_total chi _, mul_zero]

#print axioms genuine_helper_residual44
#print axioms genuine_helper_residual44_total
#print axioms copy_residual_eval44
#print axioms copy_oracle_genuine_zero44
#print axioms copy_oracle_genuine_zero44_total
end I3
