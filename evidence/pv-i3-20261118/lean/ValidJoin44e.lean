import ValidJoin44c
import ValidJoin43j

noncomputable section
namespace I3
open Classical
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LinkModel PTOP.ComposeArithmetic23P
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The four arrays of the model row in emitted pv,pw,cv,cw order. -/
def modelRowFields44 {F : Type} [Field F] (row : R0P.CopyRowExtension F)
    (s : Fin 4) (i : Fin 2) : F :=
  match s.val with
  | 0 => row.producerValues i
  | 1 => row.producerWeights i
  | 2 => row.consumerValues i
  | _ => row.consumerWeights i

/-- On active rows the model helper is exactly the genuine field helper,
including its zero-weight branch. No clear hypothesis is needed for equality. -/
theorem model_helper_genuine44 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lambda chi : F)
    (r : TraceRows) (active : R0P.CopyActiveRow (R0P.rowOf r)) :
    PTOP.TraceValidityP.helperR pre index variant lambda chi r =
      genuineHelper44 chi (modelRowFields44 (modelRow43 pre index variant lambda r)) := by
  rw [model_helper_active43 pre index variant lambda chi r active]
  simp only [PTOP.TraceValidityP.helperRowR, PTOP.TraceValidityP.helperTermR,
    genuineHelper44, helperTerm43, modelRowFields44, zero_add]
  rfl

theorem model_helper_inactive44 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lambda chi : F)
    (r : TraceRows) (inactive : ¬ R0P.CopyActiveRow (R0P.rowOf r)) :
    PTOP.TraceValidityP.helperR pre index variant lambda chi r = 0 := by
  exact if_neg inactive

/-- Inactive rows require no equality between model and emitted helpers. -/
theorem copy_oracle_inactive_zero44 (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (x : QM31Exact)
    (inactive : (activePrefixPolynomial high low 64).eval x = 0) :
    (copyOraclePolynomial lambda chi high low opening helper append variant).eval x = 0 := by
  unfold copyOraclePolynomial
  rw [Polynomial.eval_mul, inactive, zero_mul]

/-- Selector form of the model clear-row theorem, covering every Boolean row. -/
theorem model_selected_residual_zero44 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lambda chi : F)
    (clear : helperClear23 pre index variant lambda chi) (r : TraceRows) :
    (if R0P.CopyActiveRow (R0P.rowOf r) then (1 : F) else 0) *
      copyResidualFormula chi (PTOP.TraceValidityP.helperR pre index variant lambda chi r)
        ((modelRow43 pre index variant lambda r).producerValues 0)
        ((modelRow43 pre index variant lambda r).producerValues 1)
        ((modelRow43 pre index variant lambda r).consumerValues 0)
        ((modelRow43 pre index variant lambda r).consumerValues 1)
        ((modelRow43 pre index variant lambda r).producerWeights 0)
        ((modelRow43 pre index variant lambda r).producerWeights 1)
        ((modelRow43 pre index variant lambda r).consumerWeights 0)
        ((modelRow43 pre index variant lambda r).consumerWeights 1) = 0 := by
  by_cases active : R0P.CopyActiveRow (R0P.rowOf r)
  · rw [if_pos active, one_mul]
    exact model_helper_residual_zero43 pre index variant lambda chi clear r active
  · rw [if_neg active, zero_mul]

#print axioms model_helper_genuine44
#print axioms model_helper_inactive44
#print axioms copy_oracle_inactive_zero44
#print axioms model_selected_residual_zero44
end I3
