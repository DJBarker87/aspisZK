import I3CopyReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def copyRowArray (row : aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension) (s : Fin 4) :=
  match s.val with
  | 0 => row.producer_values
  | 1 => row.producer_weights
  | 2 => row.consumer_values
  | _ => row.consumer_weights

def copyResidualPolynomial (chi : QM31Exact) (helper : Polynomial QM31Exact)
    (row : Fin 4 → Fin 2 → Polynomial QM31Exact) :=
  copyResidualFormula (C chi) helper (row 0 0) (row 0 1) (row 2 0) (row 2 1)
    (row 1 0) (row 1 1) (row 3 0) (row 3 1)

theorem copy_residual_polynomial
    (row : aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension)
    (helper chi out : aspis_core.field.QM31)
    (hrow : ∀ s : Fin 4, ∀ y ∈ (copyRowArray row s).val, CanonQM31 y)
    (hh : CanonQM31 helper) (hc : CanonQM31 chi)
    (ph : Polynomial QM31Exact) (pr : Fin 4 → Fin 2 → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ph.eval x=absQM31 helper)
    (er : ∀ s : Fin 4, ∀ i : Fin 2, (pr s i).eval x=absQM31 ((copyRowArray row s)[i.val]!))
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual row helper chi=ok out) :
    CanonQM31 out ∧ absQM31 out=(copyResidualPolynomial (absQM31 chi) ph pr).eval x := by
  obtain ⟨co,eo⟩ := copy_residual_readback row helper chi out (hrow 0) (hrow 1) (hrow 2) (hrow 3) hh hc success
  refine ⟨co,?_⟩
  rw [eo]
  simp only [copyResidualPolynomial,copyResidualFormula,Polynomial.eval_sub,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,eh,er 0 0,er 0 1,er 2 0,er 2 1,er 1 0,er 1 1,er 3 0,er 3 1]
  rfl

theorem copyResidualPolynomial_degree (chi : QM31Exact) (helper : Polynomial QM31Exact)
    (row : Fin 4 → Fin 2 → Polynomial QM31Exact)
    (hh : helper.natDegree≤1)
    (hv : ∀ i : Fin 2, (row 0 i).natDegree≤2 ∧ (row 2 i).natDegree≤2)
    (hw : ∀ i : Fin 2, (row 1 i).natDegree≤1 ∧ (row 3 i).natDegree≤1) :
    (copyResidualPolynomial chi helper row).natDegree≤9 :=
  copyResidualFormula_degree chi _ _ _ _ _ _ _ _ _ hh (hv 0).1 (hv 1).1 (hv 0).2 (hv 1).2
    (hw 0).1 (hw 1).1 (hw 0).2 (hw 1).2

#print axioms copy_residual_polynomial
#print axioms copyResidualPolynomial_degree
end I3
