import I3CompositionPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def terminalPartsPolynomial (mu : QM31Exact) (eq comp h1 active : Polynomial QM31Exact) : Polynomial QM31Exact :=
  eq*comp+C mu*h1+C (mu*mu)*((1-active)*h1)

theorem terminalPartsPolynomial_degree (mu : QM31Exact) (eq comp h1 active : Polynomial QM31Exact)
    (heq : eq.natDegree≤1) (hcomp : comp.natDegree≤26) (hh1 : h1.natDegree≤1)
    (hactive : active.natDegree≤1) : (terminalPartsPolynomial mu eq comp h1 active).natDegree≤27 := by
  have hmain : (eq*comp).natDegree≤27 := Polynomial.natDegree_mul_le.trans (by omega)
  have hterm1 : (C mu*h1).natDegree≤1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using hh1)
  have hsub : ((1 : Polynomial QM31Exact)-active).natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hactive)
  have hprod : ((1-active)*h1).natDegree≤2 := Polynomial.natDegree_mul_le.trans (by omega)
  have hterm2 : (C (mu*mu)*((1-active)*h1)).natDegree≤2 :=
    Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using hprod)
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ (by omega)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le hmain (by omega))

#print axioms terminalPartsPolynomial_degree
end I3
