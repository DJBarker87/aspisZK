import I3CopyStateRow
import I3CopyFoldPolynomial
import I3PatternsReadback
import I3ActiveReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def copyOraclePolynomial (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) :=
  activePrefixPolynomial high low 64*copyResidualPolynomial chi helper
    (copyPolyRow (copyFoldPolynomial high low (compressedPatternPolynomial lambda opening) append variant 136))

theorem copyOraclePolynomial_degree (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (dh dl : Nat) (hsum : dh+dl≤1)
    (hh : ∀ i, (high i).natDegree≤dh) (hl : ∀ i, (low i).natDegree≤dl)
    (ho : ∀ i, (opening i).natDegree≤1) (hhelper : helper.natDegree≤1) :
    (copyOraclePolynomial lambda chi high low opening helper append variant).natDegree≤10 := by
  have hrow : ∀ row, (rowSelectorPolynomial high low row).natDegree≤1 := by
    intro row
    exact (rowSelectorPolynomial_degree high low row dh dl hh hl).trans hsum
  have hpattern : ∀ i, (compressedPatternPolynomial lambda opening i).natDegree≤1 :=
    fun i => compressedPatternPolynomial_degree lambda opening 1 i ho
  have hfold := copyFoldPolynomial_degree high low (compressedPatternPolynomial lambda opening) append variant 136 hrow hpattern
  obtain ⟨hv,hw⟩ := copyPolyRow_degree _ hfold
  have hres := copyResidualPolynomial_degree chi helper _ hhelper hv hw
  have hactive : (activePrefixPolynomial high low 64).natDegree≤1 :=
    (activePrefixPolynomial_degree high low dh dl 64 hh hl).trans hsum
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms copyOraclePolynomial_degree
end I3
