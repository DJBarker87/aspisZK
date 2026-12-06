import I3CompleteOracleDegree
import I3SamplePolynomial

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.actualMaskPolynomial I3.actualTerminalPolynomial
  I3.actualExtraPolynomial I3.completeTerminalPolynomial I3.selectedMaskPolynomial
  I3.extraPolynomial

/-- Base point for `I3.selectorLine` matching `Pin3Fold.samplePoint 10 cs r x a`. -/
def sampleBase (cs : Nat → QM31Exact) (r a i : Nat) : QM31Exact :=
  if i < r then cs i
  else if a / 2 ^ (9 - i) % 2 = 0 then 0 else 1

/-- Round polynomial family in `AspisV8R15.ExactTowerBase.QM31Exact`. -/
def hostRoundPolyExact (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (cs : Nat → QM31Exact) (r : Nat) : Polynomial QM31Exact :=
  I3.sampleSumPolynomial
    (fun a =>
      I3.actualMaskPolynomial columns (I3.selectorLine (sampleBase cs r a) r) +
      C (absQM31 eta) *
        I3.actualTerminalPolynomial sp columns c (I3.selectorLine (sampleBase cs r a) r) +
      I3.actualExtraPolynomial coefficients (I3.selectorLine (sampleBase cs r a) r))
    (2 ^ (9 - r))

theorem hostRoundPolyExact_deg (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (cs : Nat → QM31Exact) (r : Nat) (hr : r < 10) :
    (hostRoundPolyExact sp columns c eta coefficients cs r).natDegree ≤ 27 := by
  unfold hostRoundPolyExact
  apply I3.sampleSumPolynomial_degree _ _ 27
  intro a _
  lift r to Fin 10 using hr with j
  exact I3.complete_oracle_degree sp columns c eta coefficients (sampleBase cs j.val a) j

end Pin3Redo
