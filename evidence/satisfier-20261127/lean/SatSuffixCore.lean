import SatLineRepresentation
import I3OracleSumDegree
import DegreeAssembly42c
import BinaryEnumeration42b

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial

/-- One source-terminal line, with all representation data abstract. -/
theorem oracle_line_polynomial {L : Type} [Field L] (base : Subfield QM31Exact)
    {embedding : I3.Embedding39 QM31Exact base}
    (tr : I3.TerminalTransport40 QM31Exact base embedding) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (e : LineRepresentation base tr sp pub)
    (columns : Columns QM31Exact 10) (pre suffix : List QM31Exact)
    (hlen : pre.length + 1 + suffix.length = 10) :
    ∃ p : Polynomial QM31Exact, p.natDegree ≤ 27 ∧ ∀ x,
      p.eval x = oracle pub.w (extraCoefficients pub.order pub.first) pub.shift
        (I3.terminal40 tr sp) pub.challenge pub.eta columns (pre ++ x :: suffix) := by
  let bc := fun i => (pre ++ 0 :: suffix).getD i 0
  refine ⟨I3.actualMaskPolynomial (e.encode columns) (I3.selectorLine bc pre.length) +
    C (PVQM31.absQM31 e.eta) * I3.actualTerminalPolynomial sp (e.encode columns) e.challenge (I3.selectorLine bc pre.length) +
    I3.actualExtraPolynomial (e.coefficients columns) (I3.selectorLine bc pre.length),
    I3.oracle_sum_degree sp (e.encode columns) e.challenge e.eta
      (e.coefficients columns) bc ⟨pre.length,by omega⟩, ?_⟩
  intro x
  have hc : ∀ i : Fin 10, ((I3.selectorLine bc pre.length) i.val).eval x = (pre ++ x :: suffix).getD i.val 0 :=
    fun i => selector_list_coordinates pre suffix x i.val
  have he := I3.extra_match41 (extraCoefficients pub.order pub.first) (columns 28) (e.coefficients columns)
    (pre ++ x :: suffix) (I3.selectorLine bc pre.length) x (e.coefficientLaw columns) (hc 8) (hc 9)
  have hpoint : (pre ++ x :: suffix).length = 10 := by
    simp only [List.length_append,List.length_cons]
    omega
  have hweights : I3.MaskWeights41 pub.w (pre ++ x :: suffix)
      (I3.selectorLine bc pre.length) x :=
    e.weightLaw (pre ++ x :: suffix) hpoint (I3.selectorLine bc pre.length) x hc
  have hclaims : I3.MaskClaims41 columns (e.encode columns) (pre ++ x :: suffix)
      (I3.selectorLine bc pre.length) x :=
    e.claimLaw columns (pre ++ x :: suffix) (I3.selectorLine bc pre.length) x hc
  exact (I3.oracle_components41 base tr sp pub e.challenge e.eta e.coefficients e.encode
    columns (pre ++ x :: suffix) (I3.selectorLine bc pre.length) x
    hweights hclaims hc e.etaLaw e.terminalLaw he).symm

#print axioms oracle_line_polynomial
end PTOP.Satisfier
end
