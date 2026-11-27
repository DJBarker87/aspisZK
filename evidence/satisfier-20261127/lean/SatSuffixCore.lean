import OracleComponents41
import OracleMatch41d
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

/-- Changing the distinguished coordinate of a list is a symbolic line.
There is no machine-word enumeration or concrete suffix reduction here. -/
theorem selector_list_coordinates (pre suffix : List QM31Exact) (x : QM31Exact) (i : Nat) :
    (I3.selectorLine (fun k => (pre ++ 0 :: suffix).getD k 0) pre.length i).eval x =
      (pre ++ x :: suffix).getD i 0 := by
  induction pre generalizing i with
  | nil =>
    cases i <;> simp [I3.selectorLine]
  | cons a pre ih =>
    cases i with
    | zero => simp [I3.selectorLine]
    | succ i => simpa [I3.selectorLine] using ih i

/-- Pointwise representation facts only. Suffix enumeration and platform
constants are absent; encoders remain abstract throughout the generic proof. -/
structure LineRepresentation {L : Type} [Field L] (base : Subfield QM31Exact)
    {embedding : I3.Embedding39 QM31Exact base}
    (tr : I3.TerminalTransport40 QM31Exact base embedding) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22) where
  challenge : aspis_core.state_only_prefix.r0.Challenges
  eta : aspis_core.field.QM31
  coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize
  encode : Columns QM31Exact 10 → I3.QColumns
  etaLaw : pub.eta = PVQM31.absQM31 eta
  terminalLaw : I3.TerminalMatch41 base tr sp pub challenge encode
  coefficientLaw : ∀ columns, I3.ExtraCoefficients41 (extraCoefficients pub.order pub.first)
    (columns 28) (coefficients columns)
  weightLaw : ∀ point, point.length = 10 → ∀ coord x,
    (∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) →
    I3.MaskWeights41 pub.w point coord x
  claimLaw : ∀ columns point coord x,
    (∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) →
    I3.MaskClaims41 columns (encode columns) point coord x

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
  exact (I3.oracle_components41 base tr sp pub e.challenge e.eta e.coefficients e.encode
    columns (pre ++ x :: suffix) (I3.selectorLine bc pre.length) x
    (e.weightLaw _ (by simp only [List.length_append,List.length_cons]; omega) _ _ hc)
    (e.claimLaw columns _ _ _ hc) hc e.etaLaw e.terminalLaw he).symm

#print axioms selector_list_coordinates
#print axioms oracle_line_polynomial
end PTOP.Satisfier
end
