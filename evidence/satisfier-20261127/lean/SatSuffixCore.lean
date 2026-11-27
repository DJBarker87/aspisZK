import SatDegreeCore
import OracleComponents41
import I3OracleSumDegree
import DegreeAssembly42c

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] m31PrimeFact cm31Rootless qm31Rootless
attribute [local irreducible] I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial
attribute [local irreducible] I3.encodeColumns42 extraRepresentation I3.emittedChallenge42 I3.emittedRep42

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

/-- One line of the real terminal has degree at most 27, at arbitrary fixed
other coordinates. This bypasses emitted suffix counters entirely. -/
theorem oracle_line_polynomial {L : Type} [Field L] (base : Subfield QM31Exact)
    (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift)
    (columns : Columns QM31Exact 10) (pre suffix : List QM31Exact)
    (hlen : pre.length + 1 + suffix.length = 10) :
    ∃ p : Polynomial QM31Exact, p.natDegree ≤ 27 ∧ ∀ x,
      p.eval x = oracle pub.w (extraCoefficients pub.order pub.first) pub.shift
        (I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp)
        pub.challenge pub.eta columns (pre ++ x :: suffix) := by
  let bc := fun i => (pre ++ 0 :: suffix).getD i 0
  let coord := I3.selectorLine bc pre.length
  let encoded := I3.encodeColumns42 columns
  let ch := I3.emittedChallenge42 pub.challenge pub.eta
  let eta := I3.emittedRep42 pub.eta
  let coefficients := extraRepresentation (extraCoefficients pub.order pub.first) (columns 28)
  let p := I3.actualMaskPolynomial encoded coord + C (PVQM31.absQM31 eta) *
    I3.actualTerminalPolynomial sp encoded ch coord + I3.actualExtraPolynomial coefficients coord
  refine ⟨p, ?_, ?_⟩
  · change (I3.actualMaskPolynomial encoded (I3.selectorLine bc pre.length) +
      C (PVQM31.absQM31 eta) * I3.actualTerminalPolynomial sp encoded ch (I3.selectorLine bc pre.length) +
      I3.actualExtraPolynomial coefficients (I3.selectorLine bc pre.length)).natDegree ≤ 27
    exact I3.oracle_sum_degree sp encoded ch eta coefficients bc ⟨pre.length,by omega⟩
  · intro x
    have hc : ∀ i : Fin 10, (coord i.val).eval x = (pre ++ x :: suffix).getD i.val 0 :=
      fun i => selector_list_coordinates pre suffix x i.val
    have he := I3.extra_match41 (extraCoefficients pub.order pub.first) (columns 28) coefficients
      (pre ++ x :: suffix) coord x (extraRepresentation_cell _ _) (hc 8) (hc 9)
    exact (I3.oracle_components41 base _ sp pub ch eta (fun _ => coefficients) I3.encodeColumns42
      columns (pre ++ x :: suffix) coord x
      (I3.maskWeights42_on_points pub.w hw _ (by simp only [List.length_append,List.length_cons]; omega) _ _ hc)
      (I3.maskClaims42_canonical columns _ _ _ hc) hc (I3.eta_encoding42 pub.eta)
      (I3.terminal_match42 base _ sp pub ch I3.encodeColumns42
        (I3.terminalChallenge42_canonical base (I3.canonicalEmbedding42 base) pub)
        (I3.terminalClaims42_of_shift pub hs)) he).symm

#print axioms selector_list_coordinates
#print axioms oracle_line_polynomial
end PTOP.Satisfier
end
