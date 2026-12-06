import OracleMatch41b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

/-- ADDED, unproved terminal-component transport on all columns and points.
The coordinate hypothesis applies to the unshifted point; the equality itself
still includes both shifted claim points and the challenge transport. -/
def TerminalMatch41 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (challenge : aspis_core.state_only_prefix.r0.Challenges)
    (encode : Columns QM31Exact 10 → QColumns) : Prop :=
  ∀ (columns : Columns QM31Exact 10) (point : List QM31Exact)
      (coord : Nat → Polynomial QM31Exact) (z : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) →
    terminal40 tr sp
      ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift point columns)).1)
      point pub.challenge = (actualTerminalPolynomial sp (encode columns) challenge coord).eval z

#check TerminalMatch41
end I3
