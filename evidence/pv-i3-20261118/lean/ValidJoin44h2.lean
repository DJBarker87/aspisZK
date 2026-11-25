import ValidJoin44h
import ValidJoin44f
import RecordJoin42

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial terminal40 encodeColumns42

 theorem terminal_view_match44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (matchTerminal : TerminalMatch41 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c encodeColumns42)
    (columns : Columns QM31Exact 10) (pt : List QM31Exact) :
    terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
      (PTOP.MaskValidity2.view pub.shift columns pt) pt pub.challenge =
      (actualTerminalPolynomial sp (encodeColumns42 columns) c
        (fun i => Polynomial.C (pt.getD i 0))).eval 0 := by
  rw [← claims_view44 (extraCoefficients pub.order pub.first) pub.shift columns pt]
  exact matchTerminal columns pt (fun i => Polynomial.C (pt.getD i 0)) 0
    (by intro i; exact Polynomial.eval_C)


#print axioms terminal_view_match44
end I3
