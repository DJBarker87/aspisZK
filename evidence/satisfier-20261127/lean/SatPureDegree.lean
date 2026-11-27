import SatFiniteDegree
import SatSuffixCore

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Abstract representation data gives the complete model degree statement. -/
theorem degree_of_line_representation {L : Type} [Field L] (base : Subfield QM31Exact)
    {embedding : I3.Embedding39 QM31Exact base}
    (tr : I3.TerminalTransport40 QM31Exact base embedding) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (e : LineRepresentation base tr sp pub) :
    PTOP.SpecAttemptPivot.terminalDegree (I3.terminal40 tr sp) pub := by
  intro columns
  apply degree_from_lines
  intro pre suffix hlen
  exact oracle_line_polynomial base tr sp pub e columns pre suffix hlen

#print axioms degree_of_line_representation
end PTOP.Satisfier
end
