import DegreeFromEncoding42b
import OracleEncoding42
import OracleDegree42a
import DegreeAssembly42e
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial completeTerminalPolynomial
attribute [local irreducible] actualMaskPolynomial actualExtraPolynomial sampleSumPolynomial oracle Degree27 roundWord42

theorem degree_join42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_encoding42 : OracleEncoding42 base tr sp pub) (columns : Columns QM31Exact 10) :
    Degree27 10 pub.alpha (oracle pub.w (extraCoefficients pub.order pub.first) pub.shift
      (terminal40 tr sp) pub.challenge pub.eta columns) :=
  degree_from_encoding41_42 base tr sp pub (OracleEncoding42.to41 base tr sp pub added_encoding42) columns

#print axioms degree_join42
end I3
