import OracleRoundValue41
import OracleEncoding42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem oracle_round_match42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_encoding42 : OracleEncoding42 base tr sp pub)
    (columns : Columns QM31Exact 10) (round : U32) (hr : round.val < 10) (x : QM31Exact) :
    let added_encoding := OracleEncoding42.to41 base tr sp pub added_encoding42
    (sampleSumPolynomial (fun a => sampleOracleTerm(sp,added_encoding.encode columns,
      added_encoding.challenge,added_encoding.eta,added_encoding.coefficients columns,
      oracleBase41 pub.alpha,round,U32.wrapping_sub 9#u32 round,a)) (oracleCount41 round)).eval x =
    cube (9-round.val) (fun suffix => oracle pub.w (extraCoefficients pub.order pub.first) pub.shift
      (terminal40 tr sp) pub.challenge pub.eta columns (oraclePrefix41 pub.alpha round hr ++ x :: suffix)) := by
  exact oracle_round_value41 base tr sp pub (OracleEncoding42.to41 base tr sp pub added_encoding42) columns round hr x

#print axioms oracle_round_match42
end I3
