import OracleRoundValue41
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

def model_round_witness41_42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (e : OracleEncoding41 base tr sp pub) (columns : Columns QM31Exact 10) (r : Fin 10) :=
  let rd := roundWord42 r.val r.isLt
  have hrd : rd.val < 10 := by
    rw [show rd.val = r.val from roundWord42_val r.val r.isLt]
    exact r.isLt
  let p := sampleSumPolynomial (fun a => sampleOracleTerm(sp,e.encode columns,e.challenge,e.eta,e.coefficients columns,
    oracleBase41 pub.alpha,rd,U32.wrapping_sub 9#u32 rd,a)) (oracleCount41 rd)
  round_witness42 p
    (oracle pub.w (extraCoefficients pub.order pub.first) pub.shift (terminal40 tr sp) pub.challenge pub.eta columns)
    pub.alpha r
    (sample_round_lt42 sp (e.encode columns) e.challenge e.eta (e.coefficients columns) pub.alpha rd hrd)
    (fun x => oracle_round_value41 base tr sp pub e columns rd hrd x)

#print axioms model_round_witness41_42
end I3
