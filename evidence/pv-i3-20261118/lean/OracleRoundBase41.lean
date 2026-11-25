import OracleRoundValue41
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

theorem oracle_round_base41 (sp : DigestPublic) (columns : QColumns)
    (challenge : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (alpha : Fin 10 → QM31Exact) (round : U32) (x : QM31Exact) :
    (roundOracleTerm(sp,columns,challenge,eta,coefficients,
      (fun i => if h : i < 10 then alpha ⟨i,h⟩ else 0),round)).eval x =
    (sampleSumPolynomial (fun a => sampleOracleTerm(sp,columns,challenge,eta,coefficients,
      oracleBase41 alpha,round,U32.wrapping_sub 9#u32 round,a)) (oracleCount41 round)).eval x := by
  have hb : (fun i => if h : i < 10 then alpha ⟨i,h⟩ else 0) = oracleBase41 alpha := rfl
  exact congrArg (fun b => (sampleSumPolynomial
    (fun a => sampleOracleTerm(sp,columns,challenge,eta,coefficients,b,round,U32.wrapping_sub 9#u32 round,a))
      (oracleCount41 round)).eval x) hb

#print axioms oracle_round_base41
end I3
