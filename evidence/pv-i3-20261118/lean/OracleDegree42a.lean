import OracleRoundEncoding41
import ModelJoin40c
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial completeTerminalPolynomial
attribute [local irreducible] actualMaskPolynomial actualExtraPolynomial sampleSumPolynomial

theorem sample_round_lt42 (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (alpha : Fin 10 → QM31Exact)
    (round : U32) (hr : round.val < 10) :
    (sampleSumPolynomial (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,
      oracleBase41 alpha,round,U32.wrapping_sub 9#u32 round,a)) (oracleCount41 round)).natDegree < 28 := by
  exact fixed_round_lt40 sp columns c eta coefficients (oracleBase41 alpha) round (round_remaining_shape round hr)

#print axioms sample_round_lt42
end I3
