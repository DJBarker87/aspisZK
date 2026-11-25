import OracleRoundEncoding41
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem sample_macro_shape41 (sp : DigestPublic) (columns : QColumns)
    (challenge : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (alpha : Fin 10 → QM31Exact) (round : U32) (assignment : Nat) :
    sampleOracleTerm(sp,columns,challenge,eta,coefficients,oracleBase41 alpha,round,
      U32.wrapping_sub 9#u32 round,assignment) =
    oracleTerm(sp,columns,challenge,eta,coefficients,oracleCoord41 alpha round assignment) := by
  have hc : selectorLine (suffixBase (oracleBase41 alpha) round
      (U32.wrapping_sub 9#u32 round) (I2.usizen9 assignment)
      (U32.wrapping_sub 9#u32 round).val) round.val = oracleCoord41 alpha round assignment := rfl
  exact congrArg (fun q : Nat → Polynomial QM31Exact => oracleTerm(sp,columns,challenge,eta,coefficients,q)) hc

#print axioms sample_macro_shape41
end I3
