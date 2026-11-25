import I3LastRoundSumGeneric
import I3FixedRoundDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
theorem last_round_polynomial (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact) :
    roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)=
      oracleTerm(sp,columns,c,eta,coefficients,selectorLine base 9) :=
  last_round_sum_generic (fun b variableIndex => oracleTerm(sp,columns,c,eta,coefficients,selectorLine b variableIndex)) base

#print axioms last_round_polynomial
end I3
