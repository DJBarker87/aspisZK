import I3OracleNotation
import I3CompleteOracleDegree
import I3SuffixBaseModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

macro "sampleOracleTerm(" sp:term "," columns:term "," c:term "," eta:term "," coefficients:term "," base:term "," round:term "," remaining:term "," assignment:term ")" : term =>
  `(oracleTerm($sp,$columns,$c,$eta,$coefficients,
    selectorLine (suffixBase $base $round $remaining (I2.usizen9 $assignment) ($remaining).val) ($round).val))

theorem sample_oracle_term_degree (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact)
    (round remaining : U32) (hr : round.val+remaining.val=9) (assignment : Nat) :
    (sampleOracleTerm(sp,columns,c,eta,coefficients,base,round,remaining,assignment)).natDegree ≤ 27 := by
  generalize hb : suffixBase base round remaining (I2.usizen9 assignment) remaining.val=b
  generalize hv : round.val=v at *
  lift v to Fin 10 using (by omega) with j hj
  exact complete_oracle_degree sp columns c eta coefficients b j

#print axioms sample_oracle_term_degree
end I3
