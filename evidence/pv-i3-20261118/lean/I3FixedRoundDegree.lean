import I3SampleOracleTerm
import I3SamplePolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

macro "roundOracleTerm(" sp:term "," columns:term "," c:term "," eta:term "," coefficients:term "," base:term "," round:term ")" : term =>
  `(sampleSumPolynomial
    (fun a => sampleOracleTerm($sp,$columns,$c,$eta,$coefficients,$base,$round,U32.wrapping_sub 9#u32 $round,a))
    (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 $round)).val)

theorem fixed_round_degree (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact) (round : U32)
    (hr : round.val+(U32.wrapping_sub 9#u32 round).val=9) :
    (roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).natDegree ≤ 27 := by
  apply sampleSumPolynomial_degree _ _ 27
  intro a ha
  exact sample_oracle_term_degree sp columns c eta coefficients base round _ hr a

#print axioms fixed_round_degree
end I3
