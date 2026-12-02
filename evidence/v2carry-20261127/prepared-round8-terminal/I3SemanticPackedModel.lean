import I3SemanticFourPrefixReadback
import I3SemanticFourPrefixDegree
import I3SemanticScalarCalls
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def semanticPackedPolynomial
    (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial (preweightedPolynomial (semanticFourPrefixPolynomial (C (baseToQ (absM31 sp.fee_amount))) sp.variant high low z succ xor) digest 84 8)
    (semanticScalarPolynomial sp high low z) 92 2

#print axioms semanticPackedPolynomial
end I3
