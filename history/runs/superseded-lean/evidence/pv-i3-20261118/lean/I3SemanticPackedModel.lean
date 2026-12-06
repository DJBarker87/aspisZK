import I3SemanticFourPrefixReadback
import I3SemanticFourPrefixDegree
import I3SemanticScalarCalls
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def semanticPackedPolynomial
    (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial (preweightedPolynomial (semanticFourPrefixPolynomial sp.variant high low z succ xor) digest 84 8)
    (semanticScalarPolynomial sp high low z) 92 2

#print axioms semanticPackedPolynomial
end I3
