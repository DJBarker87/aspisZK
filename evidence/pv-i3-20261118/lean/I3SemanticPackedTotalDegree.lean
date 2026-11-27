import I3PublicDigestCompleteModel
import I3SemanticPackedDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def completeSemanticPolynomial (sp : DigestPublic) (high low z succ xor : Nat → Polynomial QM31Exact) :=
  semanticPackedPolynomial sp high low z succ xor (publicDigestPolynomial sp high low z)

theorem completeSemanticPolynomial_degree (sp : DigestPublic) (high low z succ xor : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) :
    (completeSemanticPolynomial sp high low z succ xor j).natDegree ≤ 26 :=
  semanticPackedPolynomial_degree sp high low z succ xor _ hh hl hz hs hx
    (publicDigestPolynomial_degree sp high low z hh hl hz) j

#print axioms completeSemanticPolynomial_degree
end I3
