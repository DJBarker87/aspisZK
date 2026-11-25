import I3InternalRoundReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem internal_round_pair_degree (p : Nat → Polynomial QM31Exact) (c0 c1 : Polynomial QM31Exact)
    (i : Nat) (hi : i<16) (hp : ∀ j, j<16 → (p j).natDegree≤1)
    (hc0 : c0.natDegree≤1) (hc1 : c1.natDegree≤1) :
    (internalRoundPolynomial (internalRoundPolynomial p c0) c1 i).natDegree≤25 := by
  apply internalRoundPolynomial_degree _ _ i 5 hi
  · exact fun j hj => internalRoundPolynomial_degree p c0 j 1 hj hp hc0
  · exact hc1.trans (by decide)

theorem internal_round_pair_polynomial (platform : I1.PlatformWord64)
    (state middle out : Array aspis_core.field.QM31 16#usize) (c0 c1 : aspis_core.field.QM31)
    (ci : ∀ q ∈ state.val, CanonQM31 q) (cc0 : CanonQM31 c0) (cc1 : CanonQM31 c1)
    (p : Nat → Polynomial QM31Exact) (pc0 pc1 : Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 state[i]!)
    (ec0 : pc0.eval x=absQM31 c0) (ec1 : pc1.eval x=absQM31 c1)
    (first : aspis_statement.state_only_poseidon.internal_round state c0=ok middle)
    (second : aspis_statement.state_only_poseidon.internal_round middle c1=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(internalRoundPolynomial (internalRoundPolynomial p pc0) pc1 j.val).eval x := by
  obtain ⟨cm,em⟩ := internal_round_polynomial platform state middle c0 ci cc0 p pc0 x ep ec0 first
  exact internal_round_polynomial platform middle out c1 cm cc1 (internalRoundPolynomial p pc0) pc1 x
    (fun i hi => (em ⟨i,hi⟩).symm) ec1 second

#print axioms internal_round_pair_degree
#print axioms internal_round_pair_polynomial
end I3
