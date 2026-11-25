import I3InternalDotPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem interpolated_internal_pair_polynomial (platform : I1.PlatformWord64)
    (maps : StdArrayMapInternal19) (input localSelectors out : SixteenQ)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cl : ∀ q ∈ localSelectors.val, CanonQM31 q)
    (p low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i < 16 → (p i).eval x=absQM31 input[i]!)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 localSelectors[i]!)
    (success : aspis_statement.state_only_poseidon.interpolated_internal_pair input localSelectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =
        (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
          (internalConstantPolynomial low 1) j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.interpolated_internal_pair at success
  obtain ⟨weights,hw,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨evens,he,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨odds,ho,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  obtain ⟨even,hde,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨odd,hdo,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨ce,ee⟩ := internal_dot_polynomial platform localSelectors weights evens even cl 0 (by decide)
    (maps.1 localSelectors weights hw) (by simpa only [Nat.add_zero] using maps.2.1 evens he) low x el hde
  obtain ⟨co,eo⟩ := internal_dot_polynomial platform localSelectors weights odds odd cl 1 (by decide)
    (maps.1 localSelectors weights hw) (maps.2.2 odds ho) low x el hdo
  exact internal_round_pair_polynomial platform input middle out even odd ci ce co p
    (internalConstantPolynomial low 0) (internalConstantPolynomial low 1) x ep ee.symm eo.symm hm success

#print axioms interpolated_internal_pair_polynomial
end I3
