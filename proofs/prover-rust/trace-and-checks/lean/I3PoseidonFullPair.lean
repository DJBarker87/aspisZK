import I3PoseidonFullRound
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem full_round_pair_polynomial (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial constants0 constants1 middle out : Array aspis_core.field.QM31 16#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y)
    (hc0 : ∀ y ∈ constants0.val, CanonQM31 y) (hc1 : ∀ y ∈ constants1.val, CanonQM31 y)
    (p c0 c1 : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (ec0 : ∀ i, i<16 → (c0 i).eval x=absQM31 constants0[i]!)
    (ec1 : ∀ i, i<16 → (c1 i).eval x=absQM31 constants1[i]!)
    (run0 : aspis_statement.state_only_poseidon.full_round initial constants0=ok middle)
    (run1 : aspis_statement.state_only_poseidon.full_round middle constants1=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(fullRoundPolynomial (fullRoundPolynomial p c0) c1 j.val).eval x := by
  obtain ⟨cm,em⟩ := full_round_polynomial platform mapRow initial constants0 middle hi hc0 p c0 x ep ec0 run0
  exact full_round_polynomial platform mapRow middle constants1 out cm hc1 (fullRoundPolynomial p c0) c1 x
    (by intro i hi; exact (em ⟨i,hi⟩).symm) ec1 run1

#print axioms full_round_pair_polynomial
end I3
