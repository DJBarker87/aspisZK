import I3PoseidonGroupLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem matrixGroups_congr {F : Type*} [CommRing F] (p q : Nat → F) (n j : Nat)
    (hn : n≤4) (hj : j<16) (he : ∀ i, i<16 → p i=q i) : matrixGroups p n j=matrixGroups q n j := by
  induction n generalizing j with
  | zero => exact he j hj
  | succ n ih =>
    exact matrixGroup_congr _ _ n j (by omega) hj (by intro i hi; exact ih i (by omega) hi)

theorem external_group_loop_polynomial (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial out : Array aspis_core.field.QM31 16#usize) (hc : ∀ y ∈ initial.val, CanonQM31 y)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_loop0 initial 0#usize=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16, absQM31 out[j.val]! =(matrixGroups p 4 j.val).eval x := by
  obtain ⟨co,eo⟩ := external_group_loop_readback platform mapRow initial out hc success
  refine ⟨co,?_⟩
  intro j
  rw [eo j,matrixGroups_eval]
  exact matrixGroups_congr _ _ 4 j.val (by decide) j.isLt (by intro i hi; exact (ep i hi).symm)

#print axioms matrixGroups_congr
#print axioms external_group_loop_polynomial
end I3
