import I3PoseidonExternal
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem poseidonMix_degree (p : Nat → Polynomial QM31Exact) (j d : Nat)
    (hj : j<16) (hp : ∀ i, i<16 → (p i).natDegree≤d) : (poseidonMix p j).natDegree≤d := by
  have add_bound : ∀ a b : Polynomial QM31Exact, a.natDegree≤d → b.natDegree≤d → (a+b).natDegree≤d := by
    intro a b ha hb
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)
  exact add_bound _ _ (add_bound _ _ (add_bound _ _ (add_bound _ _ (hp j hj) (hp _ (by omega)))
    (hp _ (by omega))) (hp _ (by omega))) (hp _ (by omega))

theorem poseidonExternal_degree (p : Nat → Polynomial QM31Exact) (j d : Nat)
    (hj : j<16) (hp : ∀ i, i<16 → (p i).natDegree≤d) : (poseidonExternal p j).natDegree≤d :=
  poseidonMix_degree _ j d hj (by intro i hi; exact matrixGroups_degree p 4 i d (by decide) hi hp)

theorem poseidonMix_eval (p : Nat → Polynomial QM31Exact) (j : Nat) (x : QM31Exact) :
    (poseidonMix p j).eval x=poseidonMix (fun i => (p i).eval x) j := by
  simp only [poseidonMix,Polynomial.eval_add]

theorem poseidonExternal_eval (p : Nat → Polynomial QM31Exact) (j : Nat) (x : QM31Exact) :
    (poseidonExternal p j).eval x=poseidonExternal (fun i => (p i).eval x) j := by
  unfold poseidonExternal
  rw [poseidonMix_eval]
  have he : (fun i => (matrixGroups p 4 i).eval x)=matrixGroups (fun i => (p i).eval x) 4 := by
    funext i
    exact matrixGroups_eval p 4 i x
  rw [he]

theorem external_linear_lazy_polynomial (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial out : Array aspis_core.field.QM31 16#usize) (hc : ∀ y ∈ initial.val, CanonQM31 y)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy initial=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16, absQM31 out[j.val]! =(poseidonExternal p j.val).eval x := by
  obtain ⟨co,eo⟩ := external_linear_lazy_readback platform mapRow initial out hc success
  refine ⟨co,?_⟩
  intro j
  rw [eo j,poseidonExternal_eval]
  apply poseidonMix_congr _ _ j.val j.isLt
  intro i hi
  exact matrixGroups_congr _ _ 4 i (by decide) hi (by intro k hk; exact (ep k hk).symm)

#print axioms poseidonMix_degree
#print axioms poseidonExternal_degree
#print axioms poseidonExternal_eval
#print axioms external_linear_lazy_polynomial
end I3
