import I3PoseidonMixLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def poseidonExternal {F : Type*} [CommRing F] (p : Nat → F) (j : Nat) : F :=
  poseidonMix (matrixGroups p 4) j

theorem poseidonMix_congr {F : Type*} [CommRing F] (p q : Nat → F) (j : Nat) (hj : j<16)
    (he : ∀ i, i<16 → p i=q i) : poseidonMix p j=poseidonMix q j := by
  unfold poseidonMix
  rw [he j hj,he (j%4) (by omega),he (4+j%4) (by omega),he (8+j%4) (by omega),he (12+j%4) (by omega)]

theorem external_linear_lazy_readback (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial out : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ y ∈ initial.val, CanonQM31 y)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy initial=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =poseidonExternal (fun i => absQM31 initial[i]!) j.val := by
  unfold aspis_statement.state_only_poseidon.external_linear_lazy at success
  obtain ⟨middle,hgroups,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sums,hsums,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cm,em⟩ := external_group_loop_readback platform mapRow initial middle hc hgroups
  have es := poseidon_sum_table_readback platform middle sums hsums
  obtain ⟨co,eo⟩ := poseidon_mix_loop_readback platform middle out sums cm es success
  refine ⟨co,?_⟩
  intro j
  rw [eo j]
  exact poseidonMix_congr _ _ j.val j.isLt (by intro i hi; exact em ⟨i,hi⟩)

#print axioms poseidonMix_congr
#print axioms external_linear_lazy_readback
end I3
