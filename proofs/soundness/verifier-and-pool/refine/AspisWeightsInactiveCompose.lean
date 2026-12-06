import AspisWeightsInactiveRefine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
open scoped BigOperators
attribute [local irreducible] absE absQM31
noncomputable section

theorem weights_perm_powers
    (p : Array aspis_core.field.wide_exact.WideExact 4#usize) (a : WideExact)
    (hp : ∀ j : Fin 4, absE (arrayAt p j) = a ^ j.val) (b : Fin 4) :
    absE (weightsPermWide p b) = a ^ ((4-b.val)%4) := by
  have h := hp ⟨(arrayAt weights.PERM b).val,weights_perm_bound b⟩
  change absE (weightsPermWide p b) = a ^ (arrayAt weights.PERM b).val at h
  rw [weights_perm_index] at h
  exact h

theorem weights_mask_column_embed (v : Fin 12 → QM31Exact) (s : Fin 16) :
    algebraMap QM31Exact WideExact (AspisWeightsInactive.maskColumn v s) =
      AspisWeightsInactive.maskColumn (fun g => algebraMap QM31Exact WideExact (v g)) s := by
  unfold AspisWeightsInactive.maskColumn
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  split <;> simp

theorem weights_group_sum_embed (v : Fin 64 → QM31Exact) (g : Fin 12) :
    algebraMap QM31Exact WideExact (AspisWeightsInactive.groupSum v g) =
      AspisWeightsInactive.groupSum (fun j => algebraMap QM31Exact WideExact (v j)) g := by
  unfold AspisWeightsInactive.groupSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

/-- Algebraic specialization of the proved source contraction to powers arrays. -/
theorem weights_inactive_value_powers
    (p0 p1 : Array aspis_core.field.wide_exact.WideExact 4#usize) (a0 a1 : WideExact)
    (h0 : ∀ j : Fin 4, absE (arrayAt p0 j) = a0^j.val)
    (h1 : ∀ j : Fin 4, absE (arrayAt p1 j) = a1^j.val)
    (groups : Array aspis_core.field.QM31 12#usize) :
    weightsInactiveValue p0 p1 groups =
      AspisWeightsComponents.inactiveTensor a0 a1 (fun b a =>
        AspisWeightsInactive.maskColumn
          (fun g => algebraMap QM31Exact WideExact (absQM31 (arrayAt groups g)))
          ⟨4*b.val+a.val,by omega⟩) := by
  unfold weightsInactiveValue weightsInactiveRow AspisWeightsComponents.inactiveTensor
  rw [pow_two]
  apply congrArg (fun x : WideExact => AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter * x)
  apply Finset.sum_congr rfl
  intro b _
  rw [weights_perm_powers p1 a1 h1]
  apply congrArg (fun x : WideExact => a1 ^ ((4-b.val)%4) * x)
  apply Finset.sum_congr rfl
  intro a _
  rw [weights_perm_powers p0 a0 h0,weights_mask_column_embed]

/-- Source powers, source groups and source inactive_tensor compose to the unchanged
model groupedInactiveTensor; no powers/group/output correspondence is assumed. -/
theorem weights_inactive_component_refines
    (a0 a1 : aspis_core.field.wide_exact.WideExact) (h0 : CanonE a0) (h1 : CanonE a1)
    (eq : Array aspis_core.field.QM31 64#usize) (he : ∀ j, CanonQM31 (arrayAt eq j)) :
    ∃ z, (do
        let p0 ← weights.powers 4#usize a0
        let p1 ← weights.powers 4#usize a1
        let groups ← weights.inactive_groups eq
        weights.Weights.inactive_tensor p0 p1 groups) = .ok (.Ok z) ∧
      CanonE z ∧ absE z = AspisWeightsInactive.groupedInactiveTensor (absE a0) (absE a1)
        (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j))) := by
  obtain ⟨p0,hp0,cp0⟩ := powers_refines 4#usize (by scalar_tac) a0 h0
  obtain ⟨p1,hp1,cp1⟩ := powers_refines 4#usize (by scalar_tac) a1 h1
  obtain ⟨groups,hgroups,cgroups,egroups⟩ := weights_inactive_groups_refines eq he
  obtain ⟨z,hz,cz,ez⟩ := weights_inactive_tensor_refines p0 p1
    (fun j => (cp0 j).1) (fun j => (cp1 j).1) groups cgroups
  refine ⟨z,?_,cz,?_⟩
  · simp [Bind.bind,hp0,hp1,hgroups,hz]
  · rw [ez,weights_inactive_value_powers p0 p1 (absE a0) (absE a1)
      (fun j => (cp0 j).2) (fun j => (cp1 j).2)]
    have heq : (fun g : Fin 12 => algebraMap QM31Exact WideExact (absQM31 (arrayAt groups g))) =
        AspisWeightsInactive.groupSum (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j))) := by
      funext g
      rw [egroups,weights_group_sum_embed]
    unfold AspisWeightsInactive.groupedInactiveTensor
    rw [heq]

#print axioms weights_perm_powers
#print axioms weights_mask_column_embed
#print axioms weights_group_sum_embed
#print axioms weights_inactive_value_powers
#print axioms weights_inactive_component_refines
end
end AspisRefine
