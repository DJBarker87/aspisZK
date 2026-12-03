import AspisRRSalt25Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt26

/-- A save drawn from any finite sequence of stages belongs to one of its
stages. The classifier is independent of the number and size of stages. -/
theorem stage_inventory {Stage Event Witness : Type} (stages : List Stage)
    (events : Stage → List Event) (property : Stage → Event → Witness → Prop)
    (classify : ∀ s e, e ∈ events s → ∃ w, property s e w)
    (e : Event) (member : e ∈ stages.flatMap events) :
    ∃ s, s ∈ stages ∧ ∃ w, property s e w := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp member
  exact ⟨s, hs, classify s e he⟩

#print axioms stage_inventory
end AspisRR.RoundSalt26
end
