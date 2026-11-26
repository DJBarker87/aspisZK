import AspisPrivacyCertificate63_70ey
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- A native publishing comparison on overlapping original cylinders.
This is the remaining output construction proposition, not an adopted row. -/
def PublishingOverlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ k p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k p →
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2

/-- Pairwise publishing comparison suffices for the exact canonical cell.
ADDED publishing_overlap_added is still open; no stable_added is needed. -/
theorem cellOutput_of_publishing_overlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (publishing_overlap_added : PublishingOverlap70 s0 store publish0) :
    CellOutputGood68 s0 store publish0 Dc67
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) := by
  intro x u v left_good_added right_good_added class_added cell_added
  let domain := fun w => Good65 s0 store publish0 Dc67 x w ∧ classMap62 s0 store x w = classMap62 s0 store x u
  apply extension_cell_output70 domain (commonInventory69 s0 store publish0 x)
    (fun w => (sim62 s0 store publish0 (sharedHash62 s0 store x) w).2) _ u v
    ⟨left_good_added,rfl⟩ ⟨right_good_added,class_added.symm⟩ cell_added
  intro a b left_added right_added overlap_added
  have same_class_added := left_added.2.trans right_added.2.symm
  by_cases branch_added : ∃ k p, (eval (nativeLabelHash36s (nativeHash68 s0 store x a))
      (guarded33 (withCoins50 s0 (jointCoins62 a)) store)).2.outcome = .published k p
  · obtain ⟨k,p,published_added⟩ := branch_added
    exact publishing_overlap_added x a b left_added.1 right_added.1 same_class_added overlap_added k p published_added
  · apply nonpublished_output_same_class69 s0 store publish0 x a b same_class_added
    intro k p published_added
    rw [labelled_guarded_native36s] at published_added
    exact branch_added ⟨k,p,published_added⟩

#print axioms cellOutput_of_publishing_overlap70
end PTOP.AspisPrivacyCertificate62
