import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70g

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The remaining publishing case, at exactly two Good same-class endpoints
of one canonical extension cell for the fixed common inventory. This is an
open proposition, not a new row or a claimed supplier. -/
def PublishingCell70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v →
    ∀ k p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k p →
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2

/-- Exact reduction of the requested all-class output statement to its
publishing case. The nonpublishing supplier is applied internally; there
is no stability hypothesis and no new output theorem asserted outright. -/
theorem cellOutput_iff_publishing70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) :
    CellOutputGood68 s0 store publish0 Dc67
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) ↔
    PublishingCell70 s0 store publish0 := by
  constructor
  · intro output_added x u v gu gv class_added cell_added k p published_added
    exact output_added x u v gu gv class_added cell_added
  · intro publishing_added x u v gu gv class_added cell_added
    by_cases branch_added : ∃ k p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k p
    · obtain ⟨k,p,published_added⟩ := branch_added
      exact publishing_added x u v gu gv class_added cell_added k p published_added
    · apply nonpublished_output_same_class69 s0 store publish0 x u v class_added
      intro k p published_added
      rw [labelled_guarded_native36s] at published_added
      exact branch_added ⟨k,p,published_added⟩

#print axioms cellOutput_iff_publishing70
end PTOP.AspisPrivacyCertificate62
