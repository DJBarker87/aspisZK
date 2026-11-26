import AspisPrivacyCertificate63_70ez
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33


/-- The exact requested publishing case, with its single named open
construction premise. No stability premise is added. -/
theorem publishing_same_cell70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (publishing_overlap_added : PublishingOverlap70 s0 store publish0) :
    PublishingCell70 s0 store publish0 := by
  exact (cellOutput_iff_publishing70 s0 store publish0).mp
    (cellOutput_of_publishing_overlap70 s0 store publish0 publishing_overlap_added)

/-- Every original guard class of the fixed inventory. The publishing
comparison remains explicitly named; terminal and nonpublishing classes are
supplied by the accepted reduction. -/
theorem cellOutputGood70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (publishing_overlap_added : PublishingOverlap70 s0 store publish0) :
    CellOutputGood68 s0 store publish0 Dc67
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) := by
  exact cellOutput_of_publishing_overlap70 s0 store publish0 publishing_overlap_added

#print axioms publishing_same_cell70
#print axioms cellOutputGood70
end PTOP.AspisPrivacyCertificate62
