import AspisPrivacyCertificate63_70eo
import AspisPrivacyCertificate63_70em

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- All 32 literal absorb transcript coordinates have original phase-zero
sites. This finite coordinate calculation evaluates no oracle/tree recurrence. -/
theorem absorb_coordinate_site70 (i : Nat) (slot_added : AbsorbSlot70 i) :
    AbsorbSite70 (site33 (transcriptCoordinateX i).1 (transcriptCoordinateX i).2) := by
  rcases slot_added with ⟨r,bound_added,rfl⟩ | ⟨j,bound_added,rfl⟩ | rfl | rfl
  · interval_cases r <;> norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,AbsorbSite70]
  · interval_cases j <;> norm_num [transcriptCoordinateX,site33,openingSite33,B40,AbsorbSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,AbsorbSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,AbsorbSite70]

/-- The literal transcript answer list reads its exact original coordinate. -/
theorem transcript_answer_coordinate70 (pub : Publication) (tc : Block33 → Nat → State) (i : Nat)
    (bound_added : i < 115) :
    (GamePublication.mk pub (transcriptAnswersX tc)).answer10 i =
      tc (transcriptCoordinateX i).1 (transcriptCoordinateX i).2 := by
  exact transcript_answer_coordinateX pub tc i bound_added

#print axioms absorb_coordinate_site70
#print axioms transcript_answer_coordinate70
end PTOP.AspisPrivacyCertificate62
