import AspisPrivacyCertificate63_70fc
import AspisPrivacyCertificate63_70et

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

/-- Every one of the 42 remaining literal transcript coordinates is
an original start or advance site. Only the bounded coordinate map is reduced. -/
theorem remaining_transcript_site70 (i : Nat) (member_added : i ∈ remainingTranscriptIndices70) :
    StartAdvanceSite70 (site33 (transcriptCoordinateX i).1 (transcriptCoordinateX i).2) := by
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at member_added
  simp only [or_assoc] at member_added
  rcases member_added with rfl | rfl | ⟨r,bound_added,rfl⟩ | rfl | rfl | rfl | rfl | ⟨j,bound_added,rfl⟩ | rfl
  · norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,StartAdvanceSite70]
  · interval_cases r <;> norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]
  · interval_cases j <;> norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]
  · norm_num [transcriptCoordinateX,site33,openingSite33,B40,StartAdvanceSite70]

#print axioms remaining_transcript_site70
end PTOP.AspisPrivacyCertificate62
