import AspisPrivacyCertificate63_70gl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

open PTOP.ComposeReplayX PTOP.ComposeChallenge40P

/-- Only the small site decoder is evaluated here; no execution or
recurrence is unfolded. -/
theorem semantic_zero_site_coordinate70 (b : Block33) (n : Nat)
    (site_added : site33 b n = .semantic 0 0) : (b,n) = transcriptCoordinateX 1 := by
  have coord : transcriptCoordinateX 1 = (.prefixTranscript,2*2^18) := by
    norm_num [transcriptCoordinateX,posPrefix40,A40]
  rw [coord]
  cases b <;> simp only [site33,prefixSite33,openingSite33,treeSite33,saltSite33] at site_added
  all_goals try split_ifs at site_added
  all_goals simp_all
  all_goals omega

/-- Opening row27 phase zero has its unique original opening ordinal. -/
theorem opening_zero_site_coordinate70 (b : Block33) (n : Nat)
    (site_added : site33 b n = .opening 27 0) : (b,n) = transcriptCoordinateX 83 := by
  have coord : transcriptCoordinateX 83 = (.opening,1) := by
    norm_num [transcriptCoordinateX,posPrefix40,A40,B40]
  rw [coord]
  cases b <;> simp only [site33,prefixSite33,openingSite33,treeSite33,saltSite33] at site_added
  all_goals try split_ifs at site_added
  all_goals simp_all
  all_goals omega

#print axioms semantic_zero_site_coordinate70
#print axioms opening_zero_site_coordinate70
end PTOP.AspisPrivacyCertificate62
