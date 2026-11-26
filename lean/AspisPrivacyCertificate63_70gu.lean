import AspisPrivacyCertificate63_70gt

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

/-- Every semantic phase-zero slot has its exact native block and site.
Only the finite site decoder is evaluated. -/
theorem semantic_absorb_coordinate_site70 (r : Nat) (bound_added : r < 27) :
    ValidOrdinal68 (transcriptCoordinateX (1+3*r)).1 (transcriptCoordinateX (1+3*r)).2 ∧
    site33 (transcriptCoordinateX (1+3*r)).1 (transcriptCoordinateX (1+3*r)).2 = .semantic r 0 := by
  have nz : 1+3*r ≠ 0 := by omega
  have le : 1+3*r ≤ 81 := by omega
  have div : (1+3*r-1)/3 = r := by omega
  have mod : (1+3*r-1)%3 = 0 := by omega
  simp only [transcriptCoordinateX,if_neg nz,if_pos le,div,mod]
  by_cases small : r < 15
  · rw [if_pos small]
    simp only [Prod.fst,Prod.snd,ValidOrdinal68,site33]
    unfold posPrefix40
    by_cases early : r < 2
    · rw [if_pos early]
      norm_num only [A40]
      constructor
      · omega
      · unfold prefixSite33
        split_ifs <;> simp_all <;> omega
    · rw [if_neg early]
      norm_num only [B40]
      constructor
      · omega
      · unfold prefixSite33
        split_ifs <;> simp_all <;> omega
  · rw [if_neg small]
    simp only [Prod.fst,Prod.snd,ValidOrdinal68,site33]
    constructor
    · trivial
    · congr 1 <;> omega

/-- The actual semantic consumer's site identifies the original replay
coordinate. Native ordinal validity rules out unexecuted prefix tails. -/
theorem semantic_absorb_site_coordinate70 (b : Block33) (n r : Nat)
    (valid_added : ValidOrdinal68 b n) (bound_added : r < 27)
    (site_added : site33 b n = .semantic r 0) :
    (b,n) = transcriptCoordinateX (1+3*r) := by
  have coord := semantic_absorb_coordinate_site70 r bound_added
  rcases site_key68 b (transcriptCoordinateX (1+3*r)).1 n (transcriptCoordinateX (1+3*r)).2
      valid_added coord.1 (site_added.trans coord.2.symm) with same_added | binding_added
  · exact Prod.ext same_added.1 same_added.2
  · rw [site_added] at binding_added
    cases binding_added

#print axioms semantic_absorb_coordinate_site70
#print axioms semantic_absorb_site_coordinate70
end PTOP.AspisPrivacyCertificate62
