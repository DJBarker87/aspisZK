import AspisPrivacyCertificate63_70b

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Equality is needed only at the listed replay coordinates, with the
publication, public anchor and nonce held fixed. No whole-reader premise. -/
theorem replayLog_dependencies70 (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc tc' tr tr' : Block33 → Nat → State)
    (transcript_added : ∀ i < 115, let c := transcriptCoordinateX i; tc c.1 c.2 = tc' c.1 c.2)
    (tree_added : ∀ c ∈ p.openings.flatMap queryCoordinates70, tr c.1 c.2 = tr' c.1 c.2)
    (precommit_added : tr .precommit 0 = tr' .precommit 0)
    (binding_added : tr .sourceBinding 1 = tr' .sourceBinding 1) :
    replayLogX x p variant pv nonce tc tr = replayLogX x p variant pv nonce tc' tr' := by
  have transcript_eq_added : transcriptAnswersX tc = transcriptAnswersX tc' := by
    apply List.map_congr_left
    intro i hi
    exact transcript_added i (List.mem_range.mp hi)
  have path_eq_added (q : QueryOpening8) (member_added : q ∈ p.openings) :
      queryPathsX x tr q = queryPathsX x tr' q := by
    have coord_added : ∀ c ∈ queryCoordinates70 q, tr c.1 c.2 = tr' c.1 c.2 := by
      intro c hc
      exact tree_added c (List.mem_flatMap.mpr ⟨q,member_added,hc⟩)
    unfold queryPathsX
    rw [pathReads_dependencies70 x tr tr' .prefixTranscript 0 q.c1
      (fun c hc => coord_added c (by simp only [queryCoordinates70,List.mem_append]; exact Or.inl (Or.inl hc))),
      pathReads_dependencies70 x tr tr' .prefixTranscript (2*2^18+6) q.c2
      (fun c hc => coord_added c (by simp only [queryCoordinates70,List.mem_append]; exact Or.inl (Or.inr hc))),
      pathReads_dependencies70 x tr tr' .opening (10+2*2^18) q.folded
      (fun c hc => coord_added c (by simp only [queryCoordinates70,List.mem_append]; exact Or.inr hc))]
  have forest_eq_added : forestReadsX x tr p = forestReadsX x tr' p := by
    unfold forestReadsX
    change (p.openings.map (queryPathsX x tr)).flatten = (p.openings.map (queryPathsX x tr')).flatten
    exact congrArg List.flatten (List.map_congr_left path_eq_added)
  simp only [replayLogX,transcriptLogX,transcript_eq_added,forest_eq_added,headReadsX,
    precommit_added,binding_added]

#print axioms replayLog_dependencies70
end PTOP.AspisPrivacyCertificate62
