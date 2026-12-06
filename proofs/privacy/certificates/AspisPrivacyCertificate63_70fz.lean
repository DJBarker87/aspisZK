import AspisPrivacyCertificate63_70fw
import AspisPrivacyCertificate63_70eq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33


/-- Every remaining transcript answer has its literal original carried
read, with a whole source kind. This reduces only small list constructors. -/
theorem remaining_replay_whole_answer70 (x : AspisRR.Public) (g : GamePublication) (t : Nat)
    (slot_added : t ∈ remainingTranscriptIndices70) :
    ∃ e ∈ transcriptReads10 x g, e.2 = g.answer10 t ∧
      ∃ kind, StartAdvanceKind70 kind ∧ Shape35 x.pubBytes.length kind e.1 := by
  have semantic_added (r : Nat) (bound : r < 27) :
      ∃ e ∈ transcriptReads10 x g, e.2 = g.answer10 (3+3*r) ∧
        ∃ kind, StartAdvanceKind70 kind ∧ Shape35 x.pubBytes.length kind e.1 := by
    exact ⟨_,(semantic_phases_replay70 x g r bound).2,rfl,.advance,Or.inr (Or.inr rfl),advance_shape35 _ _⟩
  have opening_added (j : Nat) (bound : j < 4) :
      ∃ e ∈ transcriptReads10 x g, e.2 = g.answer10 (85+3*j) ∧
        ∃ kind, StartAdvanceKind70 kind ∧ Shape35 x.pubBytes.length kind e.1 := by
    exact ⟨_,(opening_phases_replay70 x g j bound).2,rfl,.advance,Or.inr (Or.inr rfl),advance_shape35 _ _⟩
  have scanner_added (j : Nat) (bound : j < 8) :
      ∃ e ∈ transcriptReads10 x g, e.2 = g.answer10 (97+2*j) ∧
        ∃ kind, StartAdvanceKind70 kind ∧ Shape35 x.pubBytes.length kind e.1 := by
    refine ⟨(advanceInput (g.answer10 (95+2*j)),g.answer10 (97+2*j)),?_,rfl,
      .advance,Or.inr (Or.inr rfl),advance_shape35 _ _⟩
    have pair_added : scannerPair10 g j ∈ (scanner10 g).pairs :=
      List.mem_map.mpr ⟨j,List.mem_range.mpr bound,rfl⟩
    have inner_added : (advanceInput (g.answer10 (95+2*j)),g.answer10 (97+2*j)) ∈ (scanner10 g).reads := by
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨_,pair_added,List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [transcriptReads10,List.mem_append]
    tauto
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range,or_assoc] at slot_added
  rcases slot_added with rfl | rfl | ⟨r,bound,rfl⟩ | rfl | rfl | rfl | rfl | ⟨j,bound,rfl⟩ | rfl
  · refine ⟨(AspisRR.Repaired.frameAddress x (.start g.pub.roots.1),g.answer10 0),?_,rfl,
      .semanticStart,Or.inl rfl,semantic_start_shape35 x _⟩
    simp only [transcriptReads10,List.mem_append,List.mem_singleton]
    tauto
  · refine ⟨((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82),?_,rfl,
      .openingStart,Or.inr (Or.inl rfl),opening_start_shape35 _ _ _⟩
    simp only [transcriptReads10,List.mem_append,List.mem_singleton]
    tauto
  · exact semantic_added r bound
  · exact opening_added 0 (by omega)
  · exact opening_added 1 (by omega)
  · exact opening_added 2 (by omega)
  · exact opening_added 3 (by omega)
  · exact scanner_added j bound
  · exact ⟨_,(rho_phases_replay70 x g).2,rfl,.advance,Or.inr (Or.inr rfl),advance_shape35 _ _⟩

#print axioms remaining_replay_whole_answer70
end PTOP.AspisPrivacyCertificate62
