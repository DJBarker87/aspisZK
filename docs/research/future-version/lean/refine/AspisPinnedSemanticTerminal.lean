import AspisPinnedTerminalOuter
import AspisPinnedTerminalChallenges

/-! The semantic-terminal equality at the actual common opening view.
RecordedAgreement is the sole condition on the recorded experiment. This
is a model-reader certificate, not an emitted-verifier acceptance theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
  PinnedY TerminalChallenges AspisR33.transcriptR33 words

/-- Transport the separately certified challenges and Y to the unchanged
model terminal. Both premises are discharged by the actual readers below. -/
theorem terminal_common_value (view : LiteralOpeningView.View)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (hch : ∀ j : Fin 25, (view.semantic.map Prod.snd).getD j.val 0 = TerminalChallenges j)
    (hy : data.Y = PinnedY) :
    R3SemanticRemainingJoins.terminal pinnedDecodedPublic view data = pinnedSemanticLastValue := by
  have hpre : (fun j : Fin 14 => (view.semantic.map Prod.snd).getD j.val 0) =
      (fun j => TerminalChallenges ⟨j.val,by omega⟩) := by
    funext j
    exact hch ⟨j.val,by omega⟩
  have halpha : (fun j : Fin 10 => (view.semantic.map Prod.snd).getD (15+j.val) 0) =
      (fun j => TerminalChallenges ⟨15+j.val,by omega⟩) := by
    funext j
    exact hch ⟨15+j.val,by omega⟩
  unfold R3SemanticRemainingJoins.terminal
  rw [hch ⟨0,by omega⟩,hch ⟨1,by omega⟩,hch ⟨2,by omega⟩,
    hch ⟨13,by omega⟩,hch ⟨14,by omega⟩,hpre,halpha,hy]
  change terminalArithmetic = pinnedSemanticLastValue
  simpa only [pinnedSemanticLastValue] using TerminalOuter

/-- The terminal is evaluated at the common view and Y returned by the
actual first-33 transcript readers, under finite recorded agreement only. -/
theorem pinned_semantic_terminal_of_recorded
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ (i : RecordedBinaryExperimentBin.SourceInputs) (view : LiteralOpeningView.View),
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      LiteralOpeningView.read (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) = some view ∧
      R3SemanticRemainingJoins.terminal i.decoded view i.data = pinnedSemanticLastValue := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he : typedRows pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) = pinnedReadRows D E H := by
    rw [pinned_transcript_messages]
    exact Messages.typedRows_take33 _ _ _
  have hp := (input_fields pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) i hi).1.1
  change SemanticPublicWire.parsePublic (pinnedTranscript D E H 40).statement.pubBytes = some i.decoded at hp
  rw [AspisR33.transcript_statement] at hp
  change SemanticPublicWire.parsePublic publicBytes = some i.decoded at hp
  have hdecoded : i.decoded = pinnedDecodedPublic :=
    Option.some.inj (hp.symm.trans pinned_public_parse)
  rw [he,hd] at hm
  have same := (Option.some.inj hm).symm
  have hy : i.data.Y = PinnedY := by
    rw [same,SelectedOpeningData.data_Y]
    exact PinnedYFromPayloads
  refine ⟨i,view,hq,hi,?_,?_⟩
  · rw [he]
    exact hv
  · rw [hdecoded]
    exact terminal_common_value view i.data
      (terminal_common_challenges_of_recorded D E H hrecord view hv) hy

#print axioms terminal_common_value
#print axioms pinned_semantic_terminal_of_recorded
end AspisRefine.PinnedArithmetic
