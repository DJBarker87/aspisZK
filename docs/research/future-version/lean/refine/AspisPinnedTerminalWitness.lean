import AspisPinnedTerminalReaderJoin
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] words proofBytes PinnedY AspisR33.transcriptR33

theorem pinned_terminal_witness_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ (i : RecordedBinaryExperimentBin.SourceInputs) (view : LiteralOpeningView.View),
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      LiteralOpeningView.read (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) = some view ∧
      LiteralOpeningView.read (pinnedReadRows D E H) = some view ∧
      i.decoded = pinnedDecodedPublic ∧ i.data.Y = PinnedY := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he := pinned_terminal_rows D E H
  have hm' := terminal_matching_rebase _ _ i he hm
  have hy := terminal_selected_Y (pinnedReadRows D E H) i PinnedOpeningPayloads
    view.word (words pinnedParsed pinnedQueries).final view.functionals view.baseFunctional
    PinnedGamma PinnedKappa Opening0Point Opening1Point hm' hd
  have hp : SemanticPublicWire.parsePublic (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))).statement.pubBytes =
      some pinnedDecodedPublic := by
    rw [pinned_terminal_public_bytes D E H]
    exact pinned_public_parse
  exact ⟨i,view,hq,hi,terminal_opening_rebase _ _ view he hv,hv,
    terminal_input_public_eq _ _ _ i _ hi hp,hy.trans PinnedYFromPayloads⟩
#print axioms pinned_terminal_witness_of_recorded
end AspisRefine.PinnedArithmetic
