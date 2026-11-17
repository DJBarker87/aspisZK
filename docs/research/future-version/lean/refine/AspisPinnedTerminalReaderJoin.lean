import AspisPinnedTerminalChallenges
import AspisPinnedSourceRead

/-! Symbolic reader transport before substituting the pinned transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned

abbrev TerminalRows := LiteralAcceptanceTerminal.TranscriptRounds

theorem terminal_matching_rebase (rs rs' : TerminalRows)
    (i : RecordedBinaryExperimentBin.SourceInputs) (he : rs = rs')
    (hm : LiteralMatchingData.read rs = some i.data) :
    LiteralMatchingData.read rs' = some i.data := by rw [← he]; exact hm

theorem terminal_opening_rebase (rs rs' : TerminalRows)
    (v : LiteralOpeningView.View) (he : rs = rs')
    (hv : LiteralOpeningView.read rs' = some v) :
    LiteralOpeningView.read rs = some v := by rw [he]; exact hv

theorem terminal_selected_Y (rs : TerminalRows)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (payloads : SelectedOpeningData.Payloads)
    (W : Fin 29 → MatchingSupport.InitialWord AspisWideTower.WideExact)
    (V : MatchingSupport.FinalWord AspisWideTower.WideExact)
    (F : Fin 6 → MatchingSupport.Functional AspisWideTower.WideExact)
    (F0 : MatchingSupport.Functional AspisWideTower.WideExact)
    (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
    (hm : LiteralMatchingData.read rs = some i.data)
    (hd : LiteralMatchingData.read rs = some
      (SelectedOpeningData.data payloads W V F F0 gamma kappa alpha0 alpha1)) :
    i.data.Y = SelectedOpeningClaims.Y payloads.row25 payloads.row26 payloads.row27 := by
  have he := Option.some.inj (hm.symm.trans hd)
  rw [he,SelectedOpeningData.data_Y]

theorem terminal_input_public_eq (p : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : RecordedBinaryExperimentBin.SourceInputs)
    (pub : R0P.Public SemanticPublicWire.M31)
    (hi : input p q tr = some i)
    (hp : SemanticPublicWire.parsePublic tr.statement.pubBytes = some pub) : i.decoded = pub := by
  exact Option.some.inj (((input_fields p q tr i hi).1.1).symm.trans hp)

theorem pinned_terminal_rows (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) :
    typedRows pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) = pinnedReadRows D E H := by
  rw [pinned_transcript_messages]
  exact Messages.typedRows_take33 _ _ _

theorem terminal_cut_public_bytes_congr (tr tr' : RawCutTranscriptRun.ErasedPrefix)
    (he : tr = tr') :
    (AspisOneTx.take33 tr).statement.pubBytes = (AspisOneTx.take33 tr').statement.pubBytes := by
  exact congrArg (fun p => (AspisOneTx.take33 p).statement.pubBytes) he

theorem terminal_cut_public_bytes (tr : RawCutTranscriptRun.ErasedPrefix) :
    (AspisOneTx.take33 tr).statement.pubBytes = tr.statement.pubBytes := by rfl

theorem terminal_public_bytes_congr (pub pub' : LiteralTranscript.Public) (he : pub = pub') :
    pub.pubBytes = pub'.pubBytes := by exact congrArg (fun p => p.pubBytes) he

theorem pinned_terminal_public_bytes (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) :
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (pinnedTranscript D E H 40))).statement.pubBytes = publicBytes := by
  have h1 := terminal_cut_public_bytes_congr _ _ (pinned_transcript_messages D E H 40)
  have h2 := terminal_cut_public_bytes (Messages.transcript D E pinnedPublic proofBytes pinnedParsed H 40)
  have h3 := terminal_public_bytes_congr _ _
    (Messages.transcript_statement D E pinnedPublic proofBytes pinnedParsed H 40)
  have h4 : pinnedPublic.pubBytes = publicBytes := by rfl
  exact h1.trans (h2.trans (h3.trans h4))
#print axioms terminal_cut_public_bytes_congr
#print axioms terminal_cut_public_bytes
#print axioms terminal_public_bytes_congr

#print axioms terminal_matching_rebase
#print axioms terminal_opening_rebase
#print axioms terminal_selected_Y
#print axioms terminal_input_public_eq
#print axioms pinned_terminal_rows
#print axioms pinned_terminal_public_bytes
end AspisRefine.PinnedArithmetic
