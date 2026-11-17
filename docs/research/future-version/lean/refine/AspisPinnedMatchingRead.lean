import AspisPinnedOpeningPayloads
import AspisPinnedOpeningDigits27
import AspisPinnedOpeningDigits28
import AspisPinnedOpeningDigits29
import AspisPinnedOpeningDigits30
import AspisHonestReaderAssembly

/-! Full payload and challenge attachment to the decision's matching read. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] PinnedCircle0 PinnedCircle1 GammaSum5Low PinnedC0
  Opening0Coefficients Opening1Coefficients FinalMessageValues PinnedGamma PinnedKappa
  Opening0Point Opening1Point words

abbrev pinnedReadRows (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) := Messages.readRows D E pinnedPublic proofBytes pinnedParsed H pinnedQueries

/-- Extract the common view while all transcript data remain symbolic. -/
theorem matching_has_view (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : ∃ d, LiteralMatchingData.read rs = some d) :
    ∃ view, LiteralOpeningView.read rs = some view := by
  obtain ⟨d,hd⟩ := h
  cases hv : LiteralOpeningView.read rs with
  | none => simp only [LiteralMatchingData.read,hv,Option.bind_none] at hd; contradiction
  | some view => exact ⟨view,hv⟩

/-- Restoration preserves ordinary challenges, including their row order. -/
theorem pinned_read_rows_ordinary (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (j : Nat) (hj : j < 33) :
    LiteralChallengeRead.ordinaryAt (pinnedReadRows D E H) j =
      LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds j := by
  change LiteralChallengeRead.ordinaryAt
    ((typedRows pinnedParsed pinnedQueries (Messages.transcript D E pinnedPublic proofBytes pinnedParsed H 40)).take 33) j = _
  rw [← pinned_transcript_messages]
  have ht (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
      LiteralChallengeRead.ordinaryAt (rs.take 33) j = LiteralChallengeRead.ordinaryAt rs j := by
    simp only [LiteralChallengeRead.ordinaryAt,List.getElem?_take,ite_eq_left hj]
  rw [ht,typed_ordinary]

theorem pinned_matching_read_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    ∃ view : LiteralOpeningView.View,
      LiteralOpeningView.read (pinnedReadRows D E H) = some view ∧
      LiteralMatchingData.read (pinnedReadRows D E H) = some
        (SelectedOpeningData.data PinnedOpeningPayloads view.word
          (words pinnedParsed pinnedQueries).final view.functionals view.baseFunctional
          PinnedGamma PinnedKappa Opening0Point Opening1Point) := by
  let rs := pinnedReadRows D E H
  have read_at {A : Type} (j : Nat) (hlo : 0 < j) (hhi : j < 33) (f : Bytes → Option A)
      (a : A) (ha : f (rowBytes pinnedParsed j) = some a) :
      LiteralOpeningStages.readAt rs j f = some a :=
    Messages.readRows_readAt D E pinnedPublic proofBytes pinnedParsed H pinnedQueries
      pinned_parse_summed j hlo hhi f a ha
  have r25 := read_at 25 (by omega) (by omega) _ _ PinnedCircle0Decode
  have r26 := read_at 26 (by omega) (by omega) _ _ PinnedCircle1Decode
  have r27 := read_at 27 (by omega) (by omega) _ _ PinnedGammaDecode
  have r28 := read_at 28 (by omega) (by omega) _ _ PinnedKappaPayloadDecode
  have r29 := read_at 29 (by omega) (by omega) _ _ PinnedOpening0Decode
  have r30 := read_at 30 (by omega) (by omega) _ _ PinnedOpening1Decode
  have r31 := read_at 31 (by omega) (by omega) _ _ PinnedFinalMessageDecode
  have hs : LiteralOpeningStages.readSecond rs =
      some ⟨⟨⟨⟨PinnedCircle0,PinnedCircle1,GammaSum5Low⟩,PinnedC0⟩,Opening0Coefficients⟩,
        (AspisRefine.Pinned.reply1080,Opening1Coefficients)⟩ := by
    simp only [LiteralOpeningStages.readSecond,LiteralOpeningStages.readFirst,
      LiteralOpeningStages.readKappa,LiteralOpeningStages.readGamma,
      r25,r26,r27,r28,r29,r30]
    rfl
  obtain ⟨view,hv⟩ := matching_has_view rs
    (Messages.strict_matching_read D E pinnedPublic proofBytes pinnedParsed H
      pinnedQueries pinned_parse_summed)
  refine ⟨view,hv,?_⟩
  apply HonestReaderAssembly.matching
  · exact hv
  · exact hs
  · exact r31
  · exact (Messages.readRows_words D E pinnedPublic proofBytes pinnedParsed H pinnedQueries
      pinned_parse_summed).2.2
  · rw [pinned_read_rows_ordinary D E H 27 (by omega)]
    exact OpeningDigits27Actual D E H hrecord
  · rw [pinned_read_rows_ordinary D E H 28 (by omega)]
    exact OpeningDigits28Actual D E H hrecord
  · rw [pinned_read_rows_ordinary D E H 29 (by omega)]
    exact OpeningDigits29Actual D E H hrecord
  · rw [pinned_read_rows_ordinary D E H 30 (by omega)]
    exact OpeningDigits30Actual D E H hrecord

#print axioms matching_has_view
#print axioms pinned_read_rows_ordinary
#print axioms pinned_matching_read_of_recorded
end AspisRefine.PinnedArithmetic
