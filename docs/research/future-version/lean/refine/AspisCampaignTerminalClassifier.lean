import AspisCampaignTerminalCodecs

/-! Round 6: current-message exclusions in the existing classifier. No
accepted event, decoder, or work metric is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

def MerkleMessage (m : LiteralTranscript.Message) : Prop :=
  ∃ bytes, LiteralTranscript.erase m = .payload bytes ∧ MerklePayloadLength bytes.val.length

theorem semantic_parseMessage_none (eK : AspisV8R15.ExactTowerBase.QM31Exact →+*
    AspisWideTower.WideExact) (row : Fin 25) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) : LiteralSemanticPrefix.parseMessage eK row m = none := by
  obtain ⟨bytes,he,hl⟩ := h
  cases m with
  | initial root word => cases he
  | payload b =>
    have hb : b = bytes := by simpa only [LiteralTranscript.erase,
      TranscriptView.Message.payload.injEq] using he
    subst b
    simp [LiteralSemanticPrefix.parseMessage, semantic_decode_none row bytes.val hl]
  | c2 b word =>
    have hb : b = bytes := by simpa only [LiteralTranscript.erase,
      TranscriptView.Message.payload.injEq] using he
    subst b
    simp [LiteralSemanticPrefix.parseMessage, semantic_decode_none row bytes.val hl]
  | second b word => simp [LiteralSemanticPrefix.parseMessage]

theorem semantic_view_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) : LiteralSemanticView.read P m = none := by
  unfold LiteralSemanticView.read
  split
  · apply Option.bind_eq_none_iff.mpr
    intro pub hp
    apply Option.bind_eq_none_iff.mpr
    intro c1 hc
    split
    · rfl
    · simp only [semantic_parseMessage_none _ _ m h, Option.bind_none]
  · rfl

theorem readAt_current_none {A : Type} (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (bytes : SelectedTranscriptParams.Message)
    (he : LiteralTranscript.erase m = .payload bytes)
    (decoder : Bytes → Option A) (hd : decoder bytes.val = none) :
    LiteralOpeningStages.readAt (LiteralOpeningEvents.withMessage P m) P.round decoder = none := by
  have hg : (LiteralOpeningEvents.withMessage P m)[P.round]? =
      some (m,(TranscriptView.Value.ordinary 0,0)) := by
    simp [LiteralOpeningEvents.withMessage, FS.Prefix.round]
  simp [LiteralOpeningStages.readAt, hg, he, hd]

theorem readAt_opening_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (row : OpeningRecordCodec.Row) :
    LiteralOpeningStages.readAt (LiteralOpeningEvents.withMessage P m) P.round
      (OpeningRecordCodec.decode row) = none := by
  obtain ⟨bytes, he, hl⟩ := h
  exact readAt_current_none P m bytes he _ (opening_decode_none row bytes.val hl)

theorem opening_gamma_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (hr : P.round = 27) : LiteralOpeningEvents.readGamma P m = none := by
  have hn := readAt_opening_none P m h .gamma
  rw [hr] at hn
  simp [LiteralOpeningEvents.readGamma, LiteralOpeningStages.readGamma, hn]

theorem opening_kappa_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (hr : P.round = 28) : LiteralOpeningEvents.readKappa P m = none := by
  have hn := readAt_opening_none P m h .kappa
  rw [hr] at hn
  simp [LiteralOpeningEvents.readKappa, LiteralOpeningStages.readKappa, hn]

theorem opening_first_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (hr : P.round = 29) : LiteralOpeningEvents.readFirst P m = none := by
  have hn := readAt_opening_none P m h .first
  rw [hr] at hn
  simp [LiteralOpeningEvents.readFirst, LiteralOpeningStages.readFirst, hn]

theorem opening_second_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (hr : P.round = 30) : LiteralOpeningEvents.readSecond P m = none := by
  have hn := readAt_opening_none P m h .second
  rw [hr] at hn
  simp [LiteralOpeningEvents.readSecond, LiteralOpeningStages.readSecond, hn]

theorem matching_query_none (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (hr : P.round = 31) : LiteralMatchingData.atQuery P m = none := by
  have hn := readAt_opening_none P m h .final
  rw [hr] at hn
  simp [LiteralMatchingData.atQuery, LiteralMatchingData.read, hn]

theorem merkle_pair_none (m : LiteralTranscript.Message) (h : MerkleMessage m) :
    AspisOneTx.decodePairS m = none := by
  obtain ⟨bytes, he, hl⟩ := h
  have hn : bytes.val.length ≠ 68 := by rcases hl with h | h | h <;> omega
  simp [AspisOneTx.decodePairS, he, AspisRows40.Protocol.payloadOf, hn]

/-- Malformed current payloads leave precisely three possible nonzero row
classes in the classifier. This is a necessary support condition, not an
existence or attainability theorem for each class. -/
theorem classifier_support (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) (c : LiteralTranscript.Challenge)
    (hb : AspisAcceptance.bad AspisOneTx.decodePairS P m c) :
    P.round = 25 ∨ P.round = 26 ∨ P.round = 32 := by
  by_cases hs : P.round < 25
  · rw [AspisAcceptance.bad_lt32 P m c (by omega)] at hb
    cases c with
    | mk value state => cases value <;> simp [LiteralClassifier.bad, hs, LiteralSemanticDensity.event,
      LiteralSemanticView.bad, semantic_view_none P m h] at hb
  · by_cases he : P.round < 32
    · rw [AspisAcceptance.bad_lt32 P m c he] at hb
      have hh : P.round = 25 ∨ P.round = 26 ∨ P.round = 27 ∨ P.round = 28 ∨
          P.round = 29 ∨ P.round = 30 ∨ P.round = 31 := by omega
      rcases hh with hh | hh | hh | hh | hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · cases c with
        | mk value state => cases value <;> simp [LiteralClassifier.bad, hs, hh, LiteralOrdinaryDensity.event,
          LiteralOpeningEvents.gammaBad, opening_gamma_none P m h hh] at hb
      · cases c with
        | mk value state => cases value <;> simp [LiteralClassifier.bad, hs, hh, LiteralOrdinaryDensity.event,
          LiteralOpeningEvents.kappaBad, opening_kappa_none P m h hh] at hb
      · cases c with
        | mk value state => cases value <;> simp [LiteralClassifier.bad, hs, hh, LiteralOrdinaryDensity.event,
          LiteralOpeningEvents.firstBad, opening_first_none P m h hh] at hb
      · cases c with
        | mk value state => cases value <;> simp [LiteralClassifier.bad, hs, hh, LiteralOrdinaryDensity.event,
          LiteralOpeningEvents.secondBad, opening_second_none P m h hh] at hb
      · have hq := matching_query_none P m h hh
        unfold LiteralClassifier.bad at hb
        simp only [hs, ite_false, hh] at hb
        unfold LiteralQueryDensity.bad LiteralQueryDensity.selectedSet at hb
        rw [hq] at hb
        cases c with
        | mk value state => cases value <;>
            simp [UnifiedQueryDensity.queryBad, hh, FS.Prefix.round] at hb
    · by_cases h32 : P.round = 32
      · exact Or.inr (Or.inr h32)
      · rw [AspisAcceptance.bad_ge33 P m c (by omega)] at hb
        unfold AspisAcceptance.finalBad AspisAcceptance.finalEvent at hb
        rw [merkle_pair_none m h] at hb
        cases c with
        | mk value state => cases value <;> simp at hb

#print axioms semantic_parseMessage_none
#print axioms semantic_view_none
#print axioms readAt_current_none
#print axioms readAt_opening_none
#print axioms opening_gamma_none
#print axioms opening_kappa_none
#print axioms opening_first_none
#print axioms opening_second_none
#print axioms matching_query_none
#print axioms merkle_pair_none
#print axioms classifier_support
end AspisCampaign.Terminal
end
