import AspisDigOpeningViewRead

/-! Construct the existing strict matching-data reader at SemEndpoint's rows. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- Successful strict data read on the exact rows consumed by SemEndpoint.
It holds for every q and every H once the actual compact parse succeeds.
No model input, Guard, field equation or reader-success premise is retained. -/
theorem strict_matching_read (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    ∃ data, LiteralMatchingData.read (readRows D E pub b parsed H q) = some data := by
  let rs := readRows D E pub b parsed H q
  change ∃ data, LiteralMatchingData.read rs = some data
  have hlen : (rs.take 25).length = 25 := by
    rw [List.length_take,readRows_length]
    rfl
  obtain ⟨semantic,hsemantic⟩ := readRows_semantic_prefix D E pub b parsed H q hp
  obtain ⟨hc1,hc2,hv⟩ := readRows_words D E pub b parsed H q hp
  obtain ⟨z0,hz0⟩ := readRows_ordinaryAt D E pub b parsed H q hp 25 (by omega)
  obtain ⟨z1,hz1⟩ := readRows_ordinaryAt D E pub b parsed H q hp 26 (by omega)
  change LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some semantic at hsemantic
  change LiteralTranscript.c1At rs = some (words parsed q).c1 at hc1
  change LiteralTranscript.c2At rs = some (words parsed q).c2 at hc2
  change LiteralTranscript.vAt rs = some (words parsed q).final at hv
  change LiteralChallengeRead.ordinaryAt rs 25 = some z0 at hz0
  change LiteralChallengeRead.ordinaryAt rs 26 = some z1 at hz1
  have common := opening_view_exists rs hlen (words parsed q).c1 (words parsed q).c2
    hc1 hc2 semantic hsemantic z0 z1 hz0 hz1
  obtain ⟨v,hcommon⟩ := common
  have hs25 := parsed_strict_records b parsed hp 25 (by omega)
  have hs26 := parsed_strict_records b parsed hp 26 (by omega)
  simp only [StrictRecord,dif_neg (by omega : ¬25 < 25),if_pos rfl] at hs25
  simp only [StrictRecord,dif_neg (by omega : ¬26 < 25),if_neg (by omega : (26 : Nat) ≠ 25),if_pos rfl] at hs26
  obtain ⟨p25,hp25⟩ := hs25
  obtain ⟨p26,hp26⟩ := hs26
  have r25 := readRows_readAt D E pub b parsed H q hp 25 (by omega) (by omega)
    (CircleRecordCodec.decode 0) p25 (by simpa only [rowBytes,if_pos (by omega : 25 < 27)] using hp25)
  have r26 := readRows_readAt D E pub b parsed H q hp 26 (by omega) (by omega)
    (CircleRecordCodec.decode 1) p26 (by simpa only [rowBytes,if_pos (by omega : 26 < 27)] using hp26)
  obtain ⟨p27,hp27⟩ := parsed_opening_records b parsed hp .gamma
  obtain ⟨p28,hp28⟩ := parsed_opening_records b parsed hp .kappa
  obtain ⟨p29,hp29⟩ := parsed_opening_records b parsed hp .first
  obtain ⟨p30,hp30⟩ := parsed_opening_records b parsed hp .second
  obtain ⟨p31,hp31⟩ := parsed_opening_records b parsed hp .final
  have r27 := readRows_readAt D E pub b parsed H q hp 27 (by omega) (by omega) (OpeningRecordCodec.decode .gamma) p27 hp27
  have r28 := readRows_readAt D E pub b parsed H q hp 28 (by omega) (by omega) (OpeningRecordCodec.decode .kappa) p28 hp28
  have r29 := readRows_readAt D E pub b parsed H q hp 29 (by omega) (by omega) (OpeningRecordCodec.decode .first) p29 hp29
  have r30 := readRows_readAt D E pub b parsed H q hp 30 (by omega) (by omega) (OpeningRecordCodec.decode .second) p30 hp30
  have r31 := readRows_readAt D E pub b parsed H q hp 31 (by omega) (by omega) (OpeningRecordCodec.decode .final) p31 hp31
  change LiteralOpeningStages.readAt rs 25 (CircleRecordCodec.decode 0) = some p25 at r25
  change LiteralOpeningStages.readAt rs 26 (CircleRecordCodec.decode 1) = some p26 at r26
  change LiteralOpeningStages.readAt rs 27 (OpeningRecordCodec.decode .gamma) = some p27 at r27
  change LiteralOpeningStages.readAt rs 28 (OpeningRecordCodec.decode .kappa) = some p28 at r28
  change LiteralOpeningStages.readAt rs 29 (OpeningRecordCodec.decode .first) = some p29 at r29
  change LiteralOpeningStages.readAt rs 30 (OpeningRecordCodec.decode .second) = some p30 at r30
  change LiteralOpeningStages.readAt rs 31 (OpeningRecordCodec.decode .final) = some p31 at r31
  have staged : ∃ v, LiteralOpeningStages.readSecond rs = some v := by
    unfold LiteralOpeningStages.readSecond LiteralOpeningStages.readFirst
      LiteralOpeningStages.readKappa LiteralOpeningStages.readGamma
    simp only [r25,r26,r27,r28,r29,r30,Option.bind_some]
    exact ⟨_,rfl⟩
  obtain ⟨stage,hstage⟩ := staged
  obtain ⟨gamma,hgamma⟩ := readRows_ordinaryAt D E pub b parsed H q hp 27 (by omega)
  obtain ⟨kappa,hkappa⟩ := readRows_ordinaryAt D E pub b parsed H q hp 28 (by omega)
  obtain ⟨alpha0,halpha0⟩ := readRows_ordinaryAt D E pub b parsed H q hp 29 (by omega)
  obtain ⟨alpha1,halpha1⟩ := readRows_ordinaryAt D E pub b parsed H q hp 30 (by omega)
  change LiteralChallengeRead.ordinaryAt rs 27 = some gamma at hgamma
  change LiteralChallengeRead.ordinaryAt rs 28 = some kappa at hkappa
  change LiteralChallengeRead.ordinaryAt rs 29 = some alpha0 at halpha0
  change LiteralChallengeRead.ordinaryAt rs 30 = some alpha1 at halpha1
  unfold LiteralMatchingData.read
  simp only [hcommon,hstage,r31,hv,hgamma,hkappa,halpha0,halpha1,Option.bind_some]
  exact ⟨_,rfl⟩

#print axioms strict_matching_read
end AspisRefine.Messages
end
