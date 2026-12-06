import AspisDigClaimsFields
import AspisDigRelationBytes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open SemanticTranscript

 theorem circle_low_sequence (row : Fin 2) (s : Slice U8) (p : CircleRecordCodec.Payload row)
    (h : CircleRecordCodec.decode row (codecModelBytes s) = some p) :
    s.val.length = 5+32*CircleRecordCodec.count row ∧
      SelectedFieldSequenceCodec.decodeLow (CircleRecordCodec.count row)
        (codecModelBytes (nativeSlice s 5 (32*CircleRecordCodec.count row))) = some p := by
  have hb := (CircleRecordCodec.encode_of_decode row _ p h).symm
  have hl := congrArg List.length hb
  refine ⟨?_,?_⟩
  · simpa only [codecModelBytes,List.length_map,CircleRecordCodec.encode_length,Nat.mul_comm] using hl
  · rw [nativeSlice_bytes,hb]
    have he : slice (CircleRecordCodec.encode p) 5 (32*CircleRecordCodec.count row) =
        SelectedFieldSequenceCodec.encodeLow p := by
      simp [CircleRecordCodec.encode,RecordFrameCodec.frame,RecordFrameCodec.header,slice,
        PublicInitFrame.lengthBytes_length,SelectedFieldSequenceCodec.encodeLow_length,Nat.mul_comm]
    rw [he]
    exact SelectedFieldSequenceCodec.decodeLow_encode p

 theorem semantic_claims_values (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      ∀ (r25 : CircleRecordCodec.Payload 0) (r26 : CircleRecordCodec.Payload 1),
      CircleRecordCodec.decode 0 (codecModelBytes (recordAt p 25#u8)) = some r25 →
      CircleRecordCodec.decode 1 (codecModelBytes (recordAt p 26#u8)) = some r26 →
      Relation.CanonSem sem ∧
      (∀ j l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt (Relation.arrayAt sem.claims j) l)) =
          (CircleRecordCodec.pointClaims r25 j l).val) ∧
      (∀ l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt sem.extra l)) = (CircleRecordCodec.extra r25 l).val) ∧
      (∀ l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt sem.before_z1 l)) = (CircleRecordCodec.beforeZ1 r26 l).val) := by
  obtain ⟨p,t,ch,hp,hf⟩ := verified_finish_source H pub bytes sem h
  obtain ⟨claims,vr25,extra,vr26,before,hclaims,hr25,he,hr26,hb,eqc,eqe,eqb⟩ :=
    verify_finish_claim_fields H pub p t ch sem hf
  obtain ⟨vr,c0,c1,c2,hr,h0,h1,h2,ec⟩ := claims_decode_fields p claims hclaims
  rw [validated_record_success p _ vr hr] at h0 h1 h2
  rw [validated_record_success p _ vr25 hr25] at he
  rw [validated_record_success p _ vr26 hr26] at hb
  refine ⟨p,hp,?_⟩
  intro r25 r26 hd25 hd26
  obtain ⟨hl25,hs25⟩ := circle_low_sequence 0 _ r25 hd25
  obtain ⟨hl26,hs26⟩ := circle_low_sequence 1 _ r26 hd26
  have e0 := decode_k_low ⟨25#u8,recordAt p 25#u8⟩ 116 (by omega) hl25 r25 hs25 0#usize (by scalar_tac) c0 h0
  have e1 := decode_k_low ⟨25#u8,recordAt p 25#u8⟩ 116 (by omega) hl25 r25 hs25 29#usize (by scalar_tac) c1 h1
  have e2 := decode_k_low ⟨25#u8,recordAt p 25#u8⟩ 116 (by omega) hl25 r25 hs25 58#usize (by scalar_tac) c2 h2
  have ee := decode_k_low ⟨25#u8,recordAt p 25#u8⟩ 116 (by omega) hl25 r25 hs25 87#usize (by scalar_tac) extra he
  have eb := decode_k_low ⟨26#u8,recordAt p 26#u8⟩ 29 (by omega) hl26 r26 hs26 0#usize (by scalar_tac) before hb
  unfold Relation.CanonSem
  rw [eqc,eqe,eqb]
  refine ⟨⟨?_,fun l => (ee l).1,fun l => (eb l).1⟩,?_,?_,?_⟩
  · intro j l
    rw [ec]
    fin_cases j
    · exact (e0 l).1
    · exact (e1 l).1
    · exact (e2 l).1
  · intro j l
    rw [ec]
    fin_cases j
    · simpa [CircleRecordCodec.pointClaims] using (e0 l).2
    · simpa [CircleRecordCodec.pointClaims] using (e1 l).2
    · simpa [CircleRecordCodec.pointClaims] using (e2 l).2
  · intro l
    exact (ee l).2
  · intro l
    simpa [CircleRecordCodec.beforeZ1] using (eb l).2

#print axioms circle_low_sequence
#print axioms semantic_claims_values
end AspisRefine.Messages
end
