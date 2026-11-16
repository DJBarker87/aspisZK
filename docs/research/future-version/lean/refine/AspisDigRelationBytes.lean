import AspisDigRelationRead

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

 theorem readRows_decode {A : Type} (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (j : Nat) (hlo : 0 < j) (hhi : j < 33) (decode : Bytes → Option A) :
    LiteralOpeningStages.readAt (readRows D X pub b parsed H q) j decode = decode (rowBytes parsed j) := by
  have hb := parsed_row_bounds b parsed hp
  obtain ⟨c,hc⟩ := readRows_payload D X pub b parsed H q hb j hlo hhi
  have hv : LiteralTranscript.valid j (restore (words parsed q) j
      (.payload ⟨rowBytes (storedView b parsed) j,hb j hlo hhi⟩)) := by
    apply restore_valid _ _ _ hhi
    cases j with
    | zero => omega
    | succ j => trivial
  simp only [LiteralOpeningStages.readAt,hc,Option.bind_some,if_pos hv,restore_erases]
  rw [parsed_storedView b parsed hp]

 theorem framed_injective (a b : Bytes) (h : framed a = framed b) : a = b := by
  rw [length_frame,length_frame] at h
  have hd := congrArg (List.drop 4) h
  simpa [LengthFrameCodec.frame,List.drop_append,PublicInitFrame.lengthBytes_length] using hd

 theorem opening_payload_bytes (row : OpeningRecordCodec.Row) (b : Bytes)
    (p : OpeningRecordCodec.Payload row) (h : OpeningRecordCodec.decode row (framed b) = some p) :
    OpeningRecordCodec.encodePayload row p = b := by
  have he := OpeningRecordCodec.encode_of_decode (framed b) p h
  change LengthFrameCodec.frame (OpeningRecordCodec.encodePayload row p) = framed b at he
  rw [← length_frame] at he
  exact framed_injective _ _ he

 theorem coefficients_of_encoding (bytes : Slice U8) (c : Fin 7 → AspisWideTower.WideExact)
    (h : codecModelBytes bytes = SelectedFieldSequenceCodec.encodeWide c) :
    Relation.Coefficients bytes c := by
  have hd : SelectedFieldSequenceCodec.decodeWide 7 (codecModelBytes bytes) = some c := by
    rw [h]
    exact SelectedFieldSequenceCodec.decodeWide_encode c
  obtain ⟨hl,hc⟩ := (SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ c).mp hd
  refine ⟨?_,?_⟩
  · simpa only [codecModelBytes,List.length_map] using hl.ge
  · intro j
    simpa only [codecModelBytes,Relation.fieldChunk,Slice.from_val,List.map_take,List.map_drop] using hc j

 theorem relation_view_bytes (proof : Slice U8) (v : verifier.View)
    (hl : proof.val.length = 55815)
    (h : verifier.candidate.one_tx.relation_view proof = .ok (.Ok v)) :
    codecModelBytes v.round0 = slice (codecModelBytes proof) 7527 224 ∧
    codecModelBytes v.round1 = slice (codecModelBytes proof) 7783 224 := by
  unfold verifier.candidate.one_tx.relation_view at h
  rw [Parser.offset_inactive,Parser.offset_round0] at h
  simp only [bind_ok] at h
  rw [Parser.range_index proof 7495#usize 7527#usize (by decide) (by simp; omega)] at h
  simp only [bind_ok] at h
  obtain ⟨o,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases o with
  | none => have e := Result.ok_injective h; cases e
  | some inactive =>
    rw [Parser.offset_folded_root] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7527#usize 7751#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    rw [Parser.offset_round1,Parser.offset_final] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7783#usize 8007#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    rw [Parser.offset_openings] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 8007#usize 10055#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst v
    exact ⟨Parser.modelBytes_byteSlice _ _ _,Parser.modelBytes_byteSlice _ _ _⟩

#print axioms readRows_decode
#print axioms framed_injective
#print axioms opening_payload_bytes
#print axioms coefficients_of_encoding
#print axioms relation_view_bytes
end AspisRefine.Messages
end
