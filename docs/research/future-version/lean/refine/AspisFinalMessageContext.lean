import AspisFinalMatchingRead
import AspisFinalClaimsContext
import AspisFinalMessage
import AspisParserWideView

set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- The successful relation-view constructor retains the exact final-message
slice. All wrapping offsets use the already proved constant offset lemmas. -/
theorem relation_view_final (proof : Slice U8) (v : verifier.View)
    (hl : proof.val.length = 55815)
    (h : verifier.candidate.one_tx.relation_view proof = .ok (.Ok v)) :
    v.final_message = Parser.byteSlice proof 8007 2048 := by
  unfold verifier.candidate.one_tx.relation_view at h
  rw [Parser.offset_inactive,Parser.offset_round0] at h
  simp only [bind_ok] at h
  rw [Parser.range_index proof 7495#usize 7527#usize (by decide) (by simp; omega)] at h
  simp only [bind_ok] at h
  obtain ⟨o,_,h⟩ := (Parser.bind_eq_ok_iff _ _ _).mp h
  cases o with
  | none => simp at h
  | some x =>
    rw [Parser.offset_folded_root,Parser.offset_round1,Parser.offset_final,Parser.offset_openings] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7527#usize 7751#usize (by decide) (by simp; omega),
      Parser.range_index proof 7783#usize 8007#usize (by decide) (by simp; omega),
      Parser.range_index proof 8007#usize 10055#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at h
    subst v
    rfl

/-- Strict decoding of the framed final record identifies every native cell. -/
theorem final_cells_of_record (message : Slice U8) (f : Fin 64 → AspisWideTower.WideExact)
    (hd : OpeningRecordCodec.decode .final
      (LengthFrameCodec.frame (codecModelBytes message)) = some f) :
    ∀ j : Fin 64, finalMessageModel message j.val = f j := by
  have he := OpeningRecordCodec.encode_of_decode _ _ hd
  have hp : SelectedFieldSequenceCodec.encodeWide f = codecModelBytes message := by
    have he' := congrArg (List.drop 4) he
    simpa [OpeningRecordCodec.encode,OpeningRecordCodec.encodePayload,LengthFrameCodec.frame,
      PublicInitFrame.lengthBytes_length] using he'
  have hs := (SelectedFieldSequenceCodec.decodeWide_eq_some_iff
    (codecModelBytes message) f).mp (by rw [← hp]; exact SelectedFieldSequenceCodec.decodeWide_encode f)
  intro j
  have hdj := hs.2 j
  have hc : codecModelBytes (finalMessageCell message j.val) =
      ((codecModelBytes message).drop (32*j.val)).take 32 := by
    simp [codecModelBytes,finalMessageCell,List.slice,List.map_drop,List.map_take]
  simp only [finalMessageModel,hc,hdj,Option.getD_some]

/-- On the exact Context guard, the strict model row-31 reader and actual
relation-view cells describe the same 64 field values. -/
theorem context_final_message_cells
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (v : verifier.View)
    (hv : verifier.candidate.one_tx.relation_view proof = .ok (.Ok v)) :
    ∀ j : Fin 64, finalMessageModel v.final_message j.val = i.data.f j := by
  have wire := (AspisOneTx.parseSummed_header _ _ ctx.2.1).2
  have length := AspisOneTx.parsedSummed_length _ _ ctx.2.1
  rw [wire] at length
  have hl : proof.val.length = 55815 := by simpa [codecModelBytes] using length
  have ev := relation_view_final proof v hl hv
  have hd := context_matching_read_final D X pub proof H mpub parsed p g q i ctx
  obtain ⟨c,hc⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 31 (by omega)
  rw [Messages.early_bytes D X mpub (codecModelBytes proof) parsed H
    (Messages.parsed_row_bounds _ _ ctx.2.1) 31 (by omega) (by omega)] at hc
  rw [Messages.take33_transcript40] at hd
  have he : (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 33))[31]? =
      some (.payload ⟨rowBytes (Messages.storedView (codecModelBytes proof) parsed) 31,
        Messages.parsed_row_bounds _ _ ctx.2.1 31 (by omega) (by omega)⟩,c) := by
    simp only [typedRows,List.getElem?_mapIdx,hc,Option.map_some,restore]
    rfl
  simp only [LiteralOpeningStages.readAt,he,Option.bind_some,LiteralTranscript.valid,
    ne_eq,show ¬(31:Nat)=0 by decide,show ¬(31:Nat)=2 by decide,
    show ¬(31:Nat)=30 by decide,show (31:Nat)<33 by decide,
    not_false_eq_true,true_and,ite_true,LiteralTranscript.erase] at hd
  apply final_cells_of_record v.final_message i.data.f
  have em : codecModelBytes v.final_message = slice (codecModelBytes proof) 8007 2048 := by
    rw [ev]
    exact Parser.modelBytes_byteSlice proof 8007 2048
  simpa only [rowBytes,Messages.storedView,show ¬(31:Nat)<27 by decide,
    show ¬(31:Nat)=27 by decide,show ¬(31:Nat)=28 by decide,
    show ¬(31:Nat)=29 by decide,show ¬(31:Nat)=30 by decide,
    ite_false,ite_true,OraclePortCompactDraft.framed,Messages.le32_public,LengthFrameCodec.frame,em] using hd

#print axioms context_final_message_cells
#print axioms relation_view_final
#print axioms final_cells_of_record
end AspisRefine.FinalRows
end
