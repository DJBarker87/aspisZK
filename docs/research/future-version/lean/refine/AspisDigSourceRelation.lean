import AspisDigSourceAlignment
import AspisDigSourceRho

/-! RelationInputs and rho on the acceptance-join buffered source guard. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Relation

 theorem source_relationInputs
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hn : verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g))
    (hq : queries (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i) :
    Join.RelationInputs proof p i.data ∧ CanonQM31 p.rho ∧
      absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho := by
  have read := (input_fields _ _ _ _ hi).2
  obtain ⟨ov,rp,hview,h25,h26,h27,h28,h29,h30,hgamma,dy,dc0,dp0,dp1⟩ :=
    matching_relation_payloads _ i.data read
  obtain ⟨_,_,_,_,ea0,ea1,ek⟩ := source_preparedAlignment ContractNe ContractUnwrap
    D X pub proof H mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi ov hview
  rw [typedRows_take33] at h25 h26 h27 h28 h29 h30 hgamma
  rw [readRows_decode D X mpub _ parsed H q hp 25 (by omega) (by omega)] at h25
  rw [readRows_decode D X mpub _ parsed H q hp 26 (by omega) (by omega)] at h26
  rw [readRows_decode D X mpub _ parsed H q hp 27 (by omega) (by omega)] at h27
  rw [readRows_decode D X mpub _ parsed H q hp 28 (by omega) (by omega)] at h28
  rw [readRows_decode D X mpub _ parsed H q hp 29 (by omega) (by omega)] at h29
  rw [readRows_decode D X mpub _ parsed H q hp 30 (by omega) (by omega)] at h30
  obtain ⟨sp,hsp,sv⟩ := semantic_claims_values H pub source.1.semantic sem hverify
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,_,hparse⟩ := path
  rw [hparse] at hsp
  have esp : source.2 = sp := core.result.Result.Ok.inj (Result.ok_injective hsp)
  rw [← esp] at sv
  have recbytes (row : U8) (hr : row.val < 27) :
      codecModelBytes (SemanticTranscript.recordAt source.2 row) = rowBytes parsed row.val := by
    rw [← ha]
    simp only [SemanticTranscript.recordAt_bytes,Parser.abstractPackedParsed,rowBytes,if_pos hr]
    rfl
  obtain ⟨cs,ec,ee,eb⟩ := sv rp.row25 rp.row26
    (by rw [recbytes 25#u8 (by decide)]; exact h25)
    (by rw [recbytes 26#u8 (by decide)]; exact h26)
  have supplies := packed_viewSupplier_bytes ContractNe D X mpub proof source H hsource
  rw [ha,parsed_storedView _ _ hp] at supplies
  have s27 := supplies 27 (by omega) (by omega)
  have s28 := supplies 28 (by omega) (by omega)
  simp only [viewSupplier,ite_true] at s27
  simp only [viewSupplier,show (28 : Nat) ≠ 27 by omega,ite_false,ite_true] at s28
  rw [← s27] at h27
  rw [← s28] at h28
  have enc27 := opening_payload_bytes .gamma _ rp.row27 h27
  have enc28 := opening_payload_bytes .kappa _ rp.row28 h28
  change SelectedFieldSequenceCodec.encodeLow rp.row27 = codecModelBytes source.1.y1 at enc27
  have lowY : SelectedFieldSequenceCodec.decodeLow 29 (codecModelBytes source.1.y1) = some rp.row27 := by
    rw [← enc27]
    exact SelectedFieldSequenceCodec.decodeLow_encode rp.row27
  have wideY := low_sequence_wide _ 29 rp.row27 lowY
  obtain ⟨hlY,hcY⟩ := (SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mp wideY
  have lenY : 928 ≤ source.1.y1.val.length := by
    simpa only [codecModelBytes,List.length_map] using hlY.ge
  have cellsY (l : Fin 29) : FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk source.1.y1 l.val)) = some (rp.row27 l).val := by
    simpa only [codecModelBytes,fieldChunk,Slice.from_val,List.map_take,List.map_drop] using hcY l
  obtain ⟨_,raw,_,hraw,_,_,_,_⟩ := packed_view_suppliers ContractNe proof source hsource
  have ci := (inactive_reserializes raw source.1.inactive hraw).1
  change FoldedLeafCodec.encodeWide rp.row28 = codecModelBytes (Array.to_slice (codecEncoderBytes source.1.inactive)) at enc28
  rw [codecEncoderBytes_model source.1.inactive ci] at enc28
  have inactive : absE source.1.inactive = rp.row28 := by
    have he := congrArg FoldedLeafCodec.decodeWide enc28
    simpa only [FoldedLeafCodec.decodeWide_encode,Option.some.injEq] using he.symm
  obtain ⟨out,hs,pg,pk,cc,claim⟩ := prepared_new_claim_value H sem cs source.1
    (fun l => (rp.row27 l).val) lenY cellsY ci _ g p hn
  obtain ⟨vg,_,_,_⟩ := prepared_samples_causal_gamma_values ContractNe D X H pub mpub
    proof source sem out hpub hsource hverify hs
  rw [ha] at vg
  have challenge := readRows_challenge D X mpub (codecModelBytes proof) parsed H q
    (parsed_row_bounds _ _ hp) 27 (by omega) (by omega)
  simp only [SelectedChallengeMap.sigma,ite_true] at challenge
  have eg : absE p.gamma = i.data.gamma := by
    rw [pg]
    exact vg.trans (Option.some.inj (challenge.symm.trans hgamma))
  have yfields := claimY_selected sem rp.row25 rp.row26 rp.row27 ec ee eb
  have claimModel : absE p.claim = JointFunctionalBinding.claimedValue i.data.Y i.data.c0 i.data.gamma i.data.kappa := by
    rw [claim,yfields,inactive,eg,ek,dy,dc0]
  have wire := (AspisOneTx.parseSummed_header _ _ hp).2
  change OpeningRecordCodec.decode .first (rowBytes parsed (openingIndex .first)) = some rp.row29 at h29
  change OpeningRecordCodec.decode .second (rowBytes parsed (openingIndex .second)) = some rp.row30 at h30
  rw [opening_row_bytes,wire] at h29 h30
  have enc29 := opening_payload_bytes .first _ rp.row29 h29
  have enc30 := opening_payload_bytes .second _ rp.row30 h30
  change SelectedFieldSequenceCodec.encodeWide rp.row29 = slice (codecModelBytes proof) 7527 224 at enc29
  have second : SelectedFieldSequenceCodec.encodeWide rp.row30.2 = slice (codecModelBytes proof) 7783 224 := by
    have pairPayload (p : OpeningRecordCodec.Payload .second) :
        OpeningRecordCodec.encodePayload .second p =
          OpeningRecordCodec.stateBytes p.1 ++ SelectedFieldSequenceCodec.encodeWide p.2 := by
      cases p
      rfl
    rw [pairPayload] at enc30
    have hd := congrArg (List.drop 32) enc30
    simpa [OpeningRecordCodec.encodePayload,OpeningRecordCodec.stateBytes,
      AspisV8R19.SourceDuplexStep.bytes_length,List.drop_append,slice,List.drop_take,List.drop_drop] using hd
  have rho := source_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi
  refine ⟨?_,rho⟩
  intro v a0 a1 hv h0 h1
  have hl : proof.val.length = 55815 := by
    have hlen := AspisOneTx.parsedSummed_length _ _ hp
    rw [wire] at hlen
    simpa only [codecModelBytes,List.length_map] using hlen
  obtain ⟨vr0,vr1⟩ := relation_view_bytes proof v hl hv
  have c0 := coefficients_of_encoding v.round0 rp.row29 (vr0.trans enc29.symm)
  have c1 := coefficients_of_encoding v.round1 rp.row30.2 (vr1.trans second.symm)
  have e0 : a0 = arrayAt p.alpha ⟨0,by scalar_tac⟩ := Result.ok_injective
    (h0.symm.trans (array_index_at p.alpha 0#usize (by scalar_tac)))
  have e1 : a1 = arrayAt p.alpha ⟨1,by scalar_tac⟩ := Result.ok_injective
    (h1.symm.trans (array_index_at p.alpha 1#usize (by scalar_tac)))
  obtain ⟨_,_,_,_,calpha⟩ := weights_prepared_native_inputs H sem source.1 _ g p hn
  refine ⟨rp.row29,rp.row30.2,c0,c1,?_,?_,cc,dp0,dp1,?_,?_,claimModel⟩
  · rw [e0]; exact calpha _
  · rw [e1]; exact calpha _
  · rw [e0]; exact ea0.symm
  · rw [e1]; exact ea1.symm

#print axioms source_relationInputs
end AspisRefine.Messages
end
