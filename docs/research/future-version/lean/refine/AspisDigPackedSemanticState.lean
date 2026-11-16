import AspisDigCausalSemanticState
import AspisDigMsgsParser
import AspisParserPackedResults
import AspisJoinParserBounds

/-! Native semantic verification to the causal opening start, for the exact
packed parser cut used by SemEndpoint. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- The actual wide_view producer always returns S2 on success. -/
theorem wide_view_variant (proof semantic y1 : Slice U8) (v : verifier.View)
    (h : verifier.candidate.wide_view proof semantic y1 = .ok (.Ok v)) : v.variant = .S2 := by
  unfold verifier.candidate.wide_view at h
  obtain ⟨i,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨i1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨s,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨o,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases o with
  | none => have he := Result.ok_injective h; cases he
  | some x =>
    obtain ⟨i2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨s1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨i3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨s2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨a,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨i4,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨s3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨i5,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨s4,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    exact congrArg (fun x : verifier.View => x.variant) he.symm

/-- Coordinate equality is recovered from the native root's actual bytes. -/
theorem root_state_of_bytes (b : Bytes) (root : DigestBytes)
    (hr : root.val.map byteOf = slice b 16 32) :
    FinalRows.stateOfBytes root = rootState b := by
  funext i
  have hi : i.val < root.val.length := by rw [root.property]; exact i.isLt
  have he := congrArg (fun bs : Bytes => bs[i.val]?.getD 0) hr
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some,FinalRows.stateOfBytes,rootState] using he

/-- The source constructor performs precisely the opening reseed. -/
theorem native_opening_start (H : Oracle) (s : State) (variant : transport.Variant) :
    transcript.Transcript.new (dig H) () (bytesOf s) variant =
      .ok (⟨bytesOf (H (RawTranscriptFrameBytes.reseed
        (byteOf (AspisRefine.Transcript.variantTag variant)) s)),()⟩ : transcript.Transcript Unit) := by
  rw [← AspisRefine.Transcript.start_source]
  simp only [AspisRefine.Transcript.start,DigCode.run,dig,
    AspisRefine.Transcript.start_frame,bind_tc_eq,bind_ok,
    AspisRefine.Transcript.bytesOf_bytes,RawTranscriptFrameBytes.reseed]

/-- At the exact SemEndpoint source-success cut, the semantic verifier and
opening constructor supply the causal state after row 26. No alignment fact
is a hypothesis. The array-map contract is not needed for this state result. -/
theorem packed_semantic_opening_state
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)) :
    transcript.Transcript.new (dig H) () sem.transcript.state source.1.variant =
      .ok (⟨bytesOf (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (transcript D E mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source) H 27)),()⟩ : transcript.Transcript Unit) := by
  have hpath := (Parser.packed_buffered_path_iff Contract_sliceArrayNe proof source).mp hsource
  have hroot := Parser.packed_parse_path_root Contract_sliceArrayNe proof source hpath
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  have hparsed : Parser.abstractPackedParsed proof source = prefixParsed (codecModelBytes proof) source.2 := by
    rfl
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (prefixParsed (codecModelBytes proof) source.2) := by
    rw [hparsed] at hp
    exact hp
  obtain ⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩ := hpath
  have hv := wide_view_variant proof semantic y1 source.1 hview
  have hr : FinalRows.stateOfBytes source.2.c1_root = rootState (codecModelBytes proof) := by
    apply root_state_of_bytes
    have hb : Parser.modelBytes proof = codecModelBytes proof := by rfl
    have hbyte : Parser.modelByte = byteOf := by
      funext x
      exact Fin.ext rfl
    rw [hb,hbyte] at hroot
    exact hroot
  obtain ⟨p,hp0,hstate⟩ := SemanticTranscript.verified_record_state H pub mpub source.1.semantic sem hpub hsem
  rw [hparse] at hp0
  have he : source.2 = p := core.result.Result.Ok.inj (Result.ok_injective hp0)
  subst p
  rw [hr] at hstate
  obtain ⟨_,_,htag⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
  have htag' : mpub.tag = 2 := htag.2
  rw [← SemanticTranscript.bytes_stateOfBytes sem.transcript.state,hv,native_opening_start,hstate]
  have hreseed := record_state_reseed H mpub (codecModelBytes proof) source.2 hp'
  rw [htag'] at hreseed
  rw [show byteOf (AspisRefine.Transcript.variantTag transport.Variant.S2) = 2 from rfl,hreseed]
  rw [transcript_causal_state D E mpub (codecModelBytes proof) _ H
    (by rw [hparsed]; exact parsed_row_bounds _ _ hp') 27 (by omega)]
  rw [hparsed]

#print axioms wide_view_variant
#print axioms root_state_of_bytes
#print axioms native_opening_start
#print axioms packed_semantic_opening_state
end AspisRefine.Messages
end
