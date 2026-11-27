import AspisDigPackedSuppliers
import AspisDigOpeningStateOps

/-! Native Prepared sampler prefix through row 30, at the exact packed source
cut. The query/rho tail is retained as an actual source call. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft
attribute [local irreducible] causalState Relation.preparedSampleEnd

/-- The parser-derived supplier is the actual model row's byte string. -/
theorem packed_viewSupplier_bytes
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix) (H : Oracle)
    (hsource : Parser.packedBufferedParsePath proof source)
    (i : Nat) (hlo : 27 ≤ i) (hhi : i < 33) :
    viewSupplier source.1 i = rowBytes (storedView (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source)) i := by
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  have hb := parsed_row_bounds _ _ hp
  have hl := (packed_wire_length Contract_sliceArrayNe proof source hsource).2
  obtain ⟨hy,raw,hi,hd,hr0,hroot,hr1,hf⟩ := packed_view_suppliers Contract_sliceArrayNe proof source hsource
  obtain ⟨m,hm,he⟩ := view_suppliers D E pub (codecModelBytes proof)
    (Parser.abstractPackedParsed proof source) H source.1 raw hb hl hy hi hd hr0 hroot hr1 hf i hlo hhi
  have hmsg := (early_bytes D E pub _ _ H hb i (by omega) hhi).symm.trans hm
  have em := TranscriptView.Message.payload.inj hmsg
  exact he.trans (congrArg Subtype.val em).symm

/-- On actual semantic and Prepared sampler success, the tail starts at the
actual causal transcript's post-row-30 state. No state or supplier equation
is assumed. Values of the four earlier samples remain native values. -/
theorem prepared_samples_causal_tail
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit) (out : Relation.PreparedSamples)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : Relation.preparedSamples (dig H) sem source.1 () = .ok (.Ok out)) :
    ∃ gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact,
      Relation.preparedSampleEnd (dig H) source.1
        ⟨bytesOf (causalState H mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source) 31),()⟩ 31#u8 gamma kappa alpha0 alpha1 =
        .ok (.Ok out) := by
  let b := codecModelBytes proof
  let parsed := Parser.abstractPackedParsed proof source
  let st := causalState H mpub b parsed
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  have hb := parsed_row_bounds _ _ hp
  have hstart := packed_semantic_opening_state Contract_sliceArrayNe D E H pub mpub proof source sem hpub hsource hsem
  rw [transcript_causal_state D E mpub _ _ H hb 27 (by omega)] at hstart
  have hsupply := packed_viewSupplier_bytes Contract_sliceArrayNe D E mpub proof source H hsource
  have hstep (i : Nat) (lo : 27 ≤ i) (hi : i < 31) :
      st (i+1) = (step H (H (RawTranscriptFrameBytes.absorb (st i) i (viewSupplier source.1 i)))).2 := by
    dsimp only [st]
    conv_lhs => rw [causalState]
    simp only [causalStep,if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 26)]
    rw [hsupply i lo (by omega)]
  obtain ⟨hy,raw,hi,hd,hr0,hroot,hr1,hf⟩ := packed_view_suppliers Contract_sliceArrayNe proof source hsource
  have hpath := (Parser.packed_buffered_path_iff Contract_sliceArrayNe proof source).mp hsource
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,hview,_⟩ := hpath
  have hv := wide_view_variant proof semantic y1 source.1 hview
  unfold Relation.preparedSamples at h
  simp only [r1_wire.SemanticTranscript.impl.state,bind_ok] at h
  rw [hstart] at h
  simp only [bind_ok] at h
  obtain ⟨⟨gamma,t1⟩,hg,h⟩ := Relation.bind_ok_inv _ _ _ h
  have eg := scalar_success_state H (st 27) 27#u8 (by decide) source.1.y1 true gamma t1 hg
  have f27 : FinalRows.framed source.1.y1 = viewSupplier source.1 27 := by
    simp only [native_frame,viewSupplier,ite_true]
  have et1 : t1 = ⟨bytesOf (st 28),()⟩ := by
    rw [hstep 27 (by omega) (by omega)]
    simpa only [show (27#u8).val = 27 from rfl,f27] using eg
  simp only [uncurry] at h
  rw [wide_encoder_returns,bind_ok] at h
  obtain ⟨⟨kappa,t2⟩,hk,h⟩ := Relation.bind_ok_inv _ _ _ h
  rw [et1] at hk
  have ek := scalar_success_state H (st 28) 28#u8 (by decide)
    (Array.to_slice (codecEncoderBytes source.1.inactive)) false kappa t2 hk
  have f28 : FinalRows.framed (Array.to_slice (codecEncoderBytes source.1.inactive)) = viewSupplier source.1 28 := by
    simp only [native_frame,viewSupplier,show (28 : Nat) ≠ 27 by omega,ite_false,ite_true]
  have et2 : t2 = ⟨bytesOf (st 29),()⟩ := by
    rw [hstep 28 (by omega) (by omega)]
    simpa only [show (28#u8).val = 28 from rfl,f28] using ek
  simp only [uncurry] at h
  obtain ⟨⟨alpha0,t3⟩,ha0,h⟩ := Relation.bind_ok_inv _ _ _ h
  rw [et2] at ha0
  have ea0 := scalar_success_state H (st 29) 29#u8 (by decide) source.1.round0 false alpha0 t3 ha0
  have f29 : FinalRows.framed source.1.round0 = viewSupplier source.1 29 := by
    simp only [native_frame,viewSupplier,show (29 : Nat) ≠ 27 by omega,
      show (29 : Nat) ≠ 28 by omega,ite_false,ite_true]
  have et3 : t3 = ⟨bytesOf (st 30),()⟩ := by
    rw [hstep 29 (by omega) (by omega)]
    simpa only [show (29#u8).val = 29 from rfl,f29] using ea0
  simp only [uncurry] at h
  obtain ⟨⟨alpha1,t4⟩,ha1,h⟩ := Relation.bind_ok_inv _ _ _ h
  rw [et3] at ha1
  have hrlen : source.1.round1.val.length ≤ 224 := by
    calc
      _ = (codecModelBytes source.1.round1).length := (List.length_map _).symm
      _ = (slice b 7783 224).length := congrArg List.length hr1
      _ ≤ 224 := List.length_take_le _ _
  cases eroot : source.1.folded_root with
  | none => simp [ParseFact_foldedRoot,eroot] at hroot
  | some root =>
    obtain ⟨payload,ep,epbytes⟩ := second_alpha_payload H ⟨bytesOf (st 30),()⟩ source.1 root hv eroot hrlen
    rw [ep] at ha1
    have ea1 := scalar_success_state H (st 30) 30#u8 (by decide) payload false alpha1 t4 ha1
    have f30 : FinalRows.framed payload = viewSupplier source.1 30 := by
      rw [native_frame]
      simp only [viewSupplier,show (30 : Nat) ≠ 27 by omega,
        show (30 : Nat) ≠ 28 by omega,show (30 : Nat) ≠ 29 by omega,
        ite_false,ite_true,eroot,Option.map_some,Option.getD_some]
      unfold codecModelBytes
      rw [epbytes,List.map_append]
      simp only [Array.to_slice,Slice.from_val]
    have et4 : t4 = ⟨bytesOf (st 31),()⟩ := by
      rw [hstep 30 (by omega) (by omega)]
      simpa only [show (30#u8).val = 30 from rfl,f30] using ea1
    simp only [uncurry,hv,folds_s2,bind_ok,if_pos rfl] at h
    rw [et4] at h
    exact ⟨gamma,kappa,alpha0,alpha1,h⟩

#print axioms packed_viewSupplier_bytes
#print axioms prepared_samples_causal_tail
end AspisRefine.Messages
end
