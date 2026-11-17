import AspisCampaignReachedOpeningCut

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Replay the actual opening caller after an intermediate semantic success.
All scalar fail/div outcomes remain in this equality. -/
theorem reached_opening_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (sem : r1_semantic.Verified Unit)
    (hsem : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem)) :
    openingPrefix (dig (replayOracle (SourceObservations.modelRun D input H).1)) sem source.1 =
      openingPrefix (dig H) sem source.1 := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have buffered := Parser.allocated_cut_buffered proof scratch source cut
  have hp := Messages.packed_parsed ContractNe proof source buffered
  have hb := Messages.parsed_row_bounds _ _ hp
  obtain ⟨mpub,hpub,hr⟩ := opening_scalar_model_replay ContractNe D pub proof input scratch source image cut
  let b := codecModelBytes proof
  let parsed := Parser.abstractPackedParsed proof source
  let st := Messages.causalState H mpub b parsed
  have same (n : Nat) (hn : n ≤ 31) : Messages.causalState J mpub b parsed n = st n := by
    obtain ⟨m,p,hm,hp',hc⟩ := model_causal_state_replay D pub proof input image H n hn
    have em := Option.some.inj (Result.ok_injective (hm.symm.trans hpub))
    have ep := Option.some.inj (hp'.symm.trans hp)
    subst m
    subst p
    exact hc
  have hpath := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,hview,hparse⟩ := hpath
  have hv := Messages.wide_view_variant proof semantic y1 source.1 hview
  have hfull : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) := by
    rw [Parser.verify_unobserved_prefix_factor,hparse]
    simpa only [bind_ok] using hsem
  have hfullJ : r1_semantic.verify_unobserved (dig J) pub source.1.semantic () = .ok (.Ok sem) := by
    rw [Parser.verify_unobserved_prefix_factor,hparse]
    simp only [bind_ok]
    rw [reached_semantic_model_replay ContractNe D pub proof input scratch source image cut H]
    exact hsem
  have startH := Messages.packed_semantic_opening_state ContractNe D
    (AspisRows40.Protocol.protocol D).extract H pub mpub proof source sem hpub buffered hfull
  have startJ := Messages.packed_semantic_opening_state ContractNe D
    (AspisRows40.Protocol.protocol D).extract J pub mpub proof source sem hpub buffered hfullJ
  rw [Messages.transcript_causal_state D (AspisRows40.Protocol.protocol D).extract mpub _ _ H hb 27 (by omega)] at startH
  rw [Messages.transcript_causal_state D (AspisRows40.Protocol.protocol D).extract mpub _ _ J hb 27 (by omega),same 27 (by omega)] at startJ
  have supply := Messages.packed_viewSupplier_bytes ContractNe D
    (AspisRows40.Protocol.protocol D).extract mpub proof source H buffered
  have stepstate (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 30) :
      st (n+1) = (step H (H (RawTranscriptFrameBytes.absorb (st n) n (Messages.viewSupplier source.1 n)))).2 := by
    dsimp only [st]
    conv_lhs => rw [Messages.causalState]
    simp only [Messages.causalStep,if_neg (by omega : n ≠ 0),if_neg (by omega : n ≠ 26)]
    rw [supply n lo (by omega)]
  have scalar (row : U8) (lo : 27 ≤ row.val) (hi : row.val ≤ 30)
      (payload : Slice U8) (nz : Bool)
      (frame : FinalRows.framed payload = Messages.viewSupplier source.1 row.val) :
      transcript.Transcript.scalar (dig J) ⟨bytesOf (st row.val),()⟩ row payload nz =
        transcript.Transcript.scalar (dig H) ⟨bytesOf (st row.val),()⟩ row payload nz := by
    have h := hr H row lo hi payload nz frame
    dsimp only at h
    rw [same row.val (by omega)] at h
    exact h
  have nextstate (row : U8) (lo : 27 ≤ row.val) (hi : row.val ≤ 30)
      (payload : Slice U8) (nz : Bool)
      (frame : FinalRows.framed payload = Messages.viewSupplier source.1 row.val)
      (value : aspis_core.field.wide_exact.WideExact) (out : Transcript.T)
      (h : transcript.Transcript.scalar (dig H) ⟨bytesOf (st row.val),()⟩ row payload nz = .ok (value,out)) :
      out = ⟨bytesOf (st (row.val+1)),()⟩ := by
    have hnext := Messages.scalar_success_state H (st row.val) row (by omega) payload nz value out h
    rw [frame,← stepstate row.val lo hi] at hnext
    exact hnext
  have f27 : FinalRows.framed source.1.y1 = Messages.viewSupplier source.1 27 := by
    exact actual_opening_payload_frame source.1 ⟨0,by omega⟩
  have f28 : FinalRows.framed (Array.to_slice (codecEncoderBytes source.1.inactive)) = Messages.viewSupplier source.1 28 := by
    exact actual_opening_payload_frame source.1 ⟨1,by omega⟩
  have f29 : FinalRows.framed source.1.round0 = Messages.viewSupplier source.1 29 := by
    exact actual_opening_payload_frame source.1 ⟨2,by omega⟩
  unfold openingPrefix
  simp only [r1_wire.SemanticTranscript.impl.state,bind_tc_eq,bind_ok]
  rw [startJ,startH]
  simp only [bind_ok]
  have sc27 := scalar 27#u8 (by scalar_tac) (by scalar_tac) _ true f27
  change transcript.Transcript.scalar (dig J) ⟨bytesOf (st 27),()⟩ 27#u8 source.1.y1 true =
    transcript.Transcript.scalar (dig H) ⟨bytesOf (st 27),()⟩ 27#u8 source.1.y1 true at sc27
  change Aeneas.Std.bind (transcript.Transcript.scalar (dig J) ⟨bytesOf (st 27),()⟩ 27#u8 source.1.y1 true) _ =
    Aeneas.Std.bind (transcript.Transcript.scalar (dig H) ⟨bytesOf (st 27),()⟩ 27#u8 source.1.y1 true) _
  rw [sc27]
  apply reached_bind
  intro pair hgamma
  rcases pair with ⟨gamma,t1⟩
  have et1 := nextstate 27#u8 (by scalar_tac) (by scalar_tac) _ true f27 gamma t1 hgamma
  change t1 = ⟨bytesOf (st 28),()⟩ at et1
  subst t1
  simp only [uncurry]
  rw [wide_encoder_returns,bind_ok]
  simp only [lift,bind_ok]
  have sc28 := scalar 28#u8 (by scalar_tac) (by scalar_tac) _ false f28
  change transcript.Transcript.scalar (dig J) ⟨bytesOf (st 28),()⟩ 28#u8 (Array.to_slice (codecEncoderBytes source.1.inactive)) false =
    transcript.Transcript.scalar (dig H) ⟨bytesOf (st 28),()⟩ 28#u8 (Array.to_slice (codecEncoderBytes source.1.inactive)) false at sc28
  change Aeneas.Std.bind (transcript.Transcript.scalar (dig J) ⟨bytesOf (st 28),()⟩ 28#u8 (Array.to_slice (codecEncoderBytes source.1.inactive)) false) _ =
    Aeneas.Std.bind (transcript.Transcript.scalar (dig H) ⟨bytesOf (st 28),()⟩ 28#u8 (Array.to_slice (codecEncoderBytes source.1.inactive)) false) _
  rw [sc28]
  apply reached_bind
  intro pair hkappa
  rcases pair with ⟨kappa,t2⟩
  have et2 := nextstate 28#u8 (by scalar_tac) (by scalar_tac) _ false f28 kappa t2 hkappa
  change t2 = ⟨bytesOf (st 29),()⟩ at et2
  subst t2
  simp only [uncurry]
  have sc29 := scalar 29#u8 (by scalar_tac) (by scalar_tac) _ false f29
  change transcript.Transcript.scalar (dig J) ⟨bytesOf (st 29),()⟩ 29#u8 source.1.round0 false =
    transcript.Transcript.scalar (dig H) ⟨bytesOf (st 29),()⟩ 29#u8 source.1.round0 false at sc29
  change Aeneas.Std.bind (transcript.Transcript.scalar (dig J) ⟨bytesOf (st 29),()⟩ 29#u8 source.1.round0 false) _ =
    Aeneas.Std.bind (transcript.Transcript.scalar (dig H) ⟨bytesOf (st 29),()⟩ 29#u8 source.1.round0 false) _
  rw [sc29]
  apply reached_bind
  intro pair halpha
  rcases pair with ⟨alpha0,t3⟩
  have et3 := nextstate 29#u8 (by scalar_tac) (by scalar_tac) _ false f29 alpha0 t3 halpha
  change t3 = ⟨bytesOf (st 30),()⟩ at et3
  subst t3
  simp only [uncurry]
  obtain ⟨hy,raw,hi,hd,hr0,hroot,hr1,hf⟩ := Messages.packed_view_suppliers ContractNe proof source buffered
  have hrlen : source.1.round1.val.length ≤ 224 := by
    calc
      _ = (codecModelBytes source.1.round1).length := (List.length_map _).symm
      _ = (AspisR1.OraclePortCompactDraft.slice b 7783 224).length := congrArg List.length hr1
      _ ≤ 224 := List.length_take_le _ _
  cases eroot : source.1.folded_root with
  | none => simp [Messages.ParseFact_foldedRoot,eroot] at hroot
  | some root =>
    obtain ⟨payload,ep,epbytes⟩ := Messages.second_alpha_payload H ⟨bytesOf (st 30),()⟩ source.1 root hv eroot hrlen
    obtain ⟨payloadJ,epJ,epbytesJ⟩ := Messages.second_alpha_payload J ⟨bytesOf (st 30),()⟩ source.1 root hv eroot hrlen
    have es : payloadJ = payload := by
      apply Slice.ext
      exact epbytesJ.trans epbytes.symm
    subst payloadJ
    have f30 : FinalRows.framed payload = Messages.viewSupplier source.1 30 := by
      rw [Messages.native_frame]
      simp only [Messages.viewSupplier,show (30 : Nat) ≠ 27 by omega,
        show (30 : Nat) ≠ 28 by omega,show (30 : Nat) ≠ 29 by omega,
        ite_false,ite_true,eroot,Option.map_some,Option.getD_some]
      unfold codecModelBytes
      rw [epbytes,List.map_append]
      simp only [Array.to_slice,Slice.from_val]
    rw [epJ,ep]
    have sc30 := scalar 30#u8 (by scalar_tac) (by scalar_tac) _ false f30
    change transcript.Transcript.scalar (dig J) ⟨bytesOf (st 30),()⟩ 30#u8 payload false =
      transcript.Transcript.scalar (dig H) ⟨bytesOf (st 30),()⟩ 30#u8 payload false at sc30
    rw [sc30]

#print axioms reached_opening_model_replay
end AspisCampaign.SemanticCode
end
