import AspisDigContextQueries
import AspisFinalContextState

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
attribute [local irreducible] causalState Q22SamplerProgram.challengeRun

/-- State projection of DIG's actual query/rho tail, retained in addition to
its published query/rho value projections. -/
theorem prepared_end_saved_state
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (v : verifier.View)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v ⟨bytesOf s,()⟩ 31#u8
      gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    let qr := (Q22SamplerProgram.challengeRun H
      (H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message)))).2
    out.state = bytesOf (step H (H (RawTranscriptFrameBytes.absorb qr.2 32
      (FinalRows.framed (Array.to_slice (Aeneas.Std.Array.empty U8)))))).2 := by
  dsimp only
  obtain ⟨r,st,hr,hm,hst⟩ := Transcript.queries_model ContractMap H s 31#u8 (by decide) v.final_message
  unfold Relation.preparedSampleEnd at h
  rw [hr] at h
  cases r with
  | Err e => simp [Transcript.queryFinishValue,bind_ok] at h
  | Ok qs =>
    simp only [Transcript.queryFinishValue,bind_ok] at h
    obtain ⟨⟨rho,t⟩,hrho,hout⟩ := Relation.bind_ok_inv _ _ _ h
    have he := Result.ok_injective hout
    cases he
    have hv := Transcript.scalar_k_model H st 32#u8 (by decide)
      (Array.to_slice (Aeneas.Std.Array.empty U8))
    have erow : U8.wrapping_add 31#u8 1#u8 = 32#u8 := by decide
    rw [erow] at hrho
    rw [hrho] at hv
    simp only [bind_tc_eq,bind_ok,Result.ok.injEq,Prod.mk.injEq] at hv
    have hst' : st = (Q22SamplerProgram.challengeRun H
      (H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message)))).2.2 := by
      simpa only [FinalRows.framed,show (31#u8).val = 31 from rfl] using hst
    rw [← hst']
    simpa only [FinalRows.framed,show (32#u8).val = 32 from rfl] using congrArg (fun t : Transcript.T => t.state) hv.2

/-- The actual Prepared producer saves the post-row-32 causal continuation. -/
theorem prepared_model_saved_state
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize) (p : verifier.Prepared)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p,g)) :
    p.state = bytesOf (rhoTail H mpub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source)).2 := by
  obtain ⟨out,hs,_,_,estate⟩ := prepared_new_sampler_fields H sem source.1 scratch g p h
  obtain ⟨gamma,kappa,alpha0,alpha1,ht⟩ := prepared_samples_causal_tail
    ContractNe D X H pub mpub proof source sem out hpub hsource hsem hs
  have hend := prepared_end_saved_state ContractMap H
    (causalState H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) 31)
    source.1 gamma kappa alpha0 alpha1 out ht
  dsimp only at hend
  have f31 := packed_viewSupplier_bytes ContractNe D X mpub proof source H hsource 31 (by omega) (by omega)
  have f32 := packed_viewSupplier_bytes ContractNe D X mpub proof source H hsource 32 (by omega) (by omega)
  simp only [viewSupplier,show (31:Nat)≠27 by omega,show (31:Nat)≠28 by omega,
    show (31:Nat)≠29 by omega,show (31:Nat)≠30 by omega,ite_false,ite_true] at f31
  simp only [viewSupplier,show (32:Nat)≠27 by omega,show (32:Nat)≠28 by omega,
    show (32:Nat)≠29 by omega,show (32:Nat)≠30 by omega,show (32:Nat)≠31 by omega,ite_false] at f32
  have nf31 := (native_frame source.1.final_message).trans f31
  have nf32 : FinalRows.framed (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      rowBytes (storedView (codecModelBytes proof) (Parser.abstractPackedParsed proof source)) 32 := by
    rw [native_frame]
    exact f32
  rw [nf31,nf32] at hend
  simpa only [estate,rhoTail,queryTail] using hend

/-- Exact guarded native saved-state/rho identification. DIG's named readers
are instantiated at the actual source and their input witness is identified by
Context's two readers; state equality is proved from the same causal tail. -/
theorem context_saved_state_rho
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    p.state = bytesOf i.state32 ∧ absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho := by
  obtain ⟨source,sem,hsource,ha,hsem,hp⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i ctx
  have fields := (input_fields _ _ _ _ ctx.2.2.2.2).1
  have hpublic : ∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded := by
    refine ⟨i.decoded,?_⟩
    simpa only [AspisOneTx.take33,transcript_statement] using fields.1
  obtain ⟨_,q',i',hq',hi',_,_,_,_,erho⟩ := DigFact_readers ContractNe ContractMap D X H pub mpub proof parsed
    source sem _ g p ctx.1 hpublic hsource ha hsem hp
  have eq : q' = q := Option.some.inj (hq'.symm.trans ctx.2.2.2.1)
  subst q'
  have ei : i' = i := Option.some.inj (hi'.symm.trans ctx.2.2.2.2)
  subst i'
  refine ⟨?_,erho⟩
  have estate := prepared_model_saved_state ContractNe ContractMap D X H pub mpub proof source sem _ g p
    ctx.1 hsource hsem hp
  rw [ha] at estate
  have he32 := rho_entry D X mpub (codecModelBytes proof) parsed H
    (parsed_row_bounds _ _ ctx.2.1) 33 (by omega)
  have fi32 := fields.2.2.1
  rw [take33_transcript40,he32] at fi32
  have es := congrArg (fun mc : RawCutTranscriptRun.ErasedMessage × LiteralTranscript.Challenge => mc.2.2)
    (Option.some.inj fi32)
  exact estate.trans (congrArg bytesOf es)

#print axioms prepared_end_saved_state
#print axioms prepared_model_saved_state
#print axioms context_saved_state_rho
end AspisRefine.Messages
end
