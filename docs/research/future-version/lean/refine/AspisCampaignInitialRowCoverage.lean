import AspisCampaignNativeRowCoverage

/-! Row zero has a public initialization followed by the fixed empty native
record. Its full four-read model log covers the three native record reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

theorem model_initial_row_log (D : LiteralByteProtocol.Decoder)
    (pub : SourcePublic) (proof : Slice U8) (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
        input.statement input.proof 0).toProgram).1 =
        let q := RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (Messages.rootState (codecModelBytes proof))
        let z := H q
        let a := H (RawTranscriptFrameBytes.rowZero z)
        [(q,z), (RawTranscriptFrameBytes.rowZero z,a),
          (squeeze (bytes a),H (squeeze (bytes a))),
          (AspisV8R19.DuplexFrames.advance (bytes a),
            H (AspisV8R19.DuplexFrames.advance (bytes a)))] := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  refine ⟨mpub,hpub,?_⟩
  have hm : LiteralTranscript.erase (input.proof 0) =
      .initial (Messages.rootState (codecModelBytes proof)) := by
    simpa only [Messages.baseMsgs,ite_true,LiteralTranscript.erase] using same 0 (by omega)
  change (eval H ((AspisR33.pr D).samp 0 _
    ((AspisR33.pr D).msg input.stored input.proof 0 _)).toProgram).1 = _
  rw [AspisR33.message_off33 D _ _ _ 0 _ (by omega)]
  change (eval H (LiteralByteSampler.samp 0 _ (input.proof 0)).toProgram).1 = _
  rw [← Operations.row_eq]
  simp only [Operations.row,hm,Operations.plain,eval,
    AspisR33.transcriptR33,statement]

theorem native_initial_row_covered
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ pair ∈ (eval H (SemanticTranscript.sample_block_validated
        ⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (Messages.rootState (codecModelBytes proof)))),(),0#u8⟩
        0#u8 (SemanticTranscript.recordAt source.2 0#u8)).program).1,
        pair ∈ (SourceObservations.modelRun D input H).1 := by
  obtain ⟨mpub,hpub,hlog⟩ := model_initial_row_log D pub proof input image H
  refine ⟨mpub,hpub,?_⟩
  have hp := Messages.packed_parsed ContractNe proof source
    (Parser.allocated_cut_buffered proof scratch source cut)
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Messages.prefixParsed (codecModelBytes proof) source.2) := hp
  have hz := Messages.parsed_zero _ _ hp'
  rw [native_block_log,if_pos rfl,SemanticTranscript.recordAt_bytes]
  change ((source.2.records.val.map codecModelBytes)[0]?).getD [] = PublicInitFrame.emptyRecord at hz
  simp only [show (0#u8).val = 0 from rfl]
  rw [hz]
  intro pair hpair
  apply model_chain_log_covered D input H 0 (by omega) pair
  rw [hlog]
  apply List.mem_cons_of_mem
  exact hpair

set_option pp.fullNames true
set_option pp.universes true
#check @model_initial_row_log
#print axioms model_initial_row_log
#check @native_initial_row_covered
#print axioms native_initial_row_covered
end AspisCampaign.SemanticCode
end
