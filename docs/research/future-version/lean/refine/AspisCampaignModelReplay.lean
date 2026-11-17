import AspisCampaignPrepareCode
import AspisCampaignSourceObservations
import AspisDigPublicState
import AspisDigPackedValues

/-! Replay facts for the SAME completed model run. The public initializer is
connected on an InputImage and the existing P1 allocated parser cut. This
module does not claim coverage for the rest of semantic/Prepared. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable

/-- The completion reconstructs the complete model log AND verdict, even on
rejection. No source-log coverage premise is used. -/
theorem model_run_replay (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle) :
    SourceObservations.modelRun D input
      (replayOracle (SourceObservations.modelRun D input H).1) =
      SourceObservations.modelRun D input H := by
  exact program_replay _ H

/-- Every actually recorded model answer is preserved by its completion. -/
theorem model_recorded_answer (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle)
    (q : Bytes) (hq : ∃ answer, (q,answer) ∈ (SourceObservations.modelRun D input H).1) :
    replayOracle (SourceObservations.modelRun D input H).1 q = H q := by
  unfold replayOracle
  rw [dif_pos hq]
  exact (recorded_answers _ H _ (Classical.choose_spec hq)).symm

/-- The model really reads the public initialization frame first. The image
relation fixes the submitted root and public bytes, without fixing a verdict. -/
theorem model_public_head (D : LiteralByteProtocol.Decoder)
    (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle) :
    ∃ tail, (SourceObservations.modelRun D input H).1 =
      (RawTranscriptFrameBytes.publicInit input.statement.pubBytes
        (Messages.rootState (codecModelBytes proof)),
       H (RawTranscriptFrameBytes.publicInit input.statement.pubBytes
        (Messages.rootState (codecModelBytes proof)))) :: tail := by
  obtain ⟨mpub,parsed,hpub,hparse,hstored,hstatement,hsame⟩ := image
  have hm : LiteralTranscript.erase (input.proof 0) =
      .initial (Messages.rootState (codecModelBytes proof)) := by
    simpa only [Messages.baseMsgs, ite_true, LiteralTranscript.erase] using hsame 0 (by omega)
  unfold SourceObservations.modelRun AspisR33.HitMass.verifier AspisR33.Decision.verifier
  rw [eval_bind, AspisR33.rowsR33, eval_bind]
  rw [AspisR33.message_off33 D _ _ _ 0 _ (by omega)]
  change ∃ tail, ((eval H (LiteralByteSampler.samp 0 _ (input.proof 0)).toProgram).1 ++ _) ++ _ = _
  rw [← Operations.row_eq]
  simp only [Operations.row, hm, eval, List.cons_append]
  exact ⟨_,rfl⟩

/-- All outcomes of the emitted public initializer replay from the SAME model
run. Its success follows from the byte-image relation; it is not assumed for
semantic verification, Prepared, or the enclosing verifier. P1 supplies root
preservation on its existing allocated cut. -/
theorem public_transcript_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    r1_semantic.public_transcript (dig H) pub () source.2.c1_root =
      r1_semantic.public_transcript
        (dig (replayOracle (SourceObservations.modelRun D input H).1))
        pub () source.2.c1_root := by
  obtain ⟨mpub,parsed,hpub,hparse,hstored,hstatement,hsame⟩ := image
  have hroot : FinalRows.stateOfBytes source.2.c1_root =
      Messages.rootState (codecModelBytes proof) := by
    apply Messages.root_state_of_bytes
    exact Parser.packed_parse_path_root ContractNe proof source
      ((Parser.packed_buffered_path_iff ContractNe proof source).mp
        (Parser.allocated_cut_buffered proof scratch source cut))
  rw [SemanticTranscript.public_transcript_value H pub mpub _ hpub,
    SemanticTranscript.public_transcript_value _ pub mpub _ hpub, hroot]
  have image' : Stage2.InputImage pub proof input :=
    ⟨mpub,parsed,hpub,hparse,hstored,hstatement,hsame⟩
  obtain ⟨tail,htail⟩ := model_public_head D pub proof input image' H
  have hq : ∃ answer,
      (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (Messages.rootState (codecModelBytes proof)),answer) ∈
        (SourceObservations.modelRun D input H).1 := by
    rw [htail,hstatement]
    exact ⟨_,List.mem_cons_self⟩
  rw [model_recorded_answer D input H _ hq]

set_option pp.fullNames true
set_option pp.universes true
#check @model_run_replay
#print axioms model_run_replay
#check @model_recorded_answer
#print axioms model_recorded_answer
#check @model_public_head
#print axioms model_public_head
#check @public_transcript_model_replay
#print axioms public_transcript_model_replay
end AspisCampaign.SemanticCode
end
