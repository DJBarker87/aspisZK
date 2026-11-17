import AspisCampaignReachedFinish

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

/-- Complete reached semantic caller, reconstructed from the same model log.
No semantic-success antecedent is assumed. -/
theorem reached_semantic_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    Parser.semanticAfterPrefix (dig (replayOracle (SourceObservations.modelRun D input H).1)) pub () source.2 =
      Parser.semanticAfterPrefix (dig H) pub () source.2 := by
  obtain ⟨mpub,hpub,hs⟩ := reached_samplers ContractNe D pub proof input scratch source image cut H
  let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
    (Messages.rootState (codecModelBytes proof)))
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have root : FinalRows.stateOfBytes source.2.c1_root = Messages.rootState (codecModelBytes proof) := by
    apply Messages.root_state_of_bytes
    exact Parser.packed_parse_path_root ContractNe proof source
      ((Parser.packed_buffered_path_iff ContractNe proof source).mp
        (Parser.allocated_cut_buffered proof scratch source cut))
  have hp := public_transcript_model_replay ContractNe D pub proof input scratch source image cut H
  unfold Parser.semanticAfterPrefix
  rw [← hp,SemanticTranscript.public_transcript_value H pub mpub _ hpub,root]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  change Aeneas.Std.bind (r1_wire.begin (dig J) source.2 (reachedState H source.2 initial 0)) _ =
    Aeneas.Std.bind (r1_wire.begin (dig H) source.2 (reachedState H source.2 initial 0)) _
  have hb := reached_begin H J initial source.2 (fun n hn => (hs n hn).1)
  rw [hb]
  apply reached_bind
  intro pair hbegin
  rcases pair with ⟨r,t⟩
  simp only [uncurry]
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok ch =>
    have ht := reached_begin_next H initial source.2 t ch hbegin
    subst t
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    exact reached_finish H J initial pub source.2 ch
      (fun n hn => (hs n hn).1) (fun n hn => (hs n hn).2)

#print axioms reached_semantic_model_replay
end AspisCampaign.SemanticCode
end
