import AspisCampaignReachedCodePublic

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Ordered reads and every semantic caller outcome replay from the SAME model log. -/
theorem reached_code_semantic_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
        (afterPrefixCode pub () source.2).program =
      eval H (afterPrefixCode pub () source.2).program := by
  obtain ⟨mpub,hpub,hs⟩ := reached_code_samplers ContractNe D pub proof input scratch source image cut H
  let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
    (Messages.rootState (codecModelBytes proof)))
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have root : FinalRows.stateOfBytes source.2.c1_root = Messages.rootState (codecModelBytes proof) := by
    apply Messages.root_state_of_bytes
    exact Parser.packed_parse_path_root ContractNe proof source
      ((Parser.packed_buffered_path_iff ContractNe proof source).mp
        (Parser.allocated_cut_buffered proof scratch source cut))
  obtain ⟨m,parsed,hm,hparse,stored,statement,same⟩ := image
  have em := Option.some.inj (Result.ok_injective (hm.symm.trans hpub))
  have statement' := statement.trans em
  have image' : Stage2.InputImage pub proof input := ⟨mpub,parsed,hpub,hparse,stored,statement',same⟩
  obtain ⟨tail,htail⟩ := model_public_head D pub proof input image' H
  have hq : J (RawTranscriptFrameBytes.publicInit mpub.pubBytes
      (Messages.rootState (codecModelBytes proof))) = initial := by
    apply model_recorded_answer D input H
    rw [htail,statement']
    exact ⟨_,List.mem_cons_self⟩
  have hp : eval J (publicTranscript pub () source.2.c1_root).program =
      eval H (publicTranscript pub () source.2.c1_root).program := by
    rw [code_public_log J pub mpub _ hpub,code_public_log H pub mpub _ hpub,root]
    dsimp only
    rw [hq]
  have hvalue : (publicTranscript pub () source.2.c1_root).run (dig H) =
      .ok (.Ok (reachedState H source.2 initial 0)) := by
    rw [publicTranscript_source,SemanticTranscript.public_transcript_value H pub mpub _ hpub,root]
    rfl
  unfold afterPrefixCode
  simp only [Bind.bind]
  apply reached_eval_bind H J _ _ hp
  intro r hr
  have he := Result.ok_injective (hvalue.symm.trans hr)
  subst r
  simp only [core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_bind H J
  · exact reached_code_beginHead H J initial source.2 _ rfl (fun n hn => (hs n hn).1)
  · intro pair hbegin
    rw [beginSemantic_source] at hbegin
    rcases pair with ⟨r,t⟩
    apply reached_eval_pure H J
    intro cf hcf
    cases r with
    | Err e =>
      have he := Result.ok_injective hcf
      subst cf
      exact pure_code_replay H J _
    | Ok ch =>
      have he := Result.ok_injective hcf
      subst cf
      have ht := reached_begin_next H initial source.2 t ch hbegin
      subst t
      exact reached_code_finish H J initial pub source.2 ch
        (fun n hn => (hs n hn).1) (fun n hn => (hs n hn).2)

#print axioms reached_code_semantic_model_replay
end AspisCampaign.SemanticCode
end
