import AspisCampaignReachedLogBind

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

attribute [local irreducible] r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem pure_code_replay {α : Type} (H J : Oracle) (r : Result α) :
    eval J (DigCode.ofResult r).program = eval H (DigCode.ofResult r).program := by
  cases h : r.match with
  | ok a => simp only [DigCode.ofResult,h,DigCode.program,eval]
  | div => simp only [DigCode.ofResult,h,DigCode.program,eval]
  | vis i k => cases i; simp only [DigCode.ofResult,h,DigCode.program,eval]

macro "reached_pure_tail" H:ident J:ident : tactic =>
  `(tactic| repeat' first
    | rfl
    | (simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done])
    | exact pure_code_replay $H $J _
    | (apply reached_eval_pure $H $J; intro a ha)
    | split)

/-- Lift full raw block replay through both literal native sampler wrappers. -/
theorem code_sampler_replay (H J : Oracle) (t : SemanticTranscript.T)
    (vr : r1_wire.ValidatedRecord)
    (hb : eval J (SemanticTranscript.sample_block_validated t vr.row vr.framed).program =
      eval H (SemanticTranscript.sample_block_validated t vr.row vr.framed).program) :
    eval J (semanticValidated t vr).program = eval H (semanticValidated t vr).program ∧
    eval J (circleValidated t vr).program = eval H (circleValidated t vr).program := by
  constructor
  · unfold semanticValidated
    apply reached_eval_pure H J
    intro row hr
    have he := Result.ok_injective hr
    subst row
    split
    · rfl
    · apply reached_eval_pure H J
      intro frame hf
      have he := Result.ok_injective hf
      subst frame
      apply reached_eval_bind H J _ _ hb
      intro pair hp
      reached_pure_tail H J
  · unfold circleValidated
    apply reached_eval_pure H J
    intro row hr
    have he := Result.ok_injective hr
    subst row
    split
    all_goals first
      | rfl
      | (apply reached_eval_pure H J
         intro frame hf
         have he := Result.ok_injective hf
         subst frame
         apply reached_eval_bind H J _ _ hb
         intro pair hp
         reached_pure_tail H J)

/-- Ordered block logs and values at every reached semantic index, including zero. -/
theorem reached_code_samplers
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (Messages.rootState (codecModelBytes proof)))
      let J := replayOracle (SourceObservations.modelRun D input H).1
      ∀ n, n ≤ 26 →
        let t := reachedState H source.2 initial n
        let vr : r1_wire.ValidatedRecord :=
          ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n)⟩
        eval J (semanticValidated t vr).program = eval H (semanticValidated t vr).program ∧
        eval J (circleValidated t vr).program = eval H (circleValidated t vr).program := by
  obtain ⟨mpub,hpub,hs⟩ := native_semantic_row_replay ContractNe D pub proof input scratch source image cut
  obtain ⟨mpub',hpub',ht⟩ := native_record_state_replay ContractNe D pub proof input scratch source image cut
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  subst mpub'
  refine ⟨mpub,hpub,?_⟩
  dsimp only
  intro n hn
  apply code_sampler_replay
  by_cases lo : 1 ≤ n
  · have hr := hs H n lo hn
    have et : nativeRecordTranscript (replayOracle (SourceObservations.modelRun D input H).1)
        mpub proof source.2 n = nativeRecordTranscript H mpub proof source.2 n := by
      unfold nativeRecordTranscript
      rw [ht H n lo hn]
    dsimp only at hr
    change eval _ (SemanticTranscript.sample_block_validated (nativeRecordTranscript _ mpub proof source.2 n) _ _).program =
      eval _ (SemanticTranscript.sample_block_validated (nativeRecordTranscript H mpub proof source.2 n) _ _).program at hr
    rw [et] at hr
    exact hr
  · have hz : n = 0 := by omega
    subst n
    obtain ⟨m,hp,hc⟩ := native_initial_row_covered ContractNe D pub proof input scratch source image cut H
    have ep := Option.some.inj (Result.ok_injective (hp.symm.trans hpub))
    subst m
    apply PinnedProgramAgreement.eval_of_trace_agreement
    intro pair hp
    exact model_recorded_answer D input H pair.1 ⟨pair.2,hc pair hp⟩

#print axioms pure_code_replay
#print axioms code_sampler_replay
#print axioms reached_code_samplers
end AspisCampaign.SemanticCode
end
