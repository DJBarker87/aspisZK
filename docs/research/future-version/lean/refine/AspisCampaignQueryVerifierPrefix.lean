import AspisCampaignQueryCaller

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1

/-- Round 15: every outcome on the admitted InputImage branch replays the
literal verifier prefix through query/rho from the same complete model log.
The later source continuation is factored exactly, without a replay claim. -/
theorem reached_verifier_query_rho_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (admitted : Parser.PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (callerQueryCode pub proof hook).program = eval H (callerQueryCode pub proof hook).program ∧
      callerQueryPrefix (dig J) pub proof hook = callerQueryPrefix (dig H) pub proof hook ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H ∧
      ∀ g : Array aspis_core.field.wide_exact.WideExact 29#usize,
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
          (callerQueryPrefix (dig H) pub proof hook >>= afterCallerQuery (dig H) g) := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have he : eval J (callerQueryCode pub proof hook).program =
      eval H (callerQueryCode pub proof hook).program := by
    unfold callerQueryCode
    apply reached_eval_bind H J
    · exact (reached_verifier_model_prefix_replay ContractNe D pub proof input admitted image hook H).1
    · intro r hr
      rw [callerCode_source] at hr
      cases r with
      | Err e => exact query_done_replay H J _
      | Ok pair =>
        rcases pair with ⟨v,sem,o⟩
        obtain ⟨scratch,source,cut,hv,hsem,hopen⟩ :=
          caller_prefix_reached ContractNe pub proof input image hook H v sem o hr
        apply reached_eval_bind H J
        · rw [← hv]
          exact reached_query_rho_replay ContractNe ContractMap D pub proof input scratch source image cut H sem hsem o hopen
        · intro q hq
          exact query_done_replay H J _
  refine ⟨he,?_,model_run_replay D input H,?_⟩
  · have hv := congrArg Prod.snd he
    simpa only [DigCode.eval_value,callerQueryCode_source] using hv
  · intro g
    exact caller_query_source_cut ContractNe (dig H) pub proof input image hook g

set_option pp.fullNames true
#check @reached_verifier_query_rho_model_replay
#print axioms reached_verifier_query_rho_model_replay
end AspisCampaign.SemanticCode
end
