import AspisCampaignQueryVerifierPrefix
import AspisAcceptanceFinalStages

/-! Exact source continuation through the final decision. This is a control-flow
cut, not a replay theorem for the post-query digest calls. In particular, the
digest argument of the suffix is retained explicitly. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe

abbrev DecisionOut := core.result.Result Unit verifier.Error

/-- Consume the complete prepare result, including its returned scratch array.
P1-PARSE supplies the remaining literal verifier stages through Merkle and the
final return. No successful prepare, fold, certificate or Merkle is assumed. -/
def finishPrepare (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (out : PrepareOut) : Result DecisionOut := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch out.1
  match cf with
  | .Continue p => Parser.joinGeometry inst pub proof () hook out.2 p
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame verifier.Error) residual

/-- Literal complete continuation after query/rho. The source final-certificate
and terminal equations remain those of P1-PARSE, with all partial outcomes. -/
def afterQueryDecision (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (r : CallerQueryOut) : Result DecisionOut := do
  let out ← afterCallerQuery inst
    (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) r
  finishPrepare inst pub proof hook out

/-- The admitted header/scan branch reaches exactly the retained prepare
continuation on every result, not merely on accepted executions. -/
theorem admitted_decision_cut (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (admitted : Parser.PackedCallerAdmitted proof) :
    verifier.candidate.one_tx.verify_hooked inst pub proof () hook =
      (verifier.candidate.one_tx.prepare_packed inst pub proof () hook
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) >>=
          finishPrepare inst pub proof hook) := by
  rcases admitted with ⟨header,scan⟩
  rw [Parser.verify_hooked_stages]
  unfold Parser.verifyHookedStages
  rw [header]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  unfold Parser.joinScan
  rw [scan]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  unfold Parser.joinPrepare finishPrepare
  simp only [verifier.candidate.one_tx.Hook.note,bind_ok]
  rfl

/-- Full native result cut on the requested domain. This retains the suffix's
original oracle: replacing it by the model-log completion is a separate,
unproved coverage obligation and is deliberately not a premise here. -/
theorem verifier_query_final_decision_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : SourcePublic) (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (admitted : Parser.PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) :
    verifier.candidate.one_tx.verify_hooked inst pub proof () hook =
      (callerQueryPrefix inst pub proof hook >>= afterQueryDecision inst pub proof hook) := by
  rw [admitted_decision_cut inst pub proof hook admitted,
    caller_query_source_cut ContractNe inst pub proof input image hook]
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc]
  rfl

/-- What round 15 actually permits at the complete-result cut: replace the
prefix oracle by the model-log completion, retaining the original suffix
oracle. This is NOT complete verifier replay from the model log. -/
theorem decision_cut_at_model_prefix
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : AspisR1.LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (admitted : Parser.PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    verifier.candidate.one_tx.verify_hooked (dig H) pub proof () hook =
      (callerQueryPrefix (dig J) pub proof hook >>=
        afterQueryDecision (dig H) pub proof hook) := by
  dsimp only
  rw [verifier_query_final_decision_cut ContractNe (dig H) pub proof input admitted image hook,
    (reached_verifier_query_rho_model_replay ContractNe ContractMap D pub proof input
      admitted image hook H).2.1]

set_option pp.fullNames true
#check @admitted_decision_cut
#print axioms admitted_decision_cut
#check @verifier_query_final_decision_cut
#print axioms verifier_query_final_decision_cut
#check @decision_cut_at_model_prefix
#print axioms decision_cut_at_model_prefix
end AspisCampaign.SemanticCode
end
