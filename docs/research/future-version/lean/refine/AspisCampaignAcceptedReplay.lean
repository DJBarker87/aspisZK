import AspisCampaignAcceptedTailReplay

/-! Round 18. Accepted emitted runs only, off the unchanged GLOBAL collision
event. Rejected observations, R9-INPUT-TOTAL and the joined theorem are excluded. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- After query/rho, Prepared finishes with pure arithmetic. The digest
parameter is unused by this emitted continuation. -/
theorem after_caller_query_digest_independent
    (H J : Oracle) (g : Join.G) (r : CallerQueryOut) :
    afterCallerQuery (dig J) g r = afterCallerQuery (dig H) g r := by
  cases r with
  | Err e => rfl
  | Ok v => rcases v with ⟨v,sem,o,q⟩; rfl

/-- All prepare results replay through the query cut. Only the final-check
continuation requires accepted-run collision reasoning. -/
theorem prepare_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (admitted : Parser.PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    verifier.candidate.one_tx.prepare_packed (dig J) pub proof () .NONE
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) =
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
  dsimp only
  rw [caller_query_source_cut ContractNe _ pub proof input image,
    caller_query_source_cut ContractNe _ pub proof input image,
    (reached_verifier_query_rho_model_replay ContractNe ContractMap D pub proof input admitted image .NONE H).2.1]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  exact after_caller_query_digest_independent H _ _ r

/-- THE accepted-run replay: every remaining implementation premise is a
named external contract or the brief's admitted InputImage / emitted-success
domain. No authentication, query alignment or local collision premise occurs.
The completion is of THIS item's same complete model log. -/
theorem accepted_verifier_replay_off_global_collision
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (s : Observed.Strategy) (Q k : Nat)
    (budget : Observed.Budget D s Q k) (H : Oracle) (item : Submission)
    (mem : item ∈ (eval H (Observed.run D s [])).2.2)
    (pub : SourcePublic) (proof : Slice U8)
    (admitted : Parser.PackedCallerAdmitted proof) (image : Stage2.InputImage pub proof item.input)
    (accept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()))
    (clean : ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
      (eval H (Observed.run D s []))) :
    let J := replayOracle (SourceObservations.modelRun D item.input H).1
    verifier.candidate.one_tx.verify_hooked (dig J) pub proof () .NONE =
      verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE := by
  dsimp only
  obtain ⟨mpub,parsed,p,g,q,i,ctx,merkle,subset,_⟩ :=
    accepted_collision_global ContractNe ContractMap ContractAny D s Q k budget H item mem pub proof image accept
  have noDup : ¬ Collision.LeafDupColl H parsed q := fun h => clean (subset h)
  obtain ⟨mpub',parsed',p',g',q',i',ctx',guard,_⟩ :=
    accepted_merkle_context ContractNe ContractMap ContractAny D pub proof item.input image H accept
  have em : mpub' = mpub := Option.some.inj (Result.ok_injective (ctx'.1.symm.trans ctx.1))
  have ep : parsed' = parsed := Option.some.inj (ctx'.2.1.symm.trans ctx.2.1)
  rw [em,ep] at guard
  obtain ⟨_,p'',g'',hp,ht⟩ := Parser.verify_success_prepare (dig H) pub proof () .NONE accept
  have hpg := Prod.mk.inj (Result.ok_injective (hp.symm.trans ctx.2.2.1))
  have hpe : p'' = p := core.result.Result.Ok.inj hpg.1
  rw [hpe,hpg.2] at ht
  have tail := context_accepted_tail_replay ContractNe ContractMap ContractAny ContractUnwrap D pub proof item.input image
    H mpub parsed p g q i ctx guard merkle noDup ht
  rw [admitted_decision_cut _ pub proof .NONE admitted,admitted_decision_cut _ pub proof .NONE admitted,
    prepare_model_replay ContractNe ContractMap D pub proof item.input admitted image H,ctx.2.2.1]
  simp only [bind_ok,finishPrepare,core.result.Result.Insts.CoreOpsTry.branch]
  simp only [bind_ok]
  exact tail

/-- Post-query replay through the literal final decision on accepted runs,
using the same H-prefix on both sides and the model-log completion in the
entire suffix on the left. The rejected-run branch is not quantified here. -/
theorem accepted_post_query_replay_off_global_collision
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (s : Observed.Strategy) (Q k : Nat)
    (budget : Observed.Budget D s Q k) (H : Oracle) (item : Submission)
    (mem : item ∈ (eval H (Observed.run D s [])).2.2)
    (pub : SourcePublic) (proof : Slice U8)
    (admitted : Parser.PackedCallerAdmitted proof) (image : Stage2.InputImage pub proof item.input)
    (accept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()))
    (clean : ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
      (eval H (Observed.run D s []))) :
    let J := replayOracle (SourceObservations.modelRun D item.input H).1
    (callerQueryPrefix (dig H) pub proof .NONE >>= afterQueryDecision (dig J) pub proof .NONE) =
      (callerQueryPrefix (dig H) pub proof .NONE >>= afterQueryDecision (dig H) pub proof .NONE) := by
  have full := accepted_verifier_replay_off_global_collision ContractNe ContractMap ContractAny ContractUnwrap
    D s Q k budget H item mem pub proof admitted image accept clean
  dsimp only at full ⊢
  rw [verifier_query_final_decision_cut ContractNe _ pub proof item.input admitted image .NONE,
    verifier_query_final_decision_cut ContractNe _ pub proof item.input admitted image .NONE,
    (reached_verifier_query_rho_model_replay ContractNe ContractMap D pub proof item.input admitted image .NONE H).2.1] at full
  exact full

set_option pp.fullNames true
#check @after_caller_query_digest_independent
#print axioms after_caller_query_digest_independent
#check @prepare_model_replay
#print axioms prepare_model_replay
#check @accepted_verifier_replay_off_global_collision
#print axioms accepted_verifier_replay_off_global_collision
#check @accepted_post_query_replay_off_global_collision
#print axioms accepted_post_query_replay_off_global_collision
end AspisCampaign.SemanticCode
end
