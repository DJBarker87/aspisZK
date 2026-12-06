import AspisPoolPlanWorld

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- A successful identity-plan/concrete-settlement pair computes the unchanged
payout model step, on the parsed pre/post data interpretations and a fixed
identity/bump directory. The callee function is the constant extension of
this one observed execution's post-state; only its value at the pre-state is
used by step. Reads are identified with that state by the copy-visibility
contract, not by a hypothesis of DeltaOk or of the model step.

This is a local source-to-model trace theorem. Directory authentication,
terminal-request transport and the writable-set frame are separate caller /
runtime obligations; no public-handler or composed-security closure follows. -/
theorem identity_settlement_step
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (planningAccounts accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (amount : U32) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (hp : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program master.key (identity master.key)
      planningAccounts destination amount (some (hints master.key)) = .ok (.Ok p))
    (hs : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime accounts master start (some (.Spl p)) = .ok (.Ok (),runtimeOut)) :
    ∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.step (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount unit.val)
        (payoutPlan p).keys (worldOfData preData)
        (fun _ => worldOfData (postData p.instruction (Array.to_slice infos) seeds)) id =
        some (worldOfData (postData p.instruction (Array.to_slice infos) seeds)) := by
  have hplan := identity_plan_model findCreate eqContract okAnd preData borrowBytes program master.key
    destination identity hints planningAccounts amount p hp
  obtain ⟨unit,hunit,hplan⟩ := hplan
  obtain ⟨infos,seeds,v,d,hcall,hdelta⟩ :=
    settle_delta_runtime_world executeAndCopy postData boundary visibility clone eqContract
      runtime runtimeOut accounts master start p hs
  refine ⟨unit,hunit,infos,seeds,v,d,hcall,?_⟩
  simp only [AspisPayout.step,hplan,id_eq,hdelta,ite_true]

#print axioms identity_settlement_step
end AspisRefine.Pool
