import AspisPoolStepWorld
import AspisPoolPhysicalFrame
import AspisPoolInstructionFrame

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Data projection of a physical invocation on its supplied pre-state. -/
def physicalPostData (post : SignedInvocationPostState) (before : PhysicalAccountState) :
    InvocationPostData := fun instruction infos seeds key =>
  (post instruction infos seeds before key).copied_data.deref

/-- Concrete settlement on a physical account-state interpretation: the
unchanged model step and its Paid conclusion, including the derived RowB.
This is at the identity-planner/settlement boundary. Binding its before-state
to the public handler across marker creation and later writes is separate. -/
theorem identity_settlement_physical_paid
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData post before))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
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
      execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.step (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount unit.val)
        (payoutPlan p).keys (physicalWorld before)
        (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
        some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) ∧
      AspisPayout.RowB (payoutPlan p).keys
        (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
        (physicalWorld before) ∧
      AspisPayout.Paid (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount unit.val)
        (payoutPlan p).keys (physicalWorld before)
        (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) := by
  obtain ⟨unit,hunit,infos,seeds,v,d,hcall,hstep⟩ := identity_settlement_step findCreate eqContract okAnd
    (fun key => (before key).copied_data.deref) borrow execute (physicalPostData post before)
    boundary visibility clone program destination identity hints planningAccounts accounts master amount
    start p runtime runtimeOut hp hs
  change AspisPayout.step _ _ _ (physicalWorld before)
    (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
    some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) at hstep
  have writable := identity_plan_writable eqContract metas program master.key destination
    (identity master.key) planningAccounts amount (some (hints master.key)) p hp
  have rowB : AspisPayout.RowB (payoutPlan p).keys
      (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
      (physicalWorld before) := by
    intro key hv hd
    have hn : ¬ instructionWritable p.instruction key := by
      intro hw
      rcases (writable key).mp hw with h | h
      · exact hv h
      · exact hd h
    exact (cpi_physical_frame execute post frame p.instruction (Array.to_slice infos) seeds
      0#usize 2#usize v d before hcall key hn).2
  refine ⟨unit,hunit,infos,seeds,v,d,hcall,hstep,rowB,?_⟩
  exact AspisPayout.step_paid _ _ _ _ _ _ id ⟨rfl,rfl⟩ rowB hstep

#print axioms identity_settlement_physical_paid
end AspisRefine.Pool
