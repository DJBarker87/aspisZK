import AspisPoolHandlerPhysicalSettlement

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Public terminal wrapper, with the concrete verifier host, inherits the
settlement-point physical step/Paid theorem. No final-write state is claimed. -/
theorem terminal_process_physical_settlement
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute (physicalPostData post before))
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      (masterDirectory (fun key => (before key).copied_data.deref) fallback master.key).identity = inputs.master.identity ∧
      (∀ pub, inputs.request.public = .Withdrawal pub →
        ∃ (p : vault.LegacyWithdrawalTransferPlanV1) (vh : vault.VaultBumpHintsV1)
          (infos : Array solana_account_info.AccountInfo 5#usize)
          (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
          pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
          execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
          AspisPayout.step
            (fixedPoolIds program (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
            some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) ∧
          AspisPayout.RowB (payoutPlan p).keys
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
            (physicalWorld before) ∧
          AspisPayout.Paid
            (fixedPoolIds program
              (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (physicalWorld (post p.instruction (Array.to_slice infos) seeds before))) := by
  obtain ⟨hostOut,hhost⟩ := terminal_process_call _ program accounts data slot rent runtime runtimeOut h
  exact terminal_handler_physical_settlement findCreate eqContract keyBytes okAnd before borrow fallback
    execute post metas frame boundary visibility clone program accounts data slot rent runtime runtimeOut
    () hostOut hhost

#print axioms terminal_process_physical_settlement
end AspisRefine.Pool
