import AspisPoolTerminalRequestTransport
import AspisPoolPlannedPayment
import AspisPoolPhysicalSettlement

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Public-handler success implies a physical settlement step and Paid,
on the same decoded request. The physical state argument supplies the SDK
read interpretation and the runtime invocation semantics. The theorem ends
at settlement's post-CPI state; the later account-write stage is reached by
the source trace but is not included in this Paid result. -/
theorem terminal_handler_physical_settlement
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
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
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
  let inst := processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  obtain ⟨inputs,layout,marker,plan,created,rt1,rt2,host1,verified,master,image,
      hload,hprepare,hverify,hm,hsettle,himage,hwrite⟩ :=
    terminal_handler_calls inst _ program accounts data slot rent runtime runtimeOut host hostOut h
  obtain ⟨ma,ca,la,requestBytes,hma,_,_,hdecode,_,hvalidate⟩ :=
    terminal_load_calls program accounts data inputs hload
  have he : ma = master := Result.ok_injective (hma.symm.trans hm)
  subst ma
  obtain ⟨hparse,_,_⟩ := terminal_master_data eqContract (fun key => (before key).copied_data.deref) borrow program master inputs.master hdecode
  have hdir := masterDirectory_parsed (fun key => (before key).copied_data.deref) fallback inputs.master master.key hparse
  refine ⟨inputs,master,hload,hm,congrArg (fun m => m.identity) hdir,?_⟩
  intro pub ht
  obtain ⟨ma,hma,hplan⟩ := prepare_terminal_plan inst program accounts inputs rent runtime rt1
    layout marker plan created hprepare
  have he : ma = master := Result.ok_injective (hma.symm.trans hm)
  subst ma
  obtain ⟨p,hp⟩ := withdrawal_plan_present program accounts master inputs.master inputs.request
    layout.token_start inputs.hints pub plan ht hplan
  rw [hp] at hplan hsettle
  obtain ⟨_,pub',tokens,destination,vh,ht',_,hd,hvh,hidentity⟩ :=
    terminal_plan_calls program accounts master inputs.master inputs.request layout.token_start inputs.hints p hplan
  have he : pub' = pub := PoolV1PairForestTerminalPaymentV1.Withdrawal.inj (ht'.symm.trans ht)
  subst pub'
  have hrequest := loaded_request_transport eqContract keyBytes (fun key => (before key).copied_data.deref) borrow fallback program destination
    master ca la inputs.master inputs.checkpoint inputs.lane inputs.request pub (fun _ => vh)
    ht hdecode hvalidate hd
  have hidentity' : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program master.key
      (masterDirectory (fun key => (before key).copied_data.deref) fallback master.key).identity tokens destination pub.amount
      (some vh) = .ok (.Ok p) := by simpa only [hdir] using hidentity
  obtain ⟨infos,seeds,v,d,hcall,hstep,rowB,paid⟩ := identity_settlement_physical_paid findCreate
    eqContract okAnd metas before borrow execute post boundary visibility frame clone program destination
    (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
    (fun _ => vh) tokens accounts master pub.amount layout.token_start p rt1 rt2 hidentity' hsettle
  exact ⟨p,vh,infos,seeds,v,d,hvh,hcall,hrequest ▸ hstep,rowB,hrequest ▸ paid⟩

#print axioms terminal_handler_physical_settlement
end AspisRefine.Pool
