import AspisPaymentJoin
import AspisPoolWholeProcessStep

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Public Pool wrapper at the PIN SOURCE, concrete verifier graph fixed.
CPI entry uses the seven-meta readonly projection, excluding infos[7].
DirectoryPolicyAt still requires the vault-hint/history/upgrade join. The
frozen deployed Pool ELF is distinct from the pin ELF (Round 16). -/
theorem payment_process_final_step
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (sharedIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (createExecute : SignedCopyOneSemantics) (createPost : SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (verifierPost : InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response) verifierPost)
    (execute : SignedCopyTwoSemantics) (settlementPost : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData settlementPost state))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute settlementPost)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (directoryPolicy : ∀ inputs master vh,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
      Slice.index_usize accounts 0#usize = .ok master →
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      DirectoryPolicyAt sharedIdentity
        (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ∀ pub, inputs.request.public = .Withdrawal pub →
      ∃ p vh layout ready created rt1 rt2 verified image markerAccount payer system markerSeeds planned
        afterMarker b selected vm vi sent returned common statement,
      ∃ (infos : Array solana_account_info.AccountInfo 5#usize), ∃ seeds v d la pa pw le settleTokens back poolBytes,
        pair_forest.prepare_terminal_marker_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program accounts inputs rent runtime = .ok (.Ok (layout,ready,some p,created),rt1) ∧
        pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
        processor.create_pair_forest_nullifier_marker_if_needed_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          runtime program master markerSeeds markerAccount payer system planned rent =
            .ok (.Ok (ready,created),rt1) ∧
        markerSeeds = terminalMarkerSeeds inputs ∧
        Slice.index_usize accounts layout.payer_index = .ok payer ∧
        Slice.index_usize accounts layout.system_program_index = .ok system ∧
        MarkerStage createExecute createPost unsignedPost program master markerAccount payer system
          markerSeeds created before afterMarker ∧
        payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
        payoutDecode b = some (requestPayout inputs.request) ∧ sent.slice.val = b.val ∧
        (ConcreteVerifierAccepts dc lc) {program_id := selected, accounts := vm, data := sent} vi
          (some (selected,returned)) ∧
        verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker = afterMarker ∧
        terminalStatement common inputs.request.public = .ok statement ∧
        aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
          statement verified.authenticated.value = .ok (.Ok ()) ∧
        pair_forest.verify_terminal_v1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          program accounts inputs layout slot () = .ok (.Ok verified,()) ∧
        pair_forest.settle_terminal_withdrawal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          rt1 accounts master layout.token_start (some p) = .ok (.Ok (),rt2) ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          {start := layout.token_start, «end» := Usize.wrapping_add layout.token_start 5#usize} = .ok settleTokens ∧
        vault.exact_withdrawal_transfer_account_infos_v1 settleTokens = .ok (.Ok infos,back) ∧
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
        seeds = terminalSettlementSeeds poolBytes p ∧
        execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
        nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
        pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
        Slice.index_usize accounts 2#usize = .ok la ∧
        (∃ pi pe, Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 3 ∨ pi.val = 4) ∧
          pair_forest.terminal_page_write_v1 layout.page la.key inputs.lane.tree.root
            verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe)) ∧
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
        account_write.write_account_data_v1 la 0#usize le (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
        pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
        account_write.write_account_data_v1 markerAccount 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) = .ok (.Ok ()) ∧
        Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
        let preCpi := verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker
        let afterSettlement := settlementPost p.instruction (Array.to_slice infos) seeds preCpi
        let final := terminalWritePost writePost la pa markerAccount le verified image pw afterSettlement
        preCpi p.vault = before p.vault ∧ preCpi p.destination = before p.destination ∧
        (∀ n, created = some n → n.val = (afterSettlement markerAccount.key).copied_data.deref.val.length) ∧
        (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ markerAccount.key → final key = afterSettlement key) ∧
        AspisPayout.step (fixedPoolIds program sharedIdentity sharedHints)
          (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
          (fun _ => physicalWorld final) id = some (physicalWorld final) := by
  exact terminal_process_final_step findCreate eqContract keyBytes okAnd neContract clone metas before borrow fallback
    sharedIdentity sharedHints createExecute createPost createBoundary createVisible unsignedPost
    createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
    (ConcreteVerifierAccepts dc lc) response verifierBoundary verifierPost verifierFrame execute settlementPost boundary
    visibility frame writePost writeBoundary program accounts data slot rent runtime runtimeOut directoryPolicy h

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @payment_process_final_step
#print axioms payment_process_final_step
end AspisRefine.Payment
