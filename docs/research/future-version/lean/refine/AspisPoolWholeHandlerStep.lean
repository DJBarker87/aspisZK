import AspisPoolHandlerExactCalls
import AspisPoolCopiedDeltaPhysical
import AspisPoolWriteKeyDisjoint
import AspisPoolMarkerStage
import AspisPoolWriteTraceApply
import AspisPoolVerifierPhysical
import AspisPoolTerminalRequestTransport
import AspisPoolDirectoryScope
import AspisPoolPlannedPayment
import AspisPoolPhysicalSettlement

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Successful deployed terminal handler, withdrawal branch, through every
physical write. VerifierAccepts remains a variable; directory coherence is the
explicit caller policy below. This proves step, not a verifier payment join
or a whole-handler Paid.others assertion about non-token state. -/
theorem terminal_handler_final_step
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
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierPost : InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifierPost)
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
    (hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (directoryPolicy : ∀ inputs master vh,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
      Slice.index_usize accounts 0#usize = .ok master →
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      DirectoryPolicyAt sharedIdentity
        (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime () = .ok (.Ok (),runtimeOut,hostOut)) :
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
        VerifierAccepts {program_id := selected, accounts := vm, data := sent} vi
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
  let inst := processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  obtain ⟨inputs,layout,ready,plan,created,rt1,rt2,host1,verified,master,image,
      hload,hprepare,hverify,hm,hsettle,himage,hwrite⟩ :=
    terminal_handler_calls inst _ program accounts data slot rent runtime runtimeOut () hostOut h
  cases host1
  refine ⟨inputs,master,hload,hm,?_⟩
  intro pub ht
  obtain ⟨mc,ma,payer,system,planned,hmc,hma,hpayer,hsystem,hplan,hmake⟩ :=
    prepare_terminal_creation_exact inst program accounts inputs rent runtime rt1 layout ready plan created hprepare
  let markerSeeds := terminalMarkerSeeds inputs
  have em := Result.ok_injective (hmc.symm.trans hm)
  subst mc
  obtain ⟨p,hpresent⟩ := withdrawal_plan_present program accounts master inputs.master inputs.request
    layout.token_start inputs.hints pub plan ht hplan
  rw [hpresent] at hprepare hplan hsettle
  have hLayout := prepare_layout_call inst program accounts inputs rent runtime rt1 layout ready (some p) created hprepare
  obtain ⟨hunique,hmarker,hpayerIndex,htoken,pageShape⟩ :=
    spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.hints layout hLayout
  obtain ⟨afterMarker,hstage,creationFrame,creationShortcut,creationNone⟩ := marker_stage_thread
    clone createExecute createBoundary createPost createVisible unsignedPost createMeta allocateMeta assignMeta
    transferMeta unsignedFrame signedFrame createFrame before runtime rt1 program master ma payer system
    markerSeeds planned ready rent created hmake
  obtain ⟨_,b,selected,vm,vi,sent,returned,common,statement,hencode,hdecode,hbytes,hinvoke,haccept,hreadonly,hstatement,hresult⟩ :=
    terminal_verifier_physical VerifierAccepts response verifierBoundary verifierPost verifierFrame metas
      afterMarker eqContract neContract program accounts inputs layout slot () () verified hverify
  let preCpi := verifierPost {program_id := selected,accounts := vm,data := sent} vi afterMarker
  have preEq : preCpi = afterMarker := hreadonly
  obtain ⟨_,pub',tokens,destination,vh,ht',hrange,hdestination,hvh,hidentity⟩ :=
    terminal_plan_calls program accounts master inputs.master inputs.request layout.token_start inputs.hints p hplan
  have ep := PoolV1PairForestTerminalPaymentV1.Withdrawal.inj (ht'.symm.trans ht)
  subst pub'
  obtain ⟨ma0,ca,la0,requestBytes,hma0,_,_,hmasterDecode,_,hvalidate⟩ := terminal_load_calls program accounts data inputs hload
  have em := Result.ok_injective (hma0.symm.trans hm)
  subst ma0
  obtain ⟨hparse,_,_⟩ := terminal_master_data eqContract (fun key => (before key).copied_data.deref)
    borrow program master inputs.master hmasterDecode
  have hdir := masterDirectory_parsed (fun key => (before key).copied_data.deref) fallback inputs.master master.key hparse
  let localIdentity := fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity
  have hidentity' : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program master.key
      (localIdentity master.key) tokens destination pub.amount (some vh) = .ok (.Ok p) := by
    simpa only [localIdentity,hdir] using hidentity
  have policy := directoryPolicy inputs master vh hload hm hvh
  have modelPlan := identity_plan_shared_model findCreate eqContract okAnd (fun key => (before key).copied_data.deref)
    borrow program master.key destination sharedIdentity localIdentity sharedHints (fun _ => vh) policy
    tokens pub.amount p hidentity'
  have requestLocal := loaded_request_transport eqContract keyBytes (fun key => (before key).copied_data.deref)
    borrow fallback program destination master ca la0 inputs.master inputs.checkpoint inputs.lane inputs.request pub
    (fun _ => vh) ht hmasterDecode hvalidate hdestination
  have requestShared : identityWithdrawalRequest program master.key destination sharedIdentity sharedHints pub.amount =
      terminalWithdrawalRequest master.key pub := by
    apply Eq.trans _ requestLocal.symm
    unfold identityWithdrawalRequest
    rw [(fixed_ids_at program master.key sharedIdentity localIdentity sharedHints (fun _ => vh) policy).2.2.2]
  rw [requestShared] at modelPlan
  obtain ⟨_,settleTokens,infos,back,poolBytes,v,d,settleRange,hInfos,hpoolBytes,hSourceCpi,delta⟩ :=
    settle_withdrawal_calls_exact inst rt1 rt2 accounts master layout.token_start p hsettle
  let seeds := terminalSettlementSeeds poolBytes p
  have hcall : execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) := by
    change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
      rt1 p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = _ at hSourceCpi
    rw [solana_signed_copy_two execute boundary] at hSourceCpi
    obtain ⟨result,hr,hpair⟩ := bind_ok_inv _ _ _ hSourceCpi
    have he := congrArg Prod.fst (Result.ok_injective hpair)
    simp only at he
    exact he ▸ hr
  have hdelta := copied_delta_physical execute (physicalPostData settlementPost preCpi)
    (visibility preCpi) clone eqContract settleTokens infos back seeds v d p hInfos hcall delta
  obtain ⟨va,da,hva,hda,hvk,hdk⟩ := delta_account_keys eqContract settleTokens p _ _ delta
  have prefixKeys := layout_prefix_token_disjoint eqContract accounts settleTokens layout.token_start
    (Usize.wrapping_add layout.token_start 5#usize) va da hunique settleRange hva hda
  rw [hvk,hdk] at prefixKeys
  have writable := identity_plan_writable eqContract metas program master.key destination inputs.master.identity
    tokens pub.amount (some vh) p hidentity
  let afterSettlement := settlementPost p.instruction (Array.to_slice infos) seeds preCpi
  have settlementFrame (key : solana_pubkey.Pubkey) (hv : key ≠ p.vault) (hd : key ≠ p.destination) :
      afterSettlement key = afterMarker key := by
    have hn : ¬ instructionWritable p.instruction key := by
      intro hw
      rcases (writable key).mp hw with he | he
      · exact hv he
      · exact hd he
    exact (cpi_physical_frame execute settlementPost frame p.instruction (Array.to_slice infos) seeds
      0#usize 2#usize v d preCpi hcall key hn).1.trans (congrFun preEq key)
  obtain ⟨la,pa,ma',pi,pw,pe,le,ll,pl,ml,hla,hpa,hma',hpage,hle,hll,hpl,hml,fl,fp,fm,wl,wp,wm⟩ :=
    terminal_write_locations accounts layout inputs.lane verified image created hwrite
  have em := Result.ok_injective (hma'.symm.trans hma)
  subst ma'
  obtain ⟨hpi,hpiMarker⟩ := terminal_page_index_source program accounts inputs.lane inputs.withdrawal inputs.hints
    layout hLayout la.key verified.authenticated.value.verified_afterstate pi pw pe hpage
  have unique (i j : Usize) (a b : solana_account_info.AccountInfo)
      (ha : Slice.index_usize accounts i = .ok a) (hb : Slice.index_usize accounts j = .ok b)
      (hne : i.val ≠ j.val) : a.key ≠ b.key :=
    unique_accounts_disjoint eqContract accounts hunique i j a b
      (fun he => hne (congrArg UScalar.val he)) ha hb
  have laCreation : afterMarker la.key = before la.key := creationFrame la.key
    (unique 2#usize layout.payer_index la payer hla hpayer (by simp; omega))
    (unique 2#usize layout.marker_index la ma hla hma (by simp; omega))
  have paCreation : afterMarker pa.key = before pa.key := creationFrame pa.key
    (unique pi layout.payer_index pa payer hpa hpayer (by omega))
    (unique pi layout.marker_index pa ma hpa hma (by omega))
  have prefixLa := prefixKeys 2#usize la (by simp; omega) hla
  have prefixPa := prefixKeys pi pa (by omega) hpa
  have prefixMa := prefixKeys layout.marker_index ma (by omega) hma
  have stableLa := (settlementFrame la.key prefixLa.1 prefixLa.2).trans laCreation
  have stablePa := (settlementFrame pa.key prefixPa.1 prefixPa.2).trans paCreation
  have stableMa := settlementFrame ma.key prefixMa.1 prefixMa.2
  have lenL : ll.val = (afterSettlement la.key).copied_data.deref.val.length := by
    rw [stableLa]
    exact account_data_length before borrow la ll hll
  have lenP : pl.val = (afterSettlement pa.key).copied_data.deref.val.length := by
    rw [stablePa]
    exact account_data_length before borrow pa pl hpl
  have shortcut : ∀ n, created = some n → n.val = (afterSettlement ma.key).copied_data.deref.val.length := by
    intro n hn
    rw [stableMa]
    exact creationShortcut n hn
  have lenM : ml.val = (afterSettlement ma.key).copied_data.deref.val.length := by
    cases hc : created with
    | none =>
      rw [hc] at hml
      have len := account_data_length before borrow ma ml hml
      rw [stableMa,creationNone hc]
      exact len
    | some n =>
      rw [hc] at hml
      have he := core.result.Result.Ok.inj (Result.ok_injective hml)
      exact he ▸ shortcut n hc
  obtain ⟨lengths,finalFrame⟩ := write_trace_apply writePost writeBoundary afterSettlement la pa ma
    verified image pw le ll pl ml lenL lenP lenM fl fp fm wl wp wm
  let final := terminalWritePost writePost la pa ma le verified image pw afterSettlement
  have finalVault : physicalWorld final p.vault = physicalWorld afterSettlement p.vault := by
    apply worldOfData_at_eq
    exact congrArg (fun a => a.copied_data.deref)
      (finalFrame p.vault (Ne.symm prefixLa.1) (Ne.symm prefixPa.1) (Ne.symm prefixMa.1))
  have finalDest : physicalWorld final p.destination = physicalWorld afterSettlement p.destination := by
    apply worldOfData_at_eq
    exact congrArg (fun a => a.copied_data.deref)
      (finalFrame p.destination (Ne.symm prefixLa.2) (Ne.symm prefixPa.2) (Ne.symm prefixMa.2))
  have finalDelta : AspisPayout.DeltaOk (payoutPlan p) (physicalWorld final) := by
    change AspisPayout.DeltaOk (payoutPlan p) (physicalWorld afterSettlement) at hdelta
    unfold AspisPayout.DeltaOk at hdelta ⊢
    simp only [payoutPlan] at hdelta ⊢
    rw [finalVault,finalDest]
    exact hdelta
  have preTokens : preCpi p.vault = before p.vault ∧ preCpi p.destination = before p.destination := by
    have pay := prefixKeys layout.payer_index payer (by omega) hpayer
    rw [preEq]
    exact ⟨creationFrame p.vault (Ne.symm pay.1) (Ne.symm prefixMa.1),
      creationFrame p.destination (Ne.symm pay.2) (Ne.symm prefixMa.2)⟩
  refine ⟨p,vh,layout,ready,created,rt1,rt2,verified,image,ma,payer,system,markerSeeds,planned,
    afterMarker,b,selected,vm,vi,sent,returned,common,statement,infos,seeds,v,d,la,pa,pw,le,settleTokens,back,poolBytes,
    hprepare,hvh,hmake,rfl,hpayer,hsystem,hstage,hencode,hdecode,hbytes,haccept,hreadonly,hstatement,hresult,hverify,
    hsettle,settleRange,hInfos,hpoolBytes,rfl,hcall,himage,hwrite,hla,⟨pi,pe,hpa,hpi,hpage⟩,hle,wl,wp,wm,hma,preTokens.1,preTokens.2,shortcut,finalFrame,?_⟩
  change AspisPayout.plan (fixedPoolIds program sharedIdentity sharedHints)
    (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before) =
    some (payoutPlan p) at modelPlan
  change AspisPayout.step (fixedPoolIds program sharedIdentity sharedHints)
    (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
    (fun _ => physicalWorld final) id = some (physicalWorld final)
  unfold AspisPayout.step
  rw [modelPlan]
  exact if_pos finalDelta

#print axioms terminal_handler_final_step
end AspisRefine.Pool
