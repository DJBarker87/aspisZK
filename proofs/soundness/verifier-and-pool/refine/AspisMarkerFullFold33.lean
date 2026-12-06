import AspisMarkerPrepareFold33
import AspisMarkerWriteFold33
import AspisPoolVerifierPredicate
import AspisFeeFold33

noncomputable section
namespace AspisRefine.State.MarkerFold33
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.MarkerSize32
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Full actual combined fold. The final owner implication exposes the
entry metadata equation still needed for the existing-account branch. No
marker-size or effect-preservation premise is introduced. -/
theorem full_fold_marker
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (invoke : InvocationSemantics) (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo) (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost before priorLog account.key).copied_data.deref.val.length = 208 ∧
      (fold unsigned signed verifier writePost before out account.key).copied_data.deref.val.length = 208 ∧
      ( (before account.key).copied_owner = account.owner →
        (fold unsigned signed verifier writePost before out account.key).copied_owner = program) := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,ready,plan,feePlan,created,r1,r2,verified,host1,settlementMaster,image,l1,l2,l3,l4,hp,hv,hs,hf,hw⟩ :=
      terminal_stages solana program accounts data slot rent runtime _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    simp only [List.nil_append] at hl1
    obtain ⟨master,is_native,ma,payer,system,planned,hm,_,hma,hpayer,hsystem,hplan,hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
        layout ready plan feePlan created hprep
    obtain ⟨is_native',_,hLayout⟩ := prepare_layout_call (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
      layout ready plan feePlan created hprep
    obtain ⟨hunique,hmarker,hpayerIndex,htoken,pageShape⟩ :=
      spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints layout hLayout
    obtain ⟨markerLength,shortcut,existing,createdOwner⟩ := marker_log_fields eqRow clone createExecute
      createBoundary unsigned signed verifier writePost createVisible before borrow runtime r1 pre
      program master ma payer system (terminalMarkerSeeds inputs) planned ready rent created hmake
    have creationFrame := marker_log_frame clone createMeta allocateMeta assignMeta transferMeta createExecute
      createBoundary signed unsigned unsignedFrame signedFrame createFrame verifier writePost before
      runtime r1 pre program master ma payer system (terminalMarkerSeeds inputs) planned ready rent created hmake
    have hver := verifier_fold metas invoke verifierBoundary unsigned signed verifier writePost verifierFrame
      before program accounts inputs layout slot () host1 verified l1 l2 hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    have settleFrame := settlement_prefix_frame eqRow metas execute boundary unsigned signed verifier writePost frame
      (fold unsigned signed verifier writePost before l2) r1 _ program accounts inputs master settlementMaster
      layout.token_start is_native rent plan hunique hplan post hsettle
    have stable3 (i : Usize) (a : solana_account_info.AccountInfo)
        (hi : i.val < layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
        fold unsigned signed verifier writePost before l3 a.key =
          fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key := by
      rw [hl3,fold_append]
      exact (settleFrame i a hi ha).trans (congrFun (hver.trans (congrArg
        (fold unsigned signed verifier writePost before) hl1)) a.key)
    have hs12 : layout.token_start.val ≤ 12 := by omega
    obtain ⟨post2,hl4,feeFrame⟩ : ∃ post2 : List (CallRecord processor.SolanaPoolCpiRuntimeV1),
        l4 = l3 ++ post2.map Entry.pool ∧
        ∀ (i : Usize) (a : solana_account_info.AccountInfo), i.val < layout.token_start.val →
          Slice.index_usize accounts i = .ok a →
          fold unsigned signed verifier writePost (fold unsigned signed verifier writePost before l3)
            (post2.map Entry.pool) a.key = fold unsigned signed verifier writePost before l3 a.key := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        exact ⟨[],by simp [hf.2],fun _ _ _ _ => rfl⟩
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2,hfs,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 accounts settlementMaster
            layout.token_start inputs.withdrawal nfp hfs
          have hp2 : post2 = [] := congrArg Prod.snd he
          subst hp2
          exact ⟨[], h4, fun _ _ _ _ => rfl⟩
        | Spl fp =>
          rw [hfp] at hf hprep
          have hn : inputs.has_fee = true := by
            by_contra hne
            have hz : inputs.has_fee = false := by simpa using hne
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) program accounts inputs rent
              (runtime,[]) (r1,pre) layout ready plan (some (.Spl fp)) created hz hprep
            cases this
          obtain ⟨master',raw,hm',hraw,hins,hvault,hdest⟩ :=
            AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) program
              accounts inputs rent (runtime,[]) (r1,pre) layout ready plan fp created hn hprep
          unfold feeTrace at hf
          obtain ⟨post2,hfs,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          exact ⟨post2,h4,AspisRefine.State.MarkerFold33.FeeV3.fee_settlement_prefix_frame eqRow metas clone
            execute boundary unsigned signed verifier writePost frame
            (fold unsigned signed verifier writePost before l3) r2 _ program accounts inputs master'
            settlementMaster layout.token_start inputs.withdrawal rent fp raw hunique hs12 hraw hins hvault hdest
            post2 hfs⟩
    have stable (i : Usize) (a : solana_account_info.AccountInfo)
        (hi : i.val < layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
        fold unsigned signed verifier writePost before l4 a.key =
          fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key := by
      rw [hl4,fold_append,feeFrame i a hi ha]
      exact stable3 i a hi ha
    have markerStable := stable layout.marker_index ma (by omega) hma
    have size3 : (fold unsigned signed verifier writePost before l4 ma.key).copied_data.deref.val.length = 208 := by
      rw [markerStable]
      exact markerLength
    obtain ⟨la,pa,ma',pi,pw,pe,le,ll,pl,ml,hla,hpa,hma',hpage,hle,hll,hpl,hml,fl,fp,fm,wl,wp,wm,hfold,writePrefix,writeLog,prefixFold⟩ :=
      terminalWrites_fold unsigned signed verifier writePost before accounts layout inputs.lane verified image
        created l4 _ hw
    have em := Result.ok_injective (hma'.symm.trans hma)
    subst ma'
    obtain ⟨hpi,hpiMarker⟩ := terminal_page_index_source program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints
      layout hLayout la.key verified.authenticated.value.verified_afterstate pi pw pe hpage
    have unique (i j : Usize) (a b : solana_account_info.AccountInfo)
        (ha : Slice.index_usize accounts i = .ok a) (hb : Slice.index_usize accounts j = .ok b)
        (hne : i.val ≠ j.val) : a.key ≠ b.key :=
      unique_accounts_disjoint eqRow accounts hunique i j a b
        (fun he => hne (congrArg UScalar.val he)) ha hb
    have stableLa : fold unsigned signed verifier writePost before l4 la.key = before la.key :=
      (stable 2#usize la (by simp; omega) hla).trans (creationFrame la.key
        (unique 2#usize layout.payer_index la payer hla hpayer (by simp; omega))
        (unique 2#usize layout.marker_index la ma hla hma (by simp; omega)))
    have stablePa : fold unsigned signed verifier writePost before l4 pa.key = before pa.key :=
      (stable pi pa (by omega) hpa).trans (creationFrame pa.key
        (unique pi layout.payer_index pa payer hpa hpayer (by omega))
        (unique pi layout.marker_index pa ma hpa hma (by omega)))
    have lenL : ll.val = (fold unsigned signed verifier writePost before l4 la.key).copied_data.deref.val.length := by
      rw [stableLa]
      exact account_data_length before borrow la ll hll
    have lenP : pl.val = (fold unsigned signed verifier writePost before l4 pa.key).copied_data.deref.val.length := by
      rw [stablePa]
      exact account_data_length before borrow pa pl hpl
    have lenM : ml.val = (fold unsigned signed verifier writePost before l4 ma.key).copied_data.deref.val.length := by
      cases hc : created with
      | none =>
        rw [hc] at hml
        rw [markerStable,(existing hc).1]
        exact account_data_length before borrow ma ml hml
      | some n =>
        rw [hc] at hml
        have he := core.result.Result.Ok.inj (Result.ok_injective hml)
        rw [← he,size3]
        exact shortcut n hc
    obtain ⟨finalFields,prewriteFields⟩ := terminal_post_fields writePost writeBoundary
      (fold unsigned signed verifier writePost before l4) la pa ma verified image pw le ll pl ml
      lenL lenP lenM fl fp fm wl wp wm
    refine ⟨layout,ma,image,writePrefix,hma,writeLog,?_,?_,?_⟩
    · rw [prefixFold,(prewriteFields ma.key).2]
      exact size3
    · rw [hfold,(finalFields ma.key).2]
      exact size3
    · intro ownerRead
      rw [hfold,(finalFields ma.key).1,markerStable]
      by_cases hc : created = none
      · rw [(existing hc).1,ownerRead,(existing hc).2]
      · exact createdOwner hc

#print axioms full_fold_marker

/-- Adopted endpoint transfer: STATE's pre-WRITE and post lengths are exactly
208, excluding 209 on the full source log. The metadata implication is retained
explicitly; the endpoint row does not reconstruct AccountInfo.owner. -/
theorem root_marker_size
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root)
    (success : root.RootSuccess) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost root.pre priorLog account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length ≠ 209 ∧
      ((root.pre account.key).copied_owner = account.owner →
        (root.post account.key).copied_owner = program ∧
        (root.post account.key).copied_data.deref.val.length = 208) := by
  obtain ⟨layout,account,image,priorLog,hi,hl,hpre,hlen,howner⟩ := full_fold_marker eqRow clone metas
    createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta
    unsignedFrame signedFrame createFrame (verifierInvocation VerifierAccepts response) verifier
    verifierBoundary verifierFrame execute boundary frame writePost writeBoundary root.pre borrow
    program accounts data slot rent runtime after out h
  have endpoint := faithful success after out h
  change root.post = fold unsigned signed verifier writePost root.pre out at endpoint
  have postLen : (root.post account.key).copied_data.deref.val.length = 208 := by
    rw [endpoint]
    exact hlen
  refine ⟨layout,account,image,priorLog,hi,hl,hpre,postLen,?_,?_⟩
  · omega
  · intro entryOwner
    refine ⟨?_,postLen⟩
    rw [endpoint]
    exact howner entryOwner

#print axioms root_marker_size
end AspisRefine.State.MarkerFold33
end
