import AspisVaultTerminalPrefix8
import AspisFeeConfig8

/-! Complete successful TERMINAL configuration invariant under adopted
RuntimeFaithful31. EntryOwner and RuntimeAtomic6 remain named and pending.
Other handlers, RuntimeFaithfulPool6 composition, conservation and deployment
observation are outside this round's claim. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Primitive3
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem terminal_cpi_prefix8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (system token key : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token) (systemDistinct : system ≠ token)
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    configurationBytes (fold u s v w entry (cpiPrefix8 out) key) = configurationBytes (entry key) := by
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
    obtain ⟨master,is_native,ma,payer,systemAccount,planned,hm,_,hma,hpayer,hsystem,hplan,hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
        layout ready plan feePlan created hprep
    have notSystem : (entry key).copied_owner ≠ system := by
      rw [owner]; exact Ne.symm systemDistinct
    have preparation := marker_system8 clone u s v w systemRow copySuccess system key systemId entry runtime r1 pre
      program master ma payer systemAccount (terminalMarkerSeeds inputs) planned ready rent created hmake notSystem
    have verifierEq := verifier_fold metas invoke verifierBoundary u s v w verifierFrame
      entry program accounts inputs layout slot () host1 verified l1 l2 hv
    have config : systemConfig5 (fold u s v w entry l2 key) = systemConfig5 (entry key) := by
      rw [verifierEq,hl1]
      exact preparation
    have settlement := FeeV3.settlement_variant8 eqRow metas u s v w tokenRow copySuccess execute boundary
      frame entry borrow program accounts inputs master settlementMaster layout.token_start is_native rent plan hplan
      r1 _ l2 l3 hs key token tokenId owner (variant_of_config8 _ _ config)
    have prefixEq := terminalWrites_prefix8 accounts layout inputs.lane verified image created l4 _ hw
    obtain ⟨vi,vinfos,vprogram,vdata,vcall,verLog,vreadonly⟩ :=
      verifyTrace_readonly metas program accounts inputs layout slot () verified host1 l1 l2 hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    have final : Variant8 (entry key) (fold u s v w entry l4 key) := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        rw [hf.2]; exact settlement
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2,hfs,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 accounts settlementMaster
            layout.token_start inputs.withdrawal nfp hfs
          have hp2 : post2 = [] := congrArg Prod.snd he
          rw [h4, hp2]
          simpa only [List.map_nil, List.append_nil] using settlement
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
          exact FeeV3.fee_settlement_variant8 eqRow clone metas u s v w tokenRow copySuccess execute boundary
            frame entry borrow program accounts inputs master' settlementMaster layout.token_start
            inputs.withdrawal rent fp raw hraw hins r2 _ l3 l4 hf key token tokenId owner settlement
    have noWrite : l4.all (fun e => !e.isWrite) = true := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        rw [hf.2, hl3, verLog, hl1]
        simp [List.all_append,List.all_map,Entry.isWrite]
      | some fp =>
        rw [hfp] at hf
        unfold feeTrace at hf
        obtain ⟨post2,_,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        rw [h4, hl3, verLog, hl1]
        simp [List.all_append,List.all_map,Entry.isWrite]
    rw [prefixEq,noWrite_prefix8 l4 noWrite]
    exact variant_config8 _ _ final

theorem terminal_configuration8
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
    (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (system token vaultKey : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (entryOwner : Primitive3.EntryOwner accounts root)
    (vaultOwner : (root.pre vaultKey).copied_owner = token)
    (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
    (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent
      runtime unsigned signed verifier writePost root)
    (rootSuccess : root.RootSuccess)
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    configurationBytes (root.post vaultKey) = configurationBytes (root.pre vaultKey) := by
  obtain ⟨inputs,layout,verified,image,created,prior,suffix,_,logEq,noWrite,checked,bounds⟩ :=
    terminal_computed_write_bounds9 eqRow clone metas createExecute createBoundary unsigned signed
      createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      invoke verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
      root.pre borrow program accounts data slot rent runtime after out h
  have excluded a start stop bytes answer
      (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ vaultKey :=
    Write6.every_write_ne_vault eqRow solana program system token vaultKey accounts .terminal out
      systemId (.terminal data slot rent runtime after out h) root entryOwner vaultOwner
      poolDistinct systemDistinct a start stop bytes answer member
  have suffixUnchanged : fold unsigned signed verifier writePost root.pre out vaultKey =
      fold unsigned signed verifier writePost root.pre prior vaultKey := by
    rw [logEq,fold_append]
    exact Fold7.checked_suffix_vault7 unsigned signed verifier writePost writeBoundary _ suffix vaultKey
      checked (by
        intro a start stop bytes answer member
        apply excluded a start stop bytes answer
        rw [logEq]
        exact List.mem_append_right _ member)
  have canonical : cpiPrefix8 out = prior := by
    rw [logEq,checked_prefix8 writePost _ prior suffix checked,noWrite_prefix8 prior noWrite]
  have prefixResult := terminal_cpi_prefix8 eqRow clone metas unsigned signed verifier writePost systemRow tokenRow
    copySuccess execute boundary frame invoke verifierBoundary verifierFrame root.pre borrow
    program accounts data slot rent runtime after out system token vaultKey systemId tokenId vaultOwner systemDistinct h
  rw [canonical] at prefixResult
  have endpoint := congrFun (runtimeFaithful31 rootSuccess after out h) vaultKey
  rw [endpoint,suffixUnchanged]
  exact prefixResult

/-- Pending RuntimeAtomic6, separately from the successful-root proof. -/
theorem terminal_failed_configuration8 (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
    configurationBytes (transaction.after key) = configurationBytes (transaction.before key) :=
  Fold7.failed_configuration_bytes7 transaction runtimeAtomic6 failed key

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_cpi_prefix8
#check @terminal_configuration8
#check @terminal_failed_configuration8
#print axioms terminal_cpi_prefix8
#print axioms terminal_configuration8
#print axioms terminal_failed_configuration8
end AspisRefine.Pool.VaultConfig.Prefix8
end
