# Round 8 complete statements and final axioms

Status: target not yet established. Numbered source is authoritative where the pretty-printer elides terms.

## AspisVaultSignedCopySuccess8

```lean
   1 import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne
   2 
   3 /-! RuntimeCpi + S2TrustedSdkBorrow, Pool external trust-map form 4.
   4 Successful signed-copy wrappers propagate invoke_signed errors before copying.
   5 This is only the invoke-success projection of account_write.rs, not a callee
   6 semantics, configuration, endpoint, or copy-visibility assertion. -/
   7 namespace AspisX2
   8 open Aeneas Aeneas.Std
   9 
  10 def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess : Prop :=
  11   (∀ ix infos seeds index copy,
  12     account_write.invoke_signed_copy_v1 ix infos seeds index = .ok (.Ok copy) →
  13     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) ∧
  14   (∀ ix infos seeds first second copies,
  15     account_write.invoke_signed_copy_two_v1 ix infos seeds first second = .ok (.Ok copies) →
  16     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()))
  17 
  18 set_option pp.fullNames true
  19 set_option pp.piBinderNames true
  20 #print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess
  21 end AspisX2
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
a45a72218ffc7621a99ce8a89979c7f163c7c7aa675bb7165d2a67bfebcf04aa  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultSignedCopySuccess8.lean
'AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke_signed]

```

## contracts.RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess

```lean
   1 import AspisVaultSignedCopySuccess8
   2 
   3 /-! Canonical trust-row entry point for signedCopySuccess. The definition is
   4 in the top-level implementation module because the mandated earlier read-only
   5 re-key overlay owns the contracts directory in Lean's module search path. -/
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
b81e38bd65755a839aa6ec8a498c63a09993db26819aacdeb7e650082d097969  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess.lean

```

## AspisVaultTerminalConfig8

```lean
   1 import AspisVaultTerminalPrefix8
   2 
   3 /-! Complete successful TERMINAL configuration invariant under adopted
   4 RuntimeFaithful31. EntryOwner and RuntimeAtomic6 remain named and pending.
   5 Other handlers, RuntimeFaithfulPool6 composition, conservation and deployment
   6 observation are outside this round's claim. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultConfig.Prefix8
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open Logged28 Combined30 Faithful31 Primitive3
  11 open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
  12 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  13 
  14 theorem terminal_cpi_prefix8
  15     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  16     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  17     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  18     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  19     (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  20     (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
  21     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  22     (execute : SignedCopyTwoSemantics)
  23     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  24     (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
  25     (invoke : InvocationSemantics)
  26     (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  27     (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
  28     (entry : PhysicalAccountState)
  29     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
  30     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  31     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  32     (runtime after : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33     (system token key : solana_pubkey.Pubkey)
  34     (systemId : solana_sdk_ids.system_program.id = .ok system)
  35     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  36     (owner : (entry key).copied_owner = token) (systemDistinct : system ≠ token)
  37     (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
  38     configurationBytes (fold u s v w entry (cpiPrefix8 out) key) = configurationBytes (entry key) := by
  39   unfold run at h
  40   trace_steps h
  41   all_goals
  42     have he := Result.ok_injective h
  43     try casesm* _ × _
  44     cases he
  45     obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,settlementMaster,image,l1,l2,l3,hp,hv,hs,hw⟩ :=
  46       terminal_stages solana program accounts data slot rent runtime _ _ _ (by assumption)
  47     unfold prepareTrace at hp
  48     obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
  49     simp only [List.nil_append] at hl1
  50     obtain ⟨master,ma,payer,systemAccount,planned,hm,hma,hpayer,hsystem,hplan,hmake⟩ :=
  51       prepare_terminal_creation_exact (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
  52         layout ready plan created hprep
  53     have notSystem : (entry key).copied_owner ≠ system := by
  54       rw [owner]; exact Ne.symm systemDistinct
  55     have preparation := marker_system8 clone u s v w systemRow copySuccess system key systemId entry runtime r1 pre
  56       program master ma payer systemAccount (terminalMarkerSeeds inputs) planned ready rent created hmake notSystem
  57     have verifierEq := verifier_fold metas invoke verifierBoundary u s v w verifierFrame
  58       entry program accounts inputs layout slot () host1 verified l1 l2 hv
  59     have config : systemConfig5 (fold u s v w entry l2 key) = systemConfig5 (entry key) := by
  60       rw [verifierEq,hl1]
  61       exact preparation
  62     have settlement := settlement_config8 eqRow clone metas u s v w tokenRow copySuccess execute boundary frame
  63       entry borrow program accounts inputs master settlementMaster layout.token_start plan hplan
  64       r1 _ l2 l3 hs key token tokenId owner config
  65     have prefixEq := terminalWrites_prefix8 accounts layout inputs.lane verified image created l3 _ hw
  66     obtain ⟨vi,vinfos,vprogram,vdata,vcall,verLog,vreadonly⟩ :=
  67       verifyTrace_readonly metas program accounts inputs layout slot () verified host1 l1 l2 hv
  68     unfold settleTrace at hs
  69     obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
  70     have noWrite : l3.all (fun e => !e.isWrite) = true := by
  71       rw [hl3,verLog,hl1]
  72       simp [List.all_append,List.all_map,Entry.isWrite]
  73     rw [prefixEq,noWrite_prefix8 l3 noWrite]
  74     exact settlement
  75 
  76 theorem terminal_configuration8
  77     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  78     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  79     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  80     (createExecute : SignedCopyOneSemantics)
  81     (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  82     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  83     (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  84     (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  85     (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  86     (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  87     (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  88     (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  89     (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  90     (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  91     (invoke : InvocationSemantics) (verifier : InvocationPostState)
  92     (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  93     (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
  94     (execute : SignedCopyTwoSemantics)
  95     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  96     (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
  97     (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  98     (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
  99     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
 100     (writePost : WriteDataPostState)
 101     (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
 102     (root : Execution21)
 103     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
 104       (fun key => (root.pre key).copied_data.deref))
 105     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 106     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
 107     (runtime after : processor.SolanaPoolCpiRuntimeV1)
 108     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
 109     (system token vaultKey : solana_pubkey.Pubkey)
 110     (systemId : solana_sdk_ids.system_program.id = .ok system)
 111     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
 112     (entryOwner : Primitive3.EntryOwner accounts root)
 113     (vaultOwner : (root.pre vaultKey).copied_owner = token)
 114     (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
 115     (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent
 116       runtime unsigned signed verifier writePost root)
 117     (rootSuccess : root.RootSuccess)
 118     (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
 119     configurationBytes (root.post vaultKey) = configurationBytes (root.pre vaultKey) := by
 120   obtain ⟨inputs,layout,verified,image,created,prior,suffix,_,logEq,noWrite,checked,bounds⟩ :=
 121     terminal_computed_write_bounds9 eqRow clone metas createExecute createBoundary unsigned signed
 122       createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
 123       invoke verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
 124       root.pre borrow program accounts data slot rent runtime after out h
 125   have excluded a start stop bytes answer
 126       (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ vaultKey :=
 127     Write6.every_write_ne_vault eqRow solana program system token vaultKey accounts .terminal out
 128       systemId (.terminal data slot rent runtime after out h) root entryOwner vaultOwner
 129       poolDistinct systemDistinct a start stop bytes answer member
 130   have suffixUnchanged : fold unsigned signed verifier writePost root.pre out vaultKey =
 131       fold unsigned signed verifier writePost root.pre prior vaultKey := by
 132     rw [logEq,fold_append]
 133     exact Fold7.checked_suffix_vault7 unsigned signed verifier writePost writeBoundary _ suffix vaultKey
 134       checked (by
 135         intro a start stop bytes answer member
 136         apply excluded a start stop bytes answer
 137         rw [logEq]
 138         exact List.mem_append_right _ member)
 139   have canonical : cpiPrefix8 out = prior := by
 140     rw [logEq,checked_prefix8 writePost _ prior suffix checked,noWrite_prefix8 prior noWrite]
 141   have prefixResult := terminal_cpi_prefix8 eqRow clone metas unsigned signed verifier writePost systemRow tokenRow
 142     copySuccess execute boundary frame invoke verifierBoundary verifierFrame root.pre borrow
 143     program accounts data slot rent runtime after out system token vaultKey systemId tokenId vaultOwner systemDistinct h
 144   rw [canonical] at prefixResult
 145   have endpoint := congrFun (runtimeFaithful31 rootSuccess after out h) vaultKey
 146   rw [endpoint,suffixUnchanged]
 147   exact prefixResult
 148 
 149 /-- Pending RuntimeAtomic6, separately from the successful-root proof. -/
 150 theorem terminal_failed_configuration8 (transaction : Transaction21)
 151     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
 152     (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
 153     configurationBytes (transaction.after key) = configurationBytes (transaction.before key) :=
 154   Fold7.failed_configuration_bytes7 transaction runtimeAtomic6 failed key
 155 
 156 set_option pp.fullNames true
 157 set_option pp.piBinderNames true
 158 #check @terminal_cpi_prefix8
 159 #check @terminal_configuration8
 160 #check @terminal_failed_configuration8
 161 #print axioms terminal_cpi_prefix8
 162 #print axioms terminal_configuration8
 163 #print axioms terminal_failed_configuration8
 164 end AspisRefine.Pool.VaultConfig.Prefix8
 165 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
808a25c70483fb6f2bd96080992fa0d2a5e8dbe7a689d7b08bf38e64f3cd1426  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalConfig8.lean
AspisRefine.Pool.VaultConfig.Prefix8.terminal_cpi_prefix8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
  (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute s) (invoke : AspisX2.InvocationSemantics)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (system token key : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (tokenId : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = Aeneas.Std.Result.ok token)
  (owner : (entry key).copied_owner = token) (systemDistinct : system ≠ token)
  (h :
    AspisRefine.Pool.Combined30.run solana program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes
      (AspisRefine.Pool.Faithful31.fold u s v w entry (AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 out) key) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (entry key)
AspisRefine.Pool.VaultConfig.Prefix8.terminal_configuration8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  (invoke : AspisX2.InvocationSemantics) (verifier : AspisX2.InvocationPostState)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier) (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
  (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
  (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  (writePost : AspisX2.WriteDataPostState) (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
  (root : AspisRefine.Payment.Execution21)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (root.pre key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (system token vaultKey : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (tokenId : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = Aeneas.Std.Result.ok token)
  (entryOwner : AspisRefine.Pool.VaultConfig.Primitive3.EntryOwner accounts root)
  (vaultOwner : (root.pre vaultKey).copied_owner = token) (poolDistinct : program ≠ token)
  (systemDistinct : system ≠ token)
  (runtimeFaithful31 :
    AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime unsigned signed verifier writePost
      root)
  (rootSuccess : root.RootSuccess)
  (h :
    AspisRefine.Pool.Combined30.run solana program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (root.post vaultKey) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (root.pre vaultKey)
AspisRefine.Pool.VaultConfig.Prefix8.terminal_failed_configuration8 : ∀
  (transaction : AspisRefine.Payment.Transaction21) (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  (failed : transaction.committed = Bool.false) (key : solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.after key) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.before key)
'AspisRefine.Pool.VaultConfig.Prefix8.terminal_cpi_prefix8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.VaultConfig.Prefix8.terminal_configuration8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Prefix8.terminal_failed_configuration8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## AspisVaultTerminalPrefix8

```lean
   1 import AspisVaultTerminalToken8
   2 
   3 noncomputable section
   4 namespace AspisRefine.Pool.VaultConfig.Prefix8
   5 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
   6 open Logged28 Combined30 Faithful31 Primitive3
   7 open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
   8 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
   9 
  10 def cpiPrefix8 {R : Type} (log : List (Entry R)) := log.takeWhile (fun e => !e.isWrite)
  11 
  12 theorem take_write8 {R : Type} (initial : List (Entry R)) (a start stop bytes answer) :
  13     cpiPrefix8 (initial ++ [.WRITE a start stop bytes answer]) = cpiPrefix8 initial := by
  14   induction initial with
  15   | nil => rfl
  16   | cons e rest ih =>
  17     simp only [List.cons_append,cpiPrefix8,List.takeWhile_cons] at *
  18     split <;> simp_all
  19 
  20 theorem rootWrites_prefix8 {R : Type} (page : solana_account_info.AccountInfo)
  21     (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
  22     (h : rootWrites page pw initial = .ok (.Ok (),out)) : cpiPrefix8 out = cpiPrefix8 initial := by
  23   cases pw <;> unfold rootWrites write emit at h
  24   all_goals trace_steps h
  25   all_goals
  26     have he := Result.ok_injective h
  27     cases he
  28     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
  29     simp only [take_write8]
  30 
  31 theorem terminalWrites_prefix8 {R : Type}
  32     (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
  33     (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  34     (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
  35     (created : Option Usize) (initial out : List (Entry R))
  36     (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
  37     cpiPrefix8 out = cpiPrefix8 initial := by
  38   unfold terminalWrites write emit at h
  39   simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
  40   trace_steps h
  41   all_goals
  42     have he := Result.ok_injective h
  43     try casesm* _ × _
  44     cases he
  45     try casesm* Unit
  46     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
  47     rw [take_write8,rootWrites_prefix8 _ _ _ _ (by assumption),take_write8]
  48 
  49 theorem noWrite_prefix8 {R : Type} (log : List (Entry R))
  50     (h : log.all (fun e => !e.isWrite) = true) : cpiPrefix8 log = log := by
  51   induction log with
  52   | nil => rfl
  53   | cons e rest ih =>
  54     simp only [List.all_cons,Bool.and_eq_true] at h
  55     simp only [cpiPrefix8,List.takeWhile_cons,h.1,ite_true]
  56     exact congrArg (e :: ·) (ih h.2)
  57 
  58 theorem checked_prefix8 {R : Type} (post : WriteDataPostState) (before : PhysicalAccountState)
  59     (initial suffix : List (Entry R))
  60     (h : CheckedWrites9 post before suffix) : cpiPrefix8 (initial ++ suffix) = cpiPrefix8 initial := by
  61   induction initial with
  62   | nil =>
  63     cases suffix with
  64     | nil => rfl
  65     | cons e rest => cases e <;> simp_all [CheckedWrites9,cpiPrefix8,Entry.isWrite]
  66   | cons e rest ih =>
  67     simp only [List.cons_append,cpiPrefix8,List.takeWhile_cons] at *
  68     split <;> simp_all
  69 
  70 /-- The sole Token CPI is the actual signed settlement occurrence. There is
  71 no InitializeAccount3 branch in this terminal stage. Non-writable keys use
  72 frame; selected writable keys use the planner-derived physical clean domain. -/
  73 theorem settlement_config8
  74     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  75     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  76     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  77     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  78     (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
  79     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  80     (execute : SignedCopyTwoSemantics)
  81     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  82     (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
  83     (entry : PhysicalAccountState)
  84     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
  85     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  86     (inputs : pair_forest.TerminalInputsV1) (plannerMaster settlementMaster : solana_account_info.AccountInfo)
  87     (start : Usize) (plan : Option vault.LegacyWithdrawalTransferPlanV1)
  88     (planned : pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master inputs.request start inputs.hints = .ok (.Ok plan))
  89     (r after : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  90     (h : settleTrace solana r accounts settlementMaster start plan initial = .ok ((.Ok (),after),out))
  91     (key token : solana_pubkey.Pubkey) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  92     (owner : (entry key).copied_owner = token)
  93     (config : systemConfig5 (fold u s v w entry initial key) = systemConfig5 (entry key)) :
  94     configurationBytes (fold u s v w entry out key) = configurationBytes (entry key) := by
  95   have ho : (fold u s v w entry initial key).copied_owner = (entry key).copied_owner := congrArg Prod.fst config
  96   have hd : (fold u s v w entry initial key).copied_data = (entry key).copied_data := congrArg Prod.snd config
  97   have projected : configurationBytes (fold u s v w entry initial key) = configurationBytes (entry key) :=
  98     Prod.ext ho (congrArg (fun data => data.deref.val.take 64 ++ data.deref.val.drop 72) hd)
  99   cases plan with
 100   | none =>
 101     unfold settleTrace at h
 102     obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
 103     rw [settlement_none] at hc
 104     have he := Result.ok_injective hc
 105     cases he
 106     rw [hl]
 107     simpa only [List.map_nil,List.append_nil] using projected
 108   | some p =>
 109     obtain ⟨source,dest,rs,rd,ne,built,writable⟩ := terminal_domain8 eqRow metas program accounts plannerMaster
 110       inputs.master inputs.request start inputs.hints p planned
 111     unfold settleTrace at h
 112     obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
 113     obtain ⟨infos,poolBytes,va,da,call,log⟩ := settlement_log solana r after [] calls accounts settlementMaster start p hc
 114     have logEq : out = initial ++ [.pool (.invoke_signed_copy_two_v1 r after p.instruction
 115         (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (va,da)))] := by
 116       simpa only [log,List.nil_append,List.map_cons,List.map_nil] using hl
 117     have ok := raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call
 118     have executeOk : execute p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
 119         0#usize 2#usize = .ok (.Ok (va,da)) := by
 120       change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
 121         r p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = _ at call
 122       unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at call
 123       rw [← boundary]
 124       raw_success8 call
 125     rw [logEq,fold_append]
 126     change configurationBytes (s p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
 127       (fold u s v w entry initial) key) = _
 128     by_cases addressed : instructionWritable p.instruction key
 129     · have domain := physical_domain8 entry (fold u s v w entry initial) borrow key token tokenId owner config
 130         source dest rs rd ne ((writable key).mp addressed)
 131       have size := domain.2
 132       obtain ⟨t,tp,_,_,_,size,_,_⟩ := size
 133       exact (Token4.bytes_configuration _ _ size (tokenRow.2 _ _ _ _ _ _ _ built domain ok)).trans projected
 134     · rw [frame _ _ _ _ _ _ _ _ executeOk key addressed]
 135       exact projected
 136 
 137 set_option pp.fullNames true
 138 set_option pp.piBinderNames true
 139 #check @take_write8
 140 #print axioms take_write8
 141 #check @rootWrites_prefix8
 142 #print axioms rootWrites_prefix8
 143 #check @terminalWrites_prefix8
 144 #print axioms terminalWrites_prefix8
 145 #check @noWrite_prefix8
 146 #print axioms noWrite_prefix8
 147 #check @checked_prefix8
 148 #print axioms checked_prefix8
 149 #check @settlement_config8
 150 #print axioms settlement_config8
 151 end AspisRefine.Pool.VaultConfig.Prefix8
 152 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
3109c01d92af92f8e5b8cebea16af4bb31f47fa871a87644a44cbf636c7d1df6  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalPrefix8.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalPrefix8.lean:39:13: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalPrefix8.lean:75:5: warning: Variable name `clone` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _clone

Note: This linter can be disabled with `set_option linter.unusedVariables false`
@AspisRefine.Pool.VaultConfig.Prefix8.take_write8 : ∀ {R : Type} (initial : List (AspisRefine.Pool.Combined30.Entry R))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8
      (initial ++ [AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer]) =
    AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 initial
'AspisRefine.Pool.VaultConfig.Prefix8.take_write8' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.VaultConfig.Prefix8.rootWrites_prefix8 : ∀ {R : Type} (page : AspisX2.solana_account_info.AccountInfo)
  (pw : AspisX2.pair_forest.RootPageWriteV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.rootWrites page pw initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 out = AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 initial
'AspisRefine.Pool.VaultConfig.Prefix8.rootWrites_prefix8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.VaultConfig.Prefix8.terminalWrites_prefix8 : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified image created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 out = AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 initial
'AspisRefine.Pool.VaultConfig.Prefix8.terminalWrites_prefix8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.VaultConfig.Prefix8.noWrite_prefix8 : ∀ {R : Type} (log : List (AspisRefine.Pool.Combined30.Entry R))
  (h : (log.all fun e => !e.isWrite) = Bool.true), AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 log = log
'AspisRefine.Pool.VaultConfig.Prefix8.noWrite_prefix8' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.VaultConfig.Prefix8.checked_prefix8 : ∀ {R : Type} (post : AspisX2.WriteDataPostState)
  (before : AspisX2.PhysicalAccountState) (initial suffix : List (AspisRefine.Pool.Combined30.Entry R))
  (h : AspisRefine.State.Fold9.CheckedWrites9 post before suffix),
  AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 (initial ++ suffix) =
    AspisRefine.Pool.VaultConfig.Prefix8.cpiPrefix8 initial
'AspisRefine.Pool.VaultConfig.Prefix8.checked_prefix8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Pool.VaultConfig.Prefix8.settlement_config8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
  (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute s) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (plannerMaster settlementMaster : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (planned :
    AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master inputs.request start
        inputs.hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (r after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.settleTrace solana r accounts settlementMaster start plan initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out))
  (key token : solana_pubkey.Pubkey) (tokenId : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = Aeneas.Std.Result.ok token)
  (owner : (entry key).copied_owner = token)
  (config :
    AspisX2.systemConfig5 (AspisRefine.Pool.Faithful31.fold u s v w entry initial key) =
      AspisX2.systemConfig5 (entry key)),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (AspisRefine.Pool.Faithful31.fold u s v w entry out key) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (entry key)
'AspisRefine.Pool.VaultConfig.Prefix8.settlement_config8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultTerminalSystem8

```lean
   1 import AspisVaultTerminalWrite7
   2 import contracts.RuntimeCpi_poolSystem
   3 import AspisVaultSignedCopySuccess8
   4 
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Prefix8
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   8 open Logged28 Combined30 Faithful31 AspisRefine.State.MarkerSize32
   9 open AspisRefine.State.MarkerFold33
  10 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  11 
  12 macro "raw_success8" h:ident : tactic => `(tactic|
  13   (obtain ⟨answer,ha,he⟩ := bind_ok_inv _ _ _ $h
  14    have he := congrArg Prod.fst (Result.ok_injective he)
  15    simp only at he
  16    rw [he] at ha
  17    exact ha))
  18 
  19 theorem raw_signed8 (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds)
  20     (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds = .ok (.Ok (),s)) :
  21     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  22   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at h
  23   raw_success8 h
  24 
  25 theorem raw_unsigned8 (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos)
  26     (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos = .ok (.Ok (),s)) :
  27     solana_program.program.invoke ix infos = .ok (.Ok ()) := by
  28   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at h
  29   raw_success8 h
  30 
  31 theorem raw_copy_one8 (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  32     (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds index copy)
  33     (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds index = .ok (.Ok copy,s)) :
  34     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  35   apply row.1 ix infos seeds index copy
  36   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at h
  37   raw_success8 h
  38 
  39 theorem raw_copy_two8 (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  40     (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds first second copies)
  41     (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 r ix infos seeds first second = .ok (.Ok copies,s)) :
  42     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  43   apply row.2 ix infos seeds first second copies
  44   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at h
  45   raw_success8 h
  46 
  47 /-- Only builder provenance and actual invoke success are the intermediate
  48 list premises. The source-facing marker theorem below discharges both. -/
  49 theorem system_log8 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  50     (v : InvocationPostState) (w : WriteDataPostState)
  51     (row : AspisContracts.RuntimeCpi.poolSystem u s)
  52     (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
  53     (before : PhysicalAccountState) (calls : List (CallRecord R))
  54     (provenance : ∀ c ∈ calls, ∃ payer target config debit,
  55       systemCall5 (instruction c) payer target config debit ∧ System5.success c)
  56     (owner : (before key).copied_owner ≠ system) :
  57     systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
  58   induction calls generalizing before with
  59   | nil => rfl
  60   | cons c rest ih =>
  61     obtain ⟨payer,target,config,debit,built,ok⟩ := provenance c List.mem_cons_self
  62     have step := (System5.occurrence_vault u s row c before system payer target key config debit systemId built ok owner).1
  63     have nextOwner : (poolEffect u s before c key).copied_owner ≠ system := by
  64       rw [show (poolEffect u s before c key).copied_owner = (before key).copied_owner from congrArg Prod.fst step]
  65       exact owner
  66     exact (ih (poolEffect u s before c) (fun c hc => provenance c (List.mem_cons_of_mem _ hc)) nextOwner).trans step
  67 
  68 theorem seed_system8 (u : InvocationPostState) (s : SignedInvocationPostState)
  69     (v : InvocationPostState) (w : WriteDataPostState)
  70     (row : AspisContracts.RuntimeCpi.poolSystem u s)
  71     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  72     (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
  73     (before : PhysicalAccountState)
  74     (payer account base systemAccount : solana_account_info.AccountInfo)
  75     (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
  76     (r after : processor.SolanaPoolCpiRuntimeV1) (copy : account_write.AccountCopyV1)
  77     (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
  78     (trace : LoggedSeedCalls solana payer account base systemAccount seed size owner seeds r copy after calls)
  79     (notSystem : (before key).copied_owner ≠ system) :
  80     systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
  81   apply system_log8 u s v w row system key systemId before calls _ notSystem
  82   cases trace with
  83   | create r out amount ix builder call =>
  84     intro c hc
  85     obtain rfl := List.mem_singleton.mp hc
  86     exact ⟨_,_,_,_,.createSeed _ _ _ _ _ _ _ builder,raw_copy_one8 copySuccess _ _ _ _ _ _ _ call⟩
  87   | allocate r middle out al ass ab sb ac sc =>
  88     intro c hc
  89     simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  90     rcases hc with rfl | rfl
  91     · exact ⟨_,_,_,_,.allocateSeed _ _ _ _ _ ab,raw_signed8 _ _ _ _ _ ac⟩
  92     · exact ⟨_,_,_,_,.assignSeed _ _ _ _ sb,raw_copy_one8 copySuccess _ _ _ _ _ _ _ sc⟩
  93   | fundAllocate r funded allocated out amount tr al ass tb ab sb tc ac sc =>
  94     intro c hc
  95     simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  96     rcases hc with rfl | rfl | rfl
  97     · exact ⟨_,_,_,_,.transfer _ _ _ tb,raw_unsigned8 _ _ _ _ tc⟩
  98     · exact ⟨_,_,_,_,.allocateSeed _ _ _ _ _ ab,raw_signed8 _ _ _ _ _ ac⟩
  99     · exact ⟨_,_,_,_,.assignSeed _ _ _ _ sb,raw_copy_one8 copySuccess _ _ _ _ _ _ _ sc⟩
 100 
 101 theorem marker_system8
 102     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
 103     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
 104     (row : AspisContracts.RuntimeCpi.poolSystem u s)
 105     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
 106     (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
 107     (before : PhysicalAccountState) (r after : processor.SolanaPoolCpiRuntimeV1)
 108     (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
 109     (program : solana_pubkey.Pubkey) (master account payer systemAccount : solana_account_info.AccountInfo)
 110     (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
 111     (rent : solana_rent.Rent) (created : Option Usize)
 112     (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
 113       (r,[]) program master seeds account payer systemAccount planned rent = .ok (.Ok (ready,created),(after,calls)))
 114     (notSystem : (before key).copied_owner ≠ system) :
 115     systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
 116   obtain ⟨_,hn | ⟨seed,copy,hcall,rest⟩⟩ := marker_creation_result (logged solana)
 117     (r,[]) (after,calls) program master account payer systemAccount seeds planned ready rent created h
 118   · have hl := congrArg Prod.snd hn.2
 119     dsimp only at hl
 120     rw [hl]
 121     rfl
 122   · obtain ⟨recorded,he,trace⟩ := seed_creation_log solana clone payer account master systemAccount seed
 123       _ program seeds rent (r,[]) (after,calls) copy hcall
 124     simp only [List.nil_append] at he
 125     rw [he]
 126     exact seed_system8 u s v w row copySuccess system key systemId before payer account master
 127       systemAccount seed _ program seeds r after copy recorded trace notSystem
 128 
 129 set_option pp.fullNames true
 130 set_option pp.piBinderNames true
 131 #check @raw_signed8
 132 #print axioms raw_signed8
 133 #check @raw_unsigned8
 134 #print axioms raw_unsigned8
 135 #check @raw_copy_one8
 136 #print axioms raw_copy_one8
 137 #check @raw_copy_two8
 138 #print axioms raw_copy_two8
 139 #check @system_log8
 140 #print axioms system_log8
 141 #check @seed_system8
 142 #print axioms seed_system8
 143 #check @marker_system8
 144 #print axioms marker_system8
 145 end AspisRefine.Pool.VaultConfig.Prefix8
 146 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
e2258744ad4255059bfc9469286fb22e30f8650a4ec4d01befd7aec44ed7ea22  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalSystem8.lean
AspisRefine.Pool.VaultConfig.Prefix8.raw_signed8 : ∀ (r s : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s)),
  AspisX2.solana_program.program.invoke_signed ix infos seeds =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Prefix8.raw_signed8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke_signed]
AspisRefine.Pool.VaultConfig.Prefix8.raw_unsigned8 : ∀ (r s : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s)),
  AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Prefix8.raw_unsigned8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke]
AspisRefine.Pool.VaultConfig.Prefix8.raw_copy_one8 : ∀
  (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  (r s : AspisX2.processor.SolanaPoolCpiRuntimeV1) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (index : Aeneas.Std.Usize)
  (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos
        seeds index =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, s)),
  AspisX2.solana_program.program.invoke_signed ix infos seeds =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Prefix8.raw_copy_one8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke_signed]
AspisRefine.Pool.VaultConfig.Prefix8.raw_copy_two8 : ∀
  (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  (r s : AspisX2.processor.SolanaPoolCpiRuntimeV1) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (first second : Aeneas.Std.Usize)
  (copies : AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 r ix
        infos seeds first second =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copies, s)),
  AspisX2.solana_program.program.invoke_signed ix infos seeds =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Prefix8.raw_copy_two8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke_signed]
@AspisRefine.Pool.VaultConfig.Prefix8.system_log8 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (row : AspisContracts.RuntimeCpi.poolSystem u s) (system key : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (before : AspisX2.PhysicalAccountState) (calls : List (AspisRefine.Pool.Logged28.CallRecord R))
  (provenance :
    ∀ c ∈ calls,
      ∃ payer target config debit,
        AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction c) payer target config debit ∧
          AspisRefine.Pool.VaultConfig.System5.success c)
  (owner : (before key).copied_owner ≠ system),
  AspisX2.systemConfig5
      (AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls) key) =
    AspisX2.systemConfig5 (before key)
'AspisRefine.Pool.VaultConfig.Prefix8.system_log8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.Pool.VaultConfig.Prefix8.seed_system8 : ∀ (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (row : AspisContracts.RuntimeCpi.poolSystem u s)
  (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess) (system key : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (before : AspisX2.PhysicalAccountState) (payer account base systemAccount : AspisX2.solana_account_info.AccountInfo)
  (seed : Aeneas.Std.Str) (size : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)) (r after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (copy : AspisX2.account_write.AccountCopyV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (trace :
    AspisRefine.Pool.Logged28.LoggedSeedCalls solana payer account base systemAccount seed size owner seeds r copy after
      calls)
  (notSystem : (before key).copied_owner ≠ system),
  AspisX2.systemConfig5
      (AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls) key) =
    AspisX2.systemConfig5 (before key)
'AspisRefine.Pool.VaultConfig.Prefix8.seed_system8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.Pool.VaultConfig.Prefix8.marker_system8 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (row : AspisContracts.RuntimeCpi.poolSystem u s)
  (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess) (system key : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (before : AspisX2.PhysicalAccountState) (r after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (program : solana_pubkey.Pubkey) (master account payer systemAccount : AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (planned ready : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1) (rent : AspisX2.solana_rent.Rent)
  (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged solana) (r, [])
        program master seeds account payer systemAccount planned rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (ready, created), after, calls))
  (notSystem : (before key).copied_owner ≠ system),
  AspisX2.systemConfig5
      (AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls) key) =
    AspisX2.systemConfig5 (before key)
'AspisRefine.Pool.VaultConfig.Prefix8.marker_system8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultTerminalToken8

```lean
   1 import AspisVaultTerminalSystem8
   2 import AspisStateTokenStage9
   3 import contracts.RuntimeCpi_poolTokenTransferChecked
   4 
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Prefix8
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
   8 open Logged28 Combined30 Faithful31 Primitive3
   9 open AspisRefine.State.Fold9
  10 
  11 /-- Parsed non-native account read from the actual AccountInfo; source also
  12 passes every clean-vault check. No physical-state assertion is stored here. -/
  13 def ReadDomain8 (account : solana_account_info.AccountInfo) (source : Bool) : Prop :=
  14   ∃ guard release bytes token,
  15     solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release) ∧
  16     core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes ∧
  17     vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token) ∧
  18     token.is_native = false ∧ (source = true → Clean token)
  19 
  20 private theorem false8 (b : Bool) (h : ¬ b = true) : b = false := by
  21   cases b <;> simp_all
  22 
  23 theorem push_length8 (v out : alloc.vec.Vec U8) (x : U8)
  24     (h : alloc.vec.Vec.push v x = .ok out) : out.val.length = v.val.length + 1 := by
  25   unfold alloc.vec.Vec.push at h
  26   dsimp only at h
  27   split at h
  28   · have he := Result.ok_injective h
  29     cases he
  30     simp [alloc.vec.Vec.from_val,List.concat_eq_append]
  31   · exact False.elim (fail_not_ok h)
  32 
  33 theorem extend_length8 (v out : alloc.vec.Vec U8) (bytes : Slice U8)
  34     (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes = .ok out) :
  35     out.val.length = v.val.length + bytes.val.length := by
  36   unfold alloc.vec.Vec.extend_from_slice at h
  37   split at h
  38   · obtain ⟨xs,hxs,h⟩ := bind_ok_inv _ _ _ h
  39     have he := Result.ok_injective h
  40     cases he
  41     simpa only [alloc.vec.Vec.from_val,List.length_append] using
  42       congrArg (v.val.length + ·) xs.property
  43   · exact False.elim (fail_not_ok h)
  44 
  45 theorem data_shape8 (capacity : Usize) (tag decimals : U8)
  46     (first middle out : alloc.vec.Vec U8) (bytes : Slice U8)
  47     (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
  48     (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok middle)
  49     (hl : alloc.vec.Vec.push middle decimals = .ok out) (size : bytes.val.length = 8) :
  50     out.val.head? = some tag ∧ out.val.length = 10 := by
  51   obtain ⟨rest,hr⟩ := extend_head _ _ _ [] _ (initial_push _ _ _ hp) he
  52   obtain ⟨tail,ht⟩ := push_head _ _ _ _ rest hr hl
  53   refine ⟨by simp [ht],?_⟩
  54   rw [push_length8 _ _ _ hl,extend_length8 _ _ _ he,initial_push _ _ _ hp,size]
  55   rfl
  56 
  57 /-- Exact source checks, not SafeIx's tag-12-or-18 disjunction. -/
  58 theorem checked_instruction8
  59     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  60     (mint source destination authority : solana_pubkey.Pubkey)
  61     (amount : U32) (sb db : U64) (decimals bump : U8)
  62     (p : vault.LegacyWithdrawalTransferPlanV1)
  63     (h : vault.withdrawal_plan_from_checked_values_v1 mint source destination authority
  64       amount sb db decimals bump = .ok (.Ok p)) :
  65     transferChecked4 p.instruction source destination := by
  66   unfold vault.withdrawal_plan_from_checked_values_v1 at h
  67   simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
  68   split at h <;> accepted_steps h
  69   all_goals try (split at h <;> accepted_steps h)
  70   all_goals
  71     have he := core.result.Result.Ok.inj (Result.ok_injective h)
  72     cases he
  73     have shape := data_shape8 _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)
  74       (by simp [Array.to_slice,Array.length])
  75     refine ⟨by assumption,by simpa only [vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,alloc.vec.Vec.val] using shape.1,by simpa only [alloc.vec.Vec.val] using shape.2,
  76       {pubkey := source,is_signer := false,is_writable := true},
  77       {pubkey := destination,is_signer := false,is_writable := true},?_,?_,rfl,rfl⟩
  78     · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]
  79     · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]
  80 
  81 theorem identity_domain8
  82     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  83     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  84     (program pool destination : solana_pubkey.Pubkey)
  85     (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
  86     (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
  87     (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
  88     (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
  89       accounts destination amount hints = .ok (.Ok p)) :
  90     ∃ source dest,
  91       Slice.index_usize accounts 1#usize = .ok source ∧
  92       Slice.index_usize accounts 2#usize = .ok dest ∧ source.key ≠ dest.key ∧
  93       ReadDomain8 source true ∧ ReadDomain8 dest false ∧
  94       transferChecked4 p.instruction source.key dest.key := by
  95   unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  96   obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  97   dsimp only [Aeneas.Std.uncurry] at h
  98   cases res with
  99   | Err e => simp at h
 100   | Ok five =>
 101     obtain ⟨m,v,d,a,t,hm,hv,hd,ha,ht,he,ne⟩ := withdrawal_five_values eqRow accounts five back hf
 102     subst five
 103     simp [Array.index_usize,Array.make] at h
 104     accepted_steps h
 105     all_goals
 106       refine ⟨v,d,hv,hd,ne,?_,?_,checked_instruction8 metas _ _ _ _ _ _ _ _ _ p h⟩
 107       · refine ⟨_,_,_,_,by assumption,by assumption,
 108           parsed_token_branch9 _ _ _ (by assumption) (by assumption),false8 _ (by assumption),?_⟩
 109         intro _
 110         exact ⟨false8 _ (by assumption),by apply UScalar.eq_of_val_eq; simpa using (by assumption : _ = 0),
 111           false8 _ (by assumption),false8 _ (by assumption)⟩
 112       · exact ⟨_,_,_,_,by assumption,by assumption,
 113           parsed_token_branch9 _ _ _ (by assumption) (by assumption),false8 _ (by assumption),by simp⟩
 114 
 115 theorem terminal_domain8
 116     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
 117     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
 118     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 119     (masterAccount : solana_account_info.AccountInfo)
 120     (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
 121     (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
 122     (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
 123     (p : vault.LegacyWithdrawalTransferPlanV1)
 124     (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints = .ok (.Ok (some p))) :
 125     ∃ source dest,
 126       ReadDomain8 source true ∧ ReadDomain8 dest false ∧ source.key ≠ dest.key ∧
 127       transferChecked4 p.instruction source.key dest.key ∧
 128       (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = dest.key) := by
 129   cases hp : request.public with
 130   | PrivateTransfer payment =>
 131     simp only [pair_forest.plan_terminal_withdrawal_v1,hp] at h
 132     simp at h
 133   | Withdrawal payment =>
 134     simp only [pair_forest.plan_terminal_withdrawal_v1,hp,Aeneas.Std.lift,bind_ok] at h
 135     obtain ⟨tokens,hr,h⟩ := bind_ok_inv _ _ _ h
 136     pool_take
 137     pool_try
 138     pool_take
 139     pool_take
 140     obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
 141     cases res with
 142     | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
 143         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
 144     | Ok planned =>
 145       have he : planned = p := by
 146         simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
 147       subst planned
 148       obtain ⟨v,d,hv,hd,ne,rv,rd,built⟩ := identity_domain8 eqRow metas _ _ _ _ _ _ _ _ hplan
 149       obtain ⟨v',d',hv',hd',_,_,writable⟩ := withdrawal_plan_tokens9 eqRow metas _ _ _ _ _ _ _ _ hplan
 150       have sameV := Result.ok_injective (hv.symm.trans hv')
 151       have sameD := Result.ok_injective (hd.symm.trans hd')
 152       subst v'; subst d'
 153       exact ⟨v,d,rv,rd,ne,built,writable⟩
 154 
 155 /-- The only physical data used at settlement is the actual advanced prefix
 156 state. The planner's borrow is connected to entry, then transported through
 157 full data/owner preservation by System and the verifier. -/
 158 theorem physical_domain8
 159     (entry before : PhysicalAccountState)
 160     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
 161       (fun key => (entry key).copied_data.deref))
 162     (key token : solana_pubkey.Pubkey)
 163     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
 164     (owner : (entry key).copied_owner = token)
 165     (config : systemConfig5 (before key) = systemConfig5 (entry key))
 166     (source dest : solana_account_info.AccountInfo)
 167     (rs : ReadDomain8 source true) (rd : ReadDomain8 dest false)
 168     (ne : source.key ≠ dest.key) (addressed : key = source.key ∨ key = dest.key) :
 169     transferVault4 before source.key dest.key key := by
 170   refine ⟨addressed,?_⟩
 171   have own : (before key).copied_owner = token := (congrArg Prod.fst config).trans owner
 172   have data : (before key).copied_data = (entry key).copied_data := congrArg Prod.snd config
 173   rcases addressed with same | same
 174   · obtain ⟨g,release,bytes,t,hb,hd,hp,native,clean⟩ := rs
 175     have image := borrow source g release bytes hb hd
 176     rw [← same] at image
 177     have current : (before key).copied_data.deref = bytes := by
 178       rw [data]; exact image.symm
 179     refine ⟨t,token,tokenId,own,?_,?_,native,fun _ => clean rfl⟩
 180     · rw [current]; exact hp
 181     · rw [current,token_parse_length bytes t hp]; omega
 182   · obtain ⟨g,release,bytes,t,hb,hd,hp,native,_⟩ := rd
 183     have image := borrow dest g release bytes hb hd
 184     rw [← same] at image
 185     have current : (before key).copied_data.deref = bytes := by rw [data]; exact image.symm
 186     refine ⟨t,token,tokenId,own,?_,?_,native,?_⟩
 187     · rw [current]; exact hp
 188     · rw [current,token_parse_length bytes t hp]; omega
 189     · intro equal
 190       exact False.elim (ne (equal.symm.trans same))
 191 
 192 set_option pp.fullNames true
 193 set_option pp.piBinderNames true
 194 #check @push_length8
 195 #print axioms push_length8
 196 #check @extend_length8
 197 #print axioms extend_length8
 198 #check @data_shape8
 199 #print axioms data_shape8
 200 #check @terminal_domain8
 201 #print axioms terminal_domain8
 202 #check @physical_domain8
 203 #print axioms physical_domain8
 204 #check @checked_instruction8
 205 #print axioms checked_instruction8
 206 #check @identity_domain8
 207 #print axioms identity_domain8
 208 end AspisRefine.Pool.VaultConfig.Prefix8
 209 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
2f6988ed5571aec76f15e7950092d55e9f7f3f90270cdd52925704cad19ff837  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalToken8.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalToken8.lean:74:31: warning: This simp argument is unused:
  Array.length

Hint: Omit it from the simp argument list.
  [apply] simp [Array.to_slice]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTerminalToken8.lean:142:21: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Pool.VaultConfig.Prefix8.push_length8 : ∀ (v out : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
  (x : Aeneas.Std.U8) (h : v.push x = Aeneas.Std.Result.ok out), (↑out).length = (↑v).length + 1
'AspisRefine.Pool.VaultConfig.Prefix8.push_length8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Pool.VaultConfig.Prefix8.extend_length8 : ∀ (v out : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (h : Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8 v bytes = Aeneas.Std.Result.ok out),
  (↑out).length = (↑v).length + (↑bytes).length
'AspisRefine.Pool.VaultConfig.Prefix8.extend_length8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Pool.VaultConfig.Prefix8.data_shape8 : ∀ (capacity : Aeneas.Std.Usize) (tag decimals : Aeneas.Std.U8)
  (first middle out : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (hp : (Aeneas.Std.alloc.vec.Vec.with_capacity Aeneas.Std.U8 capacity).push tag = Aeneas.Std.Result.ok first)
  (he :
    Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8 first bytes = Aeneas.Std.Result.ok middle)
  (hl : middle.push decimals = Aeneas.Std.Result.ok out) (size : (↑bytes).length = 8),
  (↑out).head? = Option.some tag ∧ (↑out).length = 10
'AspisRefine.Pool.VaultConfig.Prefix8.data_shape8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (masterAccount : AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (start : Aeneas.Std.Usize) (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some p))),
  ∃ source dest,
    AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 source Bool.true ∧
      AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 dest Bool.false ∧
        source.key ≠ dest.key ∧
          AspisX2.transferChecked4 p.instruction source.key dest.key ∧
            ∀ (key : solana_pubkey.Pubkey),
              AspisX2.instructionWritable p.instruction key ↔ key = source.key ∨ key = dest.key
'AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.Pool.VaultConfig.Prefix8.physical_domain8 : ∀ (entry before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (key token : solana_pubkey.Pubkey) (tokenId : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = Aeneas.Std.Result.ok token)
  (owner : (entry key).copied_owner = token)
  (config : AspisX2.systemConfig5 (before key) = AspisX2.systemConfig5 (entry key))
  (source dest : AspisX2.solana_account_info.AccountInfo)
  (rs : AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 source Bool.true)
  (rd : AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 dest Bool.false) (ne : source.key ≠ dest.key)
  (addressed : key = source.key ∨ key = dest.key), AspisX2.transferVault4 before source.key dest.key key
'AspisRefine.Pool.VaultConfig.Prefix8.physical_domain8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8 : ∀
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (mint source destination authority : solana_pubkey.Pubkey) (amount : Aeneas.Std.U32) (sb db : Aeneas.Std.U64)
  (decimals bump : Aeneas.Std.U8) (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.vault.withdrawal_plan_from_checked_values_v1 mint source destination authority amount sb db decimals bump =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)),
  AspisX2.transferChecked4 p.instruction source destination
'AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly]
AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (program pool destination : solana_pubkey.Pubkey)
  (identity : AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (amount : Aeneas.Std.U32)
  (hints : Option AspisX2.vault.VaultBumpHintsV1) (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity accounts destination amount
        hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)),
  ∃ source dest,
    accounts.index_usize 1#usize = Aeneas.Std.Result.ok source ∧
      accounts.index_usize 2#usize = Aeneas.Std.Result.ok dest ∧
        source.key ≠ dest.key ∧
          AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 source Bool.true ∧
            AspisRefine.Pool.VaultConfig.Prefix8.ReadDomain8 dest Bool.false ∧
              AspisX2.transferChecked4 p.instruction source.key dest.key
'AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```
