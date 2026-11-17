# Round 7 complete source and elaborated checks

Status: target not yet established.

The source below is authoritative where the pretty-printer elides a term.

```lean
   1 import AspisVaultEveryWrite6
   2 import AspisStateTerminalBounds9
   3 import AspisStateRuntime6
   4 
   5 /-! Round 7 working component. This is a source-derived terminal WRITE-suffix
   6 result, not the requested successful-root configuration theorem. In particular,
   7 it makes no assertion that the preceding CPI priorWrite preserves configuration.
   8 No WRITE bounds or preservation callback is a top-level premise. -/
   9 noncomputable section
  10 namespace AspisRefine.Pool.VaultConfig.Fold7
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  12 open AspisRefine.Pool Logged28 Combined30 Faithful31
  13 open AspisRefine.State.Fold9
  14 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  15 
  16 /-- Induction on a checked WRITE suffix. The key exclusion is an intermediate
  17 source fact, discharged by every_write_ne_vault at the source-facing theorem.
  18 All boundary bounds refer to the recursively advanced physical predecessor. -/
  19 theorem checked_suffix_vault7 {R : Type}
  20     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
  21     (post : WriteDataPostState)
  22     (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
  23     (before : PhysicalAccountState) (log : List (Entry R)) (key : solana_pubkey.Pubkey)
  24     (checked : CheckedWrites9 post before log)
  25     (excluded : ∀ a start stop bytes answer,
  26       Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key) :
  27     fold u s v post before log key = before key := by
  28   induction log generalizing before with
  29   | nil => rfl
  30   | cons e rest ih =>
  31     cases e with
  32     | pool _ => exact False.elim checked
  33     | verifier _ => exact False.elim checked
  34     | WRITE a start stop bytes answer =>
  35       obtain ⟨_,ordered,size,bounds,success,tail⟩ := checked
  36       have frame := (boundary a start stop bytes before ordered size bounds success).2.2.2
  37       have different := excluded a start stop bytes answer (List.mem_cons_self)
  38       have unchanged := frame key (Ne.symm different)
  39       exact (ih (post a start stop bytes before) tail (by
  40         intro b lo hi data result member
  41         exact excluded b lo hi data result (List.mem_cons_of_mem _ member))).trans unchanged
  42 
  43 theorem terminal_write_suffix7
  44     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  45     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  46     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  47     (createExecute : SignedCopyOneSemantics)
  48     (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  49     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  50     (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  51     (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  52     (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  53     (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  54     (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  55     (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  56     (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  57     (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  58     (invoke : InvocationSemantics) (verifier : InvocationPostState)
  59     (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  60     (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
  61     (execute : SignedCopyTwoSemantics)
  62     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  63     (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
  64     (writePost : WriteDataPostState)
  65     (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
  66     (root : Execution21)
  67     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
  68       (fun key => (root.pre key).copied_data.deref))
  69     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  70     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  71     (runtime after : processor.SolanaPoolCpiRuntimeV1)
  72     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  73     (system token vaultKey : solana_pubkey.Pubkey)
  74     (systemId : solana_sdk_ids.system_program.id = .ok system)
  75     (entryOwner : Primitive3.EntryOwner accounts root)
  76     (vaultOwner : (root.pre vaultKey).copied_owner = token)
  77     (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
  78     (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent
  79       runtime unsigned signed verifier writePost root)
  80     (rootSuccess : root.RootSuccess)
  81     (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
  82     ∃ prior suffix : List (Entry processor.SolanaPoolCpiRuntimeV1),
  83       out = prior ++ suffix ∧ prior.all (fun e => !e.isWrite) = true ∧
  84       fold unsigned signed verifier writePost root.pre out vaultKey =
  85         fold unsigned signed verifier writePost root.pre prior vaultKey ∧
  86       root.post vaultKey = fold unsigned signed verifier writePost root.pre prior vaultKey ∧
  87       (∀ priorWrite tail a start stop bytes answer,
  88         out = priorWrite ++ .WRITE a start stop bytes answer :: tail →
  89         let predecessor := fold unsigned signed verifier writePost root.pre priorWrite
  90         start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
  91         stop.val ≤ (predecessor a.key).copied_data.deref.val.length ∧
  92         (∀ key, (writePost a start stop bytes predecessor key).copied_owner =
  93           (predecessor key).copied_owner ∧
  94           (writePost a start stop bytes predecessor key).copied_data.deref.val.length =
  95           (predecessor key).copied_data.deref.val.length) ∧
  96         writePost a start stop bytes predecessor vaultKey = predecessor vaultKey) := by
  97   obtain ⟨inputs,layout,verified,image,created,prior,suffix,_,logEq,noWrite,checked,bounds⟩ :=
  98     terminal_computed_write_bounds9 eqRow clone metas createExecute createBoundary unsigned signed
  99       createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
 100       invoke verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
 101       root.pre borrow program accounts data slot rent runtime after out h
 102   have excluded a start stop bytes answer
 103       (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ vaultKey :=
 104     Write6.every_write_ne_vault eqRow solana program system token vaultKey accounts .terminal out
 105       systemId (.terminal data slot rent runtime after out h) root entryOwner vaultOwner
 106       poolDistinct systemDistinct a start stop bytes answer member
 107   have suffixUnchanged : fold unsigned signed verifier writePost root.pre out vaultKey =
 108       fold unsigned signed verifier writePost root.pre prior vaultKey := by
 109     rw [logEq,AspisRefine.State.MarkerFold33.fold_append]
 110     exact checked_suffix_vault7 unsigned signed verifier writePost writeBoundary _ suffix vaultKey
 111       checked (by
 112         intro a start stop bytes answer member
 113         apply excluded a start stop bytes answer
 114         rw [logEq]
 115         exact List.mem_append_right _ member)
 116   refine ⟨prior,suffix,logEq,noWrite,suffixUnchanged,?_,?_⟩
 117   · exact (congrFun (runtimeFaithful31 rootSuccess after out h) vaultKey).trans suffixUnchanged
 118   · intro priorWrite tail a start stop bytes answer occurrence
 119     obtain ⟨_,ordered,size,bound,success⟩ := bounds priorWrite tail a start stop bytes answer occurrence
 120     have member : Entry.WRITE a start stop bytes answer ∈ out := by
 121       rw [occurrence]
 122       exact List.mem_append_right _ List.mem_cons_self
 123     have different := excluded a start stop bytes answer member
 124     have fields := AspisRefine.State.MarkerSize32.write_fields writePost writeBoundary
 125       a start stop bytes (fold unsigned signed verifier writePost root.pre priorWrite)
 126       ordered size bound success
 127     exact ⟨ordered,size,bound,fields,
 128       (writeBoundary a start stop bytes _ ordered size bound success).2.2.2 vaultKey (Ne.symm different)⟩
 129 
 130 /-- The named pending rollback clause implies literal configuration-byte
 131 identity for failed transactions. It is not treated as an adopted clause. -/
 132 theorem failed_configuration_bytes7 (transaction : Transaction21)
 133     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
 134     (failed : transaction.committed = false) (vaultKey : solana_pubkey.Pubkey) :
 135     Primitive3.configurationBytes (transaction.after vaultKey) =
 136       Primitive3.configurationBytes (transaction.before vaultKey) := by
 137   rw [runtimeAtomic6 failed]
 138 
 139 set_option pp.fullNames true
 140 set_option pp.piBinderNames true
 141 #check @checked_suffix_vault7
 142 #check @terminal_write_suffix7
 143 #check @failed_configuration_bytes7
 144 #print axioms checked_suffix_vault7
 145 #print axioms terminal_write_suffix7
 146 #print axioms failed_configuration_bytes7
 147 end AspisRefine.Pool.VaultConfig.Fold7
 148 end
```

Final exit-0 output:

```text
@AspisRefine.Pool.VaultConfig.Fold7.checked_suffix_vault7 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (post : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post) (before : AspisX2.PhysicalAccountState)
  (log : List (AspisRefine.Pool.Combined30.Entry R)) (key : solana_pubkey.Pubkey)
  (checked : AspisRefine.State.Fold9.CheckedWrites9 post before log)
  (excluded :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
      (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
      (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
      AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key),
  AspisRefine.Pool.Faithful31.fold u s v post before log key = before key
AspisRefine.Pool.VaultConfig.Fold7.terminal_write_suffix7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (root : AspisRefine.Payment.Execution21)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (root.pre key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (system token vaultKey : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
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
  ∃ prior suffix,
    out = prior ++ suffix ∧
      (prior.all fun e => !e.isWrite) = Bool.true ∧
        AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre out vaultKey =
            AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre prior vaultKey ∧
          root.post vaultKey =
              AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre prior vaultKey ∧
            ∀ (priorWrite tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
              (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize), ⋯
AspisRefine.Pool.VaultConfig.Fold7.failed_configuration_bytes7 : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (vaultKey : solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.after vaultKey) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.before vaultKey)
'AspisRefine.Pool.VaultConfig.Fold7.checked_suffix_vault7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultConfig.Fold7.terminal_write_suffix7' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Fold7.failed_configuration_bytes7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
