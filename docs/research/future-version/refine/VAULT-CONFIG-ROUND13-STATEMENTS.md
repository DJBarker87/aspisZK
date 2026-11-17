# Round 13 full sources, statements, hypotheses and final axiom audits

## docs/research/future-version/lean/refine/AspisVaultRootSequence13.lean

```lean
   1 import AspisVaultTerminalConfig8
   2 import AspisVaultPoolHandlers12
   3 import AspisVaultFreezeAuthority11
   4 
   5 /-! Round 13: operational root evidence, with no preservation field.
   6 EntryOwner remains named and pending. Conservation and deployment observation
   7 are out of scope. The mint observation list must include all matching-mint
   8 authority updates, including those in Pool roots, not only vault writes. -/
   9 noncomputable section
  10 namespace AspisRefine.Pool.VaultConfig.Sequence13
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  12 open Logged28 Combined30 Faithful31 Primitive3 Split11 Handlers12 NonPool11
  13 open AspisRefine.State.Log5
  14 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  15 
  16 /-- The three constructors contain only source equations, runtime contracts,
  17 metadata identity and trace threading. They do not contain byte invariants. -/
  18 inductive Root13 (pool token mint pda key : solana_pubkey.Pubkey)
  19     (initial : account_write.AccountCopyV1) (root : Execution21) (events : List Step11) : Prop where
  20   | terminal
  21     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  22     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  23     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  24     (createExecute : SignedCopyOneSemantics)
  25     (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  26     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  27     (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  28     (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  29     (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  30     (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  31     (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  32     (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  33     (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  34     (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  35     (invoke : InvocationSemantics) (verifier : InvocationPostState)
  36     (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  37     (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
  38     (execute : SignedCopyTwoSemantics)
  39     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  40     (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
  41     (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  42     (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
  43     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  44     (writePost : WriteDataPostState)
  45     (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
  46     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
  47       (fun key => (root.pre key).copied_data.deref))
  48     (accounts : Slice solana_account_info.AccountInfo)
  49     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  50     (runtime after : processor.SolanaPoolCpiRuntimeV1)
  51     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  52     (system : solana_pubkey.Pubkey)
  53     (systemId : solana_sdk_ids.system_program.id = .ok system)
  54     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  55     (entryOwner : Primitive3.EntryOwner accounts root)
  56     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  57     (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent
  58       runtime unsigned signed verifier writePost root)
  59     (h : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) : Root13 pool token mint pda key initial root events
  60   | handler
  61     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  62     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  63     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  64     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  65     (builders : SystemBuilders12)
  66     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  67     (system : solana_pubkey.Pubkey)
  68     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  69     (systemId : solana_sdk_ids.system_program.id = .ok system)
  70     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  71     (entryOwner : EntryOwner accounts root)
  72     (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
  73     (kind : Write6.HandlerKind) (otherHandlers : kind ≠ .terminal)
  74     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  75     (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
  76     (source : Write6.SourceLog solana pool accounts kind out) : Root13 pool token mint pda key initial root events
  77   | nonPool
  78     (program : solana_pubkey.Pubkey)
  79     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  80     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  81     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 program pool pda events)
  82     (different : program ≠ pool)
  83     (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
  84     (thread : Thread11 events (root.pre key) (root.post key)) :
  85     Root13 pool token mint pda key initial root events
  86 
  87 /-- A live state byte forces the legacy prefix to exist. -/
  88 theorem live_size13 (a : account_write.AccountCopyV1) (live : Live11 a) :
  89     109 ≤ a.copied_data.deref.val.length := by
  90   by_contra h
  91   have empty : a.copied_data.deref.val.drop 108 = [] := List.drop_eq_nil_iff.mpr (by omega)
  92   rcases live with h | h <;> simp [stateByte11,empty] at h
  93 
  94 /-- Round 8's stronger projection implies both later projections, without
  95 assuming the post-state's length. Its length follows from equality. -/
  96 theorem terminal_split13 (before after : account_write.AccountCopyV1)
  97     (live : Live11 before) (same : configurationBytes after = configurationBytes before) :
  98     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  99     stateByte11 after = stateByte11 before := by
 100   have bs := live_size13 before live
 101   have len := congrArg (fun c => c.2.length) same
 102   simp only [configurationBytes,List.length_append,List.length_take,List.length_drop] at len
 103   have az : 72 ≤ after.copied_data.deref.val.length := by omega
 104   exact configuration_split12 before after (by omega) az same
 105 
 106 theorem root_split13 (pool token mint pda key : solana_pubkey.Pubkey)
 107     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 108     (canonical : Canonical11 pool pda) (root : Execution21) (events : List Step11)
 109     (source : Root13 pool token mint pda key initial root events)
 110     (success : root.RootSuccess)
 111     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
 112     (live : Live11 (root.pre key)) :
 113     custodyConfigurationBytes (root.post key) = custodyConfigurationBytes initial ∧
 114     Live11 (root.post key) ∧
 115     (stateByte11 (root.post key) = stateByte11 (root.pre key) ∨
 116       ∃ e ∈ events, FreezeInstruction11 token mint e) := by
 117   have owner : (root.pre key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 118   cases source with
 119   | terminal =>
 120     have same : configurationBytes (root.post key) = configurationBytes (root.pre key) := by
 121       apply Prefix8.terminal_configuration8 (program := pool) (token := token) (vaultKey := key)
 122       all_goals assumption
 123     have split := terminal_split13 _ _ live same
 124     exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
 125   | handler =>
 126     have split : custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
 127         stateByte11 (root.post key) = stateByte11 (root.pre key) := by
 128       apply handler_custody_freeze12 (program := pool) (token := token) (mint := mint)
 129         (pda := pda) (initial := initial)
 130       all_goals assumption
 131     exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
 132   | nonPool program spl runtime origins different ordinary thread =>
 133     exact nonPool_root_split11 program token mint pool pda initial events spl runtime origins
 134       initialization canonical different ordinary _ _ thread entry live
 135 
 136 set_option pp.fullNames true
 137 set_option pp.piBinderNames true
 138 #check @root_split13
 139 #print axioms live_size13
 140 #print axioms terminal_split13
 141 #print axioms root_split13
 142 end AspisRefine.Pool.VaultConfig.Sequence13
 143 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
f29306a38ff05b6581bf7a12c5460b549f55b03204667a4cb133fddc1a457428  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultRootSequence13.lean
AspisRefine.Pool.VaultConfig.Sequence13.root_split13 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (root : AspisRefine.Payment.Execution21)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (source : AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial root events)
  (success : root.RootSuccess)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (root.pre key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 (root.pre key)),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (root.post key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Live11 (root.post key) ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 (root.post key) =
          AspisRefine.Pool.VaultConfig.Split11.stateByte11 (root.pre key) ∨
        ∃ e ∈ events, AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e)
'AspisRefine.Pool.VaultConfig.Sequence13.live_size13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Sequence13.terminal_split13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Sequence13.root_split13' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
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
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## docs/research/future-version/lean/refine/AspisVaultInitialLive13.lean

```lean
   1 import AspisVaultRootSequence13
   2 
   3 noncomputable section
   4 namespace AspisRefine.Pool.VaultConfig.Sequence13
   5 open Aeneas Aeneas.Std AspisX2 Split11
   6 
   7 /-- The initial live byte is obtained from the actual parser check, not an
   8 additional assumption about the physical initial copy. -/
   9 theorem initial_live13 (token mint pda : solana_pubkey.Pubkey)
  10     (initial : account_write.AccountCopyV1) (h : Initial11 token mint pda initial) : Live11 initial := by
  11   obtain ⟨_,_,parsed,parse,_,_,_⟩ := h
  12   unfold vault.parse_legacy_token_account_v1 at parse
  13   accepted_steps parse
  14   all_goals
  15     apply Or.inl
  16     have checked : ∃ x : U8,
  17         Slice.index_usize initial.copied_data.deref vault.TOKEN_ACCOUNT_STATE_OFFSET = .ok x ∧
  18         ¬ (x != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = true := by
  19       exact ⟨_,by assumption,by assumption⟩
  20     obtain ⟨x,index,ne⟩ := checked
  21     have eq : x = vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED := by
  22       simpa only [bne_iff_ne,not_not] using ne
  23     rw [eq] at index
  24     simp only [Slice.index_usize,vault.TOKEN_ACCOUNT_STATE_OFFSET,
  25       vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED] at index
  26     cases lookup : initial.copied_data.deref.val[108]? with
  27     | none => simp [lookup] at index
  28     | some value =>
  29       simp [lookup] at index
  30       simpa [stateByte11,List.head?_drop,lookup] using index
  31 
  32 #print axioms initial_live13
  33 end AspisRefine.Pool.VaultConfig.Sequence13
  34 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
ef6a6df8ca260178731a242804fe3b91f399f6740263a4231d007b14b9999b48  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultInitialLive13.lean
'AspisRefine.Pool.VaultConfig.Sequence13.initial_live13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array]

```

## docs/research/future-version/lean/refine/AspisVaultCommittedRoots13.lean

```lean
   1 import AspisVaultInitialLive13
   2 
   3 noncomputable section
   4 namespace AspisRefine.Pool.VaultConfig.Sequence13
   5 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11
   6 
   7 /-- Observation carrier, not a package of preservation assertions. -/
   8 abbrev ObservedRoot13 := Execution21 × List Step11
   9 
  10 def rootEvents13 (roots : List ObservedRoot13) : List Step11 := roots.flatMap Prod.snd
  11 
  12 def RootResult13 (token mint : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  13     (key : solana_pubkey.Pubkey) (r : ObservedRoot13) : Prop :=
  14   custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial ∧
  15   custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
  16   (stateByte11 (r.1.post key) = stateByte11 (r.1.pre key) ∨
  17     ∃ e ∈ r.2, FreezeInstruction11 token mint e)
  18 
  19 /-- Arbitrarily many roots, in order, with no disjoint-account condition. -/
  20 theorem committed_roots13 (pool token mint pda key : solana_pubkey.Pubkey)
  21     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  22     (canonical : Canonical11 pool pda) (roots : List ObservedRoot13)
  23     (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2)
  24     (success : ∀ r ∈ roots, r.1.RootSuccess)
  25     (before after : PhysicalAccountState)
  26     (thread : Thread21 (roots.map Prod.fst) before after)
  27     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  28     (live : Live11 (before key)) :
  29     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
  30     Live11 (after key) ∧
  31     (stateByte11 (after key) = stateByte11 (before key) ∨
  32       ∃ e ∈ rootEvents13 roots, FreezeInstruction11 token mint e) ∧
  33     (∀ r ∈ roots, RootResult13 token mint initial key r) := by
  34   induction roots generalizing before after with
  35   | nil =>
  36     cases thread
  37     exact ⟨entry,live,Or.inl rfl,by simp⟩
  38   | cons r rs ih =>
  39     cases thread with
  40     | cons _ _ _ _ first tail =>
  41       have one := root_split13 pool token mint pda key initial initialization canonical r.1 r.2
  42         (source r List.mem_cons_self) (success r List.mem_cons_self)
  43         (by rw [first]; exact entry) (by rw [first]; exact live)
  44       have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
  45         (fun x hx => success x (List.mem_cons_of_mem _ hx)) r.1.post after tail one.1 one.2.1
  46       refine ⟨rest.1,rest.2.1,?_,?_⟩
  47       · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
  48         · rcases one.2.2 with unchanged | ⟨e,mem,freeze⟩
  49           · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
  50           · exact Or.inr ⟨e,by simp only [rootEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
  51         · exact Or.inr ⟨e,by simp only [rootEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
  52       · intro x mem
  53         rcases List.mem_cons.mp mem with eq | later
  54         · subst x
  55           exact ⟨by rw [first]; exact entry,one.1,one.2.2⟩
  56         · exact rest.2.2.2 x later
  57 
  58 set_option pp.fullNames true
  59 set_option pp.piBinderNames true
  60 #check @committed_roots13
  61 #print axioms committed_roots13
  62 end AspisRefine.Pool.VaultConfig.Sequence13
  63 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
3c6fb0f9f2a55696a0690a165568a1eeac4747f7968e91e7af8adb53db30771c  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultCommittedRoots13.lean
AspisRefine.Pool.VaultConfig.Sequence13.committed_roots13 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
  (roots : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedRoot13)
  (source : ∀ r ∈ roots, AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial r.1 r.2)
  (success : ∀ r ∈ roots, r.1.RootSuccess) (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Payment.Thread21 (List.map Prod.fst roots) before after)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (before key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 (before key)),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (after key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Live11 (after key) ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 (after key) =
            AspisRefine.Pool.VaultConfig.Split11.stateByte11 (before key) ∨
          ∃ e ∈ AspisRefine.Pool.VaultConfig.Sequence13.rootEvents13 roots,
            AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e) ∧
        ∀ r ∈ roots, AspisRefine.Pool.VaultConfig.Sequence13.RootResult13 token mint initial key r
'AspisRefine.Pool.VaultConfig.Sequence13.committed_roots13' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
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
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## docs/research/future-version/lean/refine/AspisVaultTransactionSequence13.lean

```lean
   1 import AspisVaultCommittedRoots13
   2 
   3 /-! Round 13. Conditional composition over actual transaction endpoints.
   4 EntryOwner (inside Root13) and RuntimeAtomic6 remain named and pending.
   5 Conservation and the deployment observation are out of scope. -/
   6 noncomputable section
   7 namespace AspisX2
   8 open Aeneas Aeneas.Std AspisRefine.Payment
   9 
  10 /-- Raw fee/nonce preprocessing projection of RUNTIME-CUSTODY21's complete
  11 validator trace paragraph (quoted in AspisVaultFreezeGap10). Fees affect
  12 lamports; nonce advance may change System-owned data. This is a runtime
  13 CONTRACT hypothesis, not derived from the successful-root endpoint rows.
  14 It mentions neither custodyConfigurationBytes nor the vault state byte.
  15 Physical validator linkage remains required, including nonce owner checking. -/
  16 def _root_.AspisContracts.RUNTIME_CUSTODY21.preprocess13
  17     (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  18   solana_sdk_ids.system_program.id = .ok system ∧
  19   ∀ key, (t.entry key).copied_owner = (t.before key).copied_owner ∧
  20     ((t.entry key).copied_data = (t.before key).copied_data ∨
  21       (t.before key).copied_owner = system)
  22 end AspisX2
  23 
  24 namespace AspisRefine.Pool.VaultConfig.Sequence13
  25 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11 Handlers12 NonPool11
  26 
  27 abbrev ObservedTransaction13 := Transaction21 × List ObservedRoot13
  28 
  29 def transactionEvents13 (ts : List ObservedTransaction13) : List Step11 :=
  30   ts.flatMap (fun t => rootEvents13 t.2)
  31 
  32 /-- Ordered physical endpoints, including empty transactions and empty runs. -/
  33 def Transactions13 : List ObservedTransaction13 → PhysicalAccountState → PhysicalAccountState → Prop
  34   | [], before, after => before = after
  35   | t :: ts, before, after => t.1.before = before ∧ Transactions13 ts t.1.after after
  36 
  37 /-- Operational evidence only, expanded explicitly in the round-13 record.
  38 No custody, state-byte or mint-authority preservation field is stored. -/
  39 def CommittedTrace13 (pool system token mint pda key : solana_pubkey.Pubkey)
  40     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  41   t.1.committed = true ∧
  42   t.1.instructions = t.2.map Prod.fst ∧
  43   Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  44   (∀ r ∈ t.2, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess) ∧
  45   AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1
  46 
  47 def TransactionResult13 (token mint key : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  49   custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial ∧
  50   custodyConfigurationBytes (t.1.entry key) = custodyConfigurationBytes initial ∧
  51   custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧
  52   (stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
  53     ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e) ∧
  54   (∀ r ∈ t.2, RootResult13 token mint initial key r)
  55 
  56 theorem preprocessing_split13 (system token key : solana_pubkey.Pubkey)
  57     (t : Transaction21) (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
  58     (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
  59     custodyConfigurationBytes (t.entry key) = custodyConfigurationBytes (t.before key) ∧
  60     stateByte11 (t.entry key) = stateByte11 (t.before key) := by
  61   obtain ⟨own,bytes | nonce⟩ := preprocess.2 key
  62   · exact same_data_split12 _ _ (Prod.ext own bytes)
  63   · exact False.elim (distinct (owner.symm.trans nonce))
  64 
  65 /-- Induction invariant. The final theorem below supplies its initial domain
  66 from round 1's physical post-initialisation image. -/
  67 theorem transactions_fold13 (pool system token mint pda key : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
  70     (ts : List ObservedTransaction13)
  71     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  72     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  73     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  74     (live : Live11 (before key)) :
  75     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
  76     Live11 (after key) ∧
  77     (stateByte11 (after key) = stateByte11 (before key) ∨
  78       ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
  79     (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
  80   induction ts generalizing before after with
  81   | nil =>
  82     change before = after at thread
  83     subst after
  84     exact ⟨entry,live,Or.inl rfl,by simp⟩
  85   | cons t ts ih =>
  86     obtain ⟨first,tail⟩ := thread
  87     obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
  88     have base : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial := by
  89       rw [first]; exact entry
  90     have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst base).trans initialization.1
  91     have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
  92     have alive : Live11 (t.1.entry key) := by
  93       unfold Live11; rw [pre.2,first]; exact live
  94     rw [roots] at rootThread
  95     have result := committed_roots13 pool token mint pda key initial initialization canonical t.2
  96       (fun r mem => (evidence r mem).1) (fun r mem => (evidence r mem).2)
  97       t.1.entry t.1.tentative rootThread (pre.1.trans base) alive
  98     have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
  99     rw [← endpoint] at result
 100     have localChange : stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
 101         ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e := by
 102       rcases result.2.2.1 with same | freeze
 103       · exact Or.inl (same.trans pre.2)
 104       · exact Or.inr freeze
 105     have rest := ih (fun x mem => source x (List.mem_cons_of_mem _ mem))
 106       t.1.after after tail result.1 result.2.1
 107     refine ⟨rest.1,rest.2.1,?_,?_⟩
 108     · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
 109       · rcases localChange with unchanged | ⟨e,mem,freeze⟩
 110         · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
 111         · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
 112       · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
 113     · intro x mem
 114       rcases List.mem_cons.mp mem with eq | later
 115       · subst x
 116         exact ⟨base,pre.1.trans base,result.1,localChange,result.2.2.2⟩
 117       · exact rest.2.2.2 x later
 118 
 119 /-- THE committed-sequence composition: custody at every transaction and root
 120 boundary is initial custody, and every changed root/transaction/final state
 121 has a mint-authorised Freeze/Thaw witness in that very interval. -/
 122 theorem committed_sequence13 (pool system token mint pda key : solana_pubkey.Pubkey)
 123     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 124     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 125     (ts : List ObservedTransaction13)
 126     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 127     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 128     (postInitialization : before key = initial) :
 129     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 130     Live11 (after key) ∧
 131     (stateByte11 (after key) = stateByte11 initial ∨
 132       ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
 133     (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
 134   have result := transactions_fold13 pool system token mint pda key initial initialization canonical distinct
 135     ts source before after thread (by rw [postInitialization])
 136     (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
 137   simpa only [postInitialization] using result
 138 
 139 /-- Initial None is propagated through ONE complete matching-mint history,
 140 including Pool-root mint observations, by the unchanged SPL row from round 11.
 141 Neither per-root None nor per-transaction None is a hypothesis. -/
 142 theorem committed_sequence_initial_none13 (pool system token mint pda key : solana_pubkey.Pubkey)
 143     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 144     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 145     (ts : List ObservedTransaction13)
 146     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 147     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 148     (postInitialization : before key = initial)
 149     (mintAfter : Step11 → Option solana_pubkey.Pubkey)
 150     (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (transactionEvents13 ts) mintAfter)
 151     (mintHistory : MintHistory11 mintAfter (transactionEvents13 ts) none) :
 152     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 153     stateByte11 (after key) = stateByte11 initial ∧
 154     (∀ t ∈ ts, TransactionResult13 token mint key initial t ∧
 155       stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∧
 156       ∀ r ∈ t.2, stateByte11 (r.1.post key) = stateByte11 (r.1.pre key)) := by
 157   have result := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 158     ts source before after thread postInitialization
 159   have noneAt := mint_none_persists11 (transactionEvents13 ts) mintAfter splMint mintHistory
 160   have noFreeze : ∀ e ∈ transactionEvents13 ts, ¬ FreezeInstruction11 token mint e :=
 161     fun e mem => freeze_none11 token mint e (noneAt e mem)
 162   have member (t : ObservedTransaction13) (ht : t ∈ ts) (e : Step11) (he : e ∈ rootEvents13 t.2) :
 163       e ∈ transactionEvents13 ts := List.mem_flatMap.mpr ⟨t,ht,he⟩
 164   refine ⟨result.1,?_,?_⟩
 165   · rcases result.2.2.1 with same | ⟨e,mem,freeze⟩
 166     · exact same
 167     · exact False.elim (noFreeze e mem freeze)
 168   · intro t ht
 169     have tx := result.2.2.2 t ht
 170     refine ⟨tx,?_,?_⟩
 171     · rcases tx.2.2.2.1 with same | ⟨e,mem,freeze⟩
 172       · exact same
 173       · exact False.elim (noFreeze e (member t ht e mem) freeze)
 174     · intro r hr
 175       rcases (tx.2.2.2.2 r hr).2.2 with same | ⟨e,mem,freeze⟩
 176       · exact same
 177       · exact False.elim (noFreeze e (member t ht e (List.mem_flatMap.mpr ⟨r,hr,mem⟩)) freeze)
 178 
 179 /-- Failed transactions have only the separate, named PENDING RuntimeAtomic6
 180 case. No successful-root row is used to infer rollback. -/
 181 theorem failed_transaction13 (t : Transaction21)
 182     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false)
 183     (key : solana_pubkey.Pubkey) :
 184     custodyConfigurationBytes (t.after key) = custodyConfigurationBytes (t.before key) ∧
 185     stateByte11 (t.after key) = stateByte11 (t.before key) :=
 186   failed_custody_freeze12 t runtimeAtomic6 failed key
 187 
 188 set_option pp.fullNames true
 189 set_option pp.piBinderNames true
 190 #check @committed_sequence13
 191 #check @committed_sequence_initial_none13
 192 #check @failed_transaction13
 193 #print axioms preprocessing_split13
 194 #print axioms transactions_fold13
 195 #print axioms committed_sequence13
 196 #print axioms committed_sequence_initial_none13
 197 #print axioms failed_transaction13
 198 end AspisRefine.Pool.VaultConfig.Sequence13
 199 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
b66f3312df809b24daf39ea12024d92e69839b453bc554e5b5e38a303a14ed66  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTransactionSequence13.lean
AspisRefine.Pool.VaultConfig.Sequence13.committed_sequence13 : ∀ (pool system token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (distinct : token ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
  (postInitialization : before key = initial),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (after key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Live11 (after key) ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 (after key) =
            AspisRefine.Pool.VaultConfig.Split11.stateByte11 initial ∨
          ∃ e ∈ AspisRefine.Pool.VaultConfig.Sequence13.transactionEvents13 ts,
            AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e) ∧
        ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.TransactionResult13 token mint key initial t
AspisRefine.Pool.VaultConfig.Sequence13.committed_sequence_initial_none13 : ∀
  (pool system token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (distinct : token ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
  (postInitialization : before key = initial)
  (mintAfter : AspisRefine.Pool.VaultConfig.Split11.Step11 → Option solana_pubkey.Pubkey)
  (splMint :
    AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11
      (AspisRefine.Pool.VaultConfig.Sequence13.transactionEvents13 ts) mintAfter)
  (mintHistory :
    AspisRefine.Pool.VaultConfig.NonPool11.MintHistory11 mintAfter
      (AspisRefine.Pool.VaultConfig.Sequence13.transactionEvents13 ts) Option.none),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (after key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 (after key) =
        AspisRefine.Pool.VaultConfig.Split11.stateByte11 initial ∧
      ∀ t ∈ ts,
        AspisRefine.Pool.VaultConfig.Sequence13.TransactionResult13 token mint key initial t ∧
          AspisRefine.Pool.VaultConfig.Split11.stateByte11 (t.1.after key) =
              AspisRefine.Pool.VaultConfig.Split11.stateByte11 (t.1.before key) ∧
            ∀ r ∈ t.2,
              AspisRefine.Pool.VaultConfig.Split11.stateByte11 (r.1.post key) =
                AspisRefine.Pool.VaultConfig.Split11.stateByte11 (r.1.pre key)
AspisRefine.Pool.VaultConfig.Sequence13.failed_transaction13 : ∀ (t : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = Bool.false) (key : solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (t.after key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (t.before key) ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 (t.after key) =
      AspisRefine.Pool.VaultConfig.Split11.stateByte11 (t.before key)
'AspisRefine.Pool.VaultConfig.Sequence13.preprocessing_split13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.system_program.id]
'AspisRefine.Pool.VaultConfig.Sequence13.transactions_fold13' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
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
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Sequence13.committed_sequence13' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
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
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Sequence13.committed_sequence_initial_none13' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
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
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Sequence13.failed_transaction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## docs/research/future-version/lean/refine/contracts/RUNTIME_CUSTODY21_preprocess13.lean

```lean
   1 import AspisVaultTransactionSequence13
   2 
   3 /-! Keyed facade for AspisContracts.RUNTIME_CUSTODY21.preprocess13.
   4 Raw fee/nonce preprocessing, projected from the complete-validator-trace
   5 paragraph. It remains a contract hypothesis; root endpoint rows do not imply
   6 it. No new axiom or physical validator instance is established. -/
   7 #print axioms AspisContracts.RUNTIME_CUSTODY21.preprocess13
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
b164b86509bf25f0b205a7d9cc632800640f06cf4a33094cae858a803a186794  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RUNTIME_CUSTODY21_preprocess13.lean
'AspisContracts.RUNTIME_CUSTODY21.preprocess13' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.system_program.id]

```
