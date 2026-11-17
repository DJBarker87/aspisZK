# Round 12 STOP: complete source and printed statements

Status: target not yet established. Interface counterexample, not deployed execution.

```lean
   1: import AspisVaultTraceComplete6
   2: 
   3: /-! Round 12 STOP: the named non-Pool contract has no completeness clause.
   4: A raw-complete, successful non-Pool root can have a nonempty child occurrence
   5: list while its Root13 evidence uses []. This is a countermodel to the proposed
   6: inference from the current interfaces, not a physical validator execution.
   7: No new runtime hypothesis or decoder relation is installed. -/
   8: noncomputable section
   9: namespace AspisRefine.Pool.VaultCons.BridgeStop12
  10: open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  11: open AspisRefine.Pool.VaultConfig.Split11
  12: open AspisRefine.Pool.VaultConfig.Sequence13
  13: open Trace6
  14: 
  15: /-- Fixed interpretations for this interface test; no arbitrary-effect premise. -/
  16: def identityExec12 : Exec6 := fun _ s => some s
  17: 
  18: def testRoot12 (ix child : solana_instruction.Instruction)
  19:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) : Execution21 :=
  20:   .call ix infos [] state state true
  21:     (.call child infos [] state state true (.atom state state))
  22: 
  23: /-- All non-Pool semantic projections really are satisfiable on the empty
  24: observation list. Neither initial/canonical domain satisfiability is assumed. -/
  25: theorem empty_nonPool_evidence12
  26:     (pool token mint pda key : solana_pubkey.Pubkey)
  27:     (initial : account_write.AccountCopyV1)
  28:     (ix child : solana_instruction.Instruction)
  29:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
  30:     (different : ix.program_id ≠ pool) :
  31:     Root13 pool token mint pda key initial (testRoot12 ix child infos state) [] := by
  32:   apply Root13.nonPool (program := ix.program_id)
  33:   · simp [AspisContracts.SPL_LEGACY_EXEC21.custodySplit11]
  34:   · simp [AspisContracts.RUNTIME_CUSTODY21.custodySplit11]
  35:   · simp [AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11]
  36:   · exact different
  37:   · simp
  38:   · rfl
  39: 
  40: /-- The very SAME tree, including its child, is observed and validator.
  41: Its raw recursive execution and endpoint conditions hold, not merely endpoints. -/
  42: theorem complete_testRoot12 (ix child : solana_instruction.Instruction)
  43:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) :
  44:     AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12
  45:       (testRoot12 ix child infos state) (testRoot12 ix child infos state) := by
  46:   exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  47: 
  48: /-- Nonempty CHILD content, even when the top-level occurrence is excluded. -/
  49: theorem missing_child12 (ix child : solana_instruction.Instruction)
  50:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) :
  51:     (occurrences6 [0] [ix.program_id]
  52:       (.call child infos [] state state true (.atom state state))).length = 1 ∧
  53:     (occurrences6 [] [] (testRoot12 ix child infos state)).length = 2 := by
  54:   exact ⟨rfl,rfl⟩
  55: 
  56: /-- Counterexample to occurrence-completeness of Root13's non-Pool events,
  57: even in the presence of the requested raw complete-trace row. The mismatch
  58: persists whether one counts the root or only its child (missing_child12). -/
  59: theorem no_operational_bridge12
  60:     (pool token mint pda key : solana_pubkey.Pubkey)
  61:     (initial : account_write.AccountCopyV1)
  62:     (ix child : solana_instruction.Instruction)
  63:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
  64:     (different : ix.program_id ≠ pool) :
  65:     ∃ root : Execution21,
  66:       AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12 root root ∧
  67:       Root13 pool token mint pda key initial root [] ∧ root.RootSuccess ∧
  68:       (occurrences6 [] [] root).length = 2 := by
  69:   exact ⟨testRoot12 ix child infos state,complete_testRoot12 ix child infos state,
  70:     empty_nonPool_evidence12 pool token mint pda key initial ix child infos state different,
  71:     rfl,rfl⟩
  72: 
  73: /-- The counterexample also survives the selected-vault filter whenever the
  74: chosen child instruction mentions that key. This is test instruction data,
  75: not an extra premise proposed for a release bridge. -/
  76: theorem selected_vault_counterexample12
  77:     (pool token mint pda key : solana_pubkey.Pubkey)
  78:     (initial : account_write.AccountCopyV1)
  79:     (ix child : solana_instruction.Instruction)
  80:     (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
  81:     (different : ix.program_id ≠ pool)
  82:     (touch : ∃ m ∈ child.accounts.val, m.pubkey = key) :
  83:     ∃ root : Execution21,
  84:       AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12 root root ∧
  85:       Root13 pool token mint pda key initial root [] ∧ root.RootSuccess ∧
  86:       vaultOccurrences6 key root ≠ [] := by
  87:   classical
  88:   refine ⟨testRoot12 ix child infos state,complete_testRoot12 ix child infos state,
  89:     empty_nonPool_evidence12 pool token mint pda key initial ix child infos state different,
  90:     rfl,?_⟩
  91:   have member : (⟨[0],(child,[ix.program_id]),state,state⟩ : Occurrence6) ∈
  92:       vaultOccurrences6 key (testRoot12 ix child infos state) := by
  93:     apply List.mem_filter.mpr
  94:     constructor
  95:     · simp [testRoot12,occurrences6]
  96:     · exact decide_eq_true touch
  97:   intro empty
  98:   rw [empty] at member
  99:   exact List.not_mem_nil member
 100: 
 101: /-- A fixed validator DOES determine the raw tree. This equality cannot link
 102: that tree to the independent source log or Step11 list. -/
 103: theorem fixed_validator_unique12 (writes : Writes6) (exec : Exec6)
 104:     (validator first second : Execution21)
 105:     (a : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator first)
 106:     (b : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator second) :
 107:     first = second := a.1.trans b.1.symm
 108: 
 109: set_option pp.fullNames true
 110: set_option pp.piBinderNames true
 111: #check @empty_nonPool_evidence12
 112: #check @complete_testRoot12
 113: #check @missing_child12
 114: #check @no_operational_bridge12
 115: #check @selected_vault_counterexample12
 116: #check @fixed_validator_unique12
 117: #print axioms empty_nonPool_evidence12
 118: #print axioms complete_testRoot12
 119: #print axioms missing_child12
 120: #print axioms no_operational_bridge12
 121: #print axioms selected_vault_counterexample12
 122: #print axioms fixed_validator_unique12
 123: end AspisRefine.Pool.VaultCons.BridgeStop12
 124: end
```

## Final compiler stdout

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
3cdbb02ca742e4090214d1e36ef31946a6c17f3378984b863c14c6d9e4abd727  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultOperationalBridgeStop12.lean
AspisRefine.Pool.VaultCons.BridgeStop12.empty_nonPool_evidence12 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (ix child : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (state : AspisX2.PhysicalAccountState)
  (different : ix.program_id ≠ pool),
  AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
    (AspisRefine.Pool.VaultCons.BridgeStop12.testRoot12 ix child infos state) []
AspisRefine.Pool.VaultCons.BridgeStop12.complete_testRoot12 : ∀ (ix child : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (state : AspisX2.PhysicalAccountState),
  AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq AspisRefine.Pool.VaultCons.BridgeStop12.identityExec12
    (AspisRefine.Pool.VaultCons.BridgeStop12.testRoot12 ix child infos state)
    (AspisRefine.Pool.VaultCons.BridgeStop12.testRoot12 ix child infos state)
AspisRefine.Pool.VaultCons.BridgeStop12.missing_child12 : ∀ (ix child : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (state : AspisX2.PhysicalAccountState),
  (AspisRefine.Pool.VaultCons.Trace6.occurrences6 [0] [ix.program_id]
          (AspisRefine.Payment.Execution21.call child infos [] state state Bool.true
            (AspisRefine.Payment.Execution21.atom state state))).length =
      1 ∧
    (AspisRefine.Pool.VaultCons.Trace6.occurrences6 [] []
          (AspisRefine.Pool.VaultCons.BridgeStop12.testRoot12 ix child infos state)).length =
      2
AspisRefine.Pool.VaultCons.BridgeStop12.no_operational_bridge12 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (ix child : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (state : AspisX2.PhysicalAccountState)
  (different : ix.program_id ≠ pool),
  ∃ root,
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq AspisRefine.Pool.VaultCons.BridgeStop12.identityExec12 root
        root ∧
      AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial root [] ∧
        root.RootSuccess ∧ (AspisRefine.Pool.VaultCons.Trace6.occurrences6 [] [] root).length = 2
AspisRefine.Pool.VaultCons.BridgeStop12.selected_vault_counterexample12 : ∀
  (pool token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (ix child : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (state : AspisX2.PhysicalAccountState) (different : ix.program_id ≠ pool)
  (touch : ∃ m ∈ ↑child.accounts, m.pubkey = key),
  ∃ root,
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq AspisRefine.Pool.VaultCons.BridgeStop12.identityExec12 root
        root ∧
      AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial root [] ∧
        root.RootSuccess ∧ AspisRefine.Pool.VaultCons.Trace6.vaultOccurrences6 key root ≠ []
AspisRefine.Pool.VaultCons.BridgeStop12.fixed_validator_unique12 : ∀
  (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6) (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
  (validator first second : AspisRefine.Payment.Execution21)
  (a : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator first)
  (b : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator second), first = second
'AspisRefine.Pool.VaultCons.BridgeStop12.empty_nonPool_evidence12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultCons.BridgeStop12.complete_testRoot12' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.BridgeStop12.missing_child12' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.BridgeStop12.no_operational_bridge12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultCons.BridgeStop12.selected_vault_counterexample12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultCons.BridgeStop12.fixed_validator_unique12' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
