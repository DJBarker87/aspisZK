# Round 9 complete statements and final axioms

Status: target not yet established. Numbered source is authoritative where the pretty-printer elides terms.

## AspisVaultTransactionScope9

```lean
   1 import AspisVaultTerminalConfig8
   2 
   3 /-! Round 9 interface audit. These are carrier/source-classification results,
   4 not an implementation configuration invariant. In particular, arbitrary
   5 transaction roots are not covered by the Pool endpoint contract. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultConfig.Scope9
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9 open AspisRefine.Pool Logged28 Combined30 Faithful31
  10 open AspisRefine.State.Log5 Primitive3
  11 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  12 
  13 /-- Source classification of the actual dispatcher, including all four routes. -/
  14 theorem dispatcher_source9
  15     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  16     (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
  17     (h : dispatchTrace5 program accounts data [] = .ok (.Ok (.Ok ()),log)) :
  18     ∃ kind, Write6.SourceLog solana program accounts kind log := by
  19   unfold dispatchTrace5 at h
  20   repeat' (trace_steps h; casesm _ × _)
  21   all_goals
  22     trace_steps h
  23     have he := Result.ok_injective h
  24     try casesm* _ × _
  25     cases he
  26     try casesm* Unit
  27     first
  28     | exact ⟨.initialize,.initialize _ _ _ _ _ (by assumption)⟩
  29     | exact ⟨.checkpoint,.checkpoint _ _ _ _ _ (by assumption)⟩
  30     | exact ⟨.deposit,.deposit _ _ _ _ _ (by assumption)⟩
  31     | exact ⟨.terminal,.terminal _ _ _ _ _ _ (by assumption)⟩
  32 
  33 /-- Every successful processor log belongs to one of the four actual emitted
  34 handler computations. No configuration assertion or externally chosen safe log
  35 is a premise. This is source coverage, not account-fold preservation. -/
  36 theorem processor_source9
  37     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  38     (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
  39     (h : processTrace5 program accounts data [] = .ok (.Ok (),log)) :
  40     ∃ kind, Write6.SourceLog solana program accounts kind log := by
  41   unfold processTrace5 at h
  42   trace_steps h
  43   all_goals
  44     have he := Result.ok_injective h
  45     cases he
  46     exact dispatcher_source9 program accounts data log (by assumption)
  47 
  48 /-- A genuinely arbitrary successful root is permitted by the carrier to change
  49 configuration. Its BEFORE image can be ANY supplied deployment-checked image.
  50 This is not a validator execution or a claim that such a root satisfies the
  51 adopted custody/source-realisation clauses. -/
  52 def changedState9 (before : PhysicalAccountState) (key owner : solana_pubkey.Pubkey) :
  53     PhysicalAccountState := by
  54   classical
  55   exact fun k =>
  56   if k = key then { before k with copied_owner := owner } else before k
  57 
  58 /-- Arbitrary nonempty successful prefixes can be retained exactly. This
  59 helper appends a root to a threaded prefix without changing any prefix root,
  60 its source evidence, primitive interpretations or endpoint contract. -/
  61 theorem append_root_thread9 (roots : List Execution21) (before middle final : PhysicalAccountState)
  62     (thread : Thread21 roots before middle) (root : Execution21)
  63     (entry : root.pre = middle) (exit : root.post = final) :
  64     Thread21 (roots ++ [root]) before final := by
  65   induction thread with
  66   | nil st =>
  67     exact .cons root [] st final entry (by rw [exit]; exact .nil final)
  68   | cons e es b a head tail ih =>
  69     exact .cons e (es ++ [root]) b final head (ih entry)
  70 
  71 /-- Literal ANY-root transaction composition is not a consequence of the Pool
  72 endpoint rows. Even with BEFORE=ENTRY, every root successful and the whole list
  73 threaded, append one unconstrained root and change the configuration. Every
  74 previous Pool root is retained verbatim, so all its RuntimeFaithfulPool6,
  75 EntryOwner, source and primitive facts remain available. The base is arbitrary;
  76 in particular it may be a post-AS8I deployment-checked clean vault image.
  77 This is an interface countermodel, not an on-chain counterexample. -/
  78 theorem arbitrary_roots_gap9
  79     (roots : List Execution21) (before middle : PhysicalAccountState)
  80     (thread : Thread21 roots before middle)
  81     (success : ∀ e ∈ roots, e.RootSuccess)
  82     (key owner : solana_pubkey.Pubkey)
  83     (different : owner ≠ (before key).copied_owner)
  84     (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
  85     (signers : List solana_pubkey.Pubkey) :
  86     ∃ transaction : Transaction21,
  87       transaction.before = before ∧ transaction.entry = before ∧
  88       transaction.committed = true ∧
  89       Thread21 transaction.instructions transaction.entry transaction.tentative ∧
  90       (∀ e ∈ transaction.instructions, e.RootSuccess) ∧
  91       (∀ e ∈ roots, e ∈ transaction.instructions) ∧
  92       AspisContracts.RuntimeAtomic6 transaction ∧
  93       configurationBytes (transaction.after key) ≠ configurationBytes (transaction.before key) := by
  94   let final := changedState9 middle key owner
  95   let last : Execution21 := .call ix accounts signers middle final true (.atom middle final)
  96   let transaction : Transaction21 :=
  97     { instructions := roots ++ [last], before := before, entry := before,
  98       tentative := final, rolledBack := before, committed := true }
  99   refine ⟨transaction,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
 100   · exact append_root_thread9 roots before middle final thread last rfl rfl
 101   · intro e member
 102     rcases List.mem_append.mp member with old | lastMember
 103     · exact success e old
 104     · obtain rfl := List.mem_singleton.mp lastMember
 105       rfl
 106   · intro e member
 107     exact List.mem_append_left _ member
 108   · intro failed
 109     cases failed
 110   · intro same
 111     have owners := congrArg Prod.fst same
 112     change (changedState9 middle key owner key).copied_owner = (before key).copied_owner at owners
 113     simp only [changedState9,ite_true] at owners
 114     exact different owners
 115 
 116 set_option pp.fullNames true
 117 set_option pp.piBinderNames true
 118 #check @dispatcher_source9
 119 #check @processor_source9
 120 #check @append_root_thread9
 121 #check @arbitrary_roots_gap9
 122 #print axioms dispatcher_source9
 123 #print axioms processor_source9
 124 #print axioms append_root_thread9
 125 #print axioms arbitrary_roots_gap9
 126 end AspisRefine.Pool.VaultConfig.Scope9
 127 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
2f11e2e2188baabdc68d51336ea3ada23762750edfa8051356821e7a451feb3a  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTransactionScope9.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTransactionScope9.lean:22:4: warning: Unused tactic linter: `trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTransactionScope9.lean:24:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultTransactionScope9.lean:26:8: warning: Unused tactic linter: `casesm* Unit` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisRefine.Pool.VaultConfig.Scope9.dispatcher_source9 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.dispatchTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Aeneas.Std.core.result.Result.Ok ()), log)),
  ∃ kind, AspisRefine.Pool.VaultConfig.Write6.SourceLog solana program accounts kind log
AspisRefine.Pool.VaultConfig.Scope9.processor_source9 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)),
  ∃ kind, AspisRefine.Pool.VaultConfig.Write6.SourceLog solana program accounts kind log
AspisRefine.Pool.VaultConfig.Scope9.append_root_thread9 : ∀ (roots : List AspisRefine.Payment.Execution21)
  (before middle final : AspisX2.PhysicalAccountState) (thread : AspisRefine.Payment.Thread21 roots before middle)
  (root : AspisRefine.Payment.Execution21) (entry : root.pre = middle) (exit : root.post = final),
  AspisRefine.Payment.Thread21 (roots ++ [root]) before final
AspisRefine.Pool.VaultConfig.Scope9.arbitrary_roots_gap9 : ∀ (roots : List AspisRefine.Payment.Execution21)
  (before middle : AspisX2.PhysicalAccountState) (thread : AspisRefine.Payment.Thread21 roots before middle)
  (success : ∀ e ∈ roots, e.RootSuccess) (key owner : solana_pubkey.Pubkey)
  (different : owner ≠ (before key).copied_owner) (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey),
  ∃ transaction,
    transaction.before = before ∧
      transaction.entry = before ∧
        transaction.committed = Bool.true ∧
          AspisRefine.Payment.Thread21 transaction.instructions transaction.entry transaction.tentative ∧
            (∀ e ∈ transaction.instructions, e.RootSuccess) ∧
              (∀ e ∈ roots, e ∈ transaction.instructions) ∧
                AspisContracts.RuntimeAtomic6 transaction ∧
                  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.after key) ≠
                    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (transaction.before key)
'AspisRefine.Pool.VaultConfig.Scope9.dispatcher_source9' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Scope9.processor_source9' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Scope9.append_root_thread9' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultConfig.Scope9.arbitrary_roots_gap9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
