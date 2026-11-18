# Round 17 — complete numbered source statements and final audits

These are conditional source/runtime accounting theorems. Status: target not yet established.

## AspisVaultSequenceSolvency17.lean

```lean
   1 import AspisVaultTransactionAccounting16
   2
   3 /-! Round 17. Finite-sequence arithmetic on the accepted CONFIG domain.
   4 The positional root/transaction balances are retained alongside the sum.
   5 RuntimePoolNestedOutcome15 is an instance of the adopted compiler/translation
   6 class: see the classification in VAULT-CONS-20261117.md (AllocatorABICompilerSourceToELF,
   7 pin-record F1/F2). EntryOwner and RuntimeOwnerChange8 remain named pending.
   8 Failed transactions use only the separate named pending RuntimeAtomic6 theorem.
   9 Broader composition/composed security conservation, deployment, Frozen coverage,
  10 round-6 custody exclusion, NULLIFIER and double-spend are out of scope. -/
  11 noncomputable section
  12 namespace AspisRefine.Pool.VaultCons.Sequence17
  13 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  14 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  15 open AspisRefine.Pool.VaultConfig.Sequence13 Hybrid16
  16
  17 /-- Outer sum is over transaction positions; each flow's inner sum is over
  18 that transaction's ordered root receipt lists. The unchanged
  19 transactionBalances4 below retains the corresponding physical endpoints. -/
  20 def sequenceSum17 (flow : List Receipt1 → Nat) (observations : Observations1) : Nat :=
  21   (observations.map (fun rss => flow rss.flatten)).sum
  22
  23 /-- Pure telescoping of the round-16 conclusion, not a new runtime contract.
  24 The input balances here are DISCHARGED by per_committed_transaction16 in the
  25 principal theorem, never added as an execution hypothesis there. -/
  26 theorem telescope17 (pool token key : solana_pubkey.Pubkey)
  27     (ts : List ObservedTransaction13) (observations : Observations1)
  28     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  29     (balances : transactionBalances4 pool token key ts observations) :
  30     ledgerValue3 (after key) + sequenceSum17 (debits16 pool token key) observations =
  31       ledgerValue3 (before key) + sequenceSum17 (deposits16 pool token key) observations +
  32         sequenceSum17 (credits16 pool token key) observations := by
  33   induction ts generalizing observations before after with
  34   | nil =>
  35     cases observations with
  36     | nil =>
  37       change before = after at thread
  38       subst after
  39       simp [sequenceSum17]
  40     | cons rss rest => exact False.elim balances
  41   | cons t ts ih =>
  42     cases observations with
  43     | nil => exact False.elim balances
  44     | cons rss rest =>
  45       obtain ⟨first,tail⟩ := thread
  46       obtain ⟨_,_,one,later⟩ := balances
  47       have equation := balance_equation16 pool token key _ _ rss.flatten one
  48       have remaining := ih rest t.1.after after tail later
  49       have start := congrArg (fun st => ledgerValue3 (st key)) first
  50       simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
  51       omega
  52
  53 /-- Principal conditional source/runtime sequence theorem, for EVERY finite
  54 committed CONFIG sequence from round 1's physical base, including the empty
  55 sequence. Every operational hypothesis is identical to round 16. The result
  56 retains root and transaction attribution and genuine Some endpoint amounts. -/
  57 theorem committed_sequence_conservation17
  58     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  59     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  60     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  61     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  62     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  63     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  64     (postInitialization : before key = initial) :
  65     (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
  66     transactionBalances4 pool token key ts observations ∧
  67     ∃ aBase aEnd : Nat,
  68       vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  69       aEnd + sequenceSum17 (debits16 pool token key) observations =
  70         aBase + sequenceSum17 (deposits16 pool token key) observations +
  71           sequenceSum17 (credits16 pool token key) observations := by
  72   have result := per_committed_transaction16 pool system token mint pda key initial initialization canonical distinct
  73     ts observations source evidence before after thread postInitialization
  74   have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
  75     ts source before after thread postInitialization
  76   refine ⟨result.1,result.2,ledgerValue3 (before key),ledgerValue3 (after key),?_,?_,
  77     telescope17 pool token key ts observations before after thread result.2⟩
  78   · exact custody_amount16 token mint pda initial _ initialization (by rw [postInitialization])
  79       (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  80   · exact custody_amount16 token mint pda initial _ initialization config.1 config.2.1
  81
  82 /-- Nat-safe solvency: recorded withdrawals plus final physical amount cover
  83 base plus recorded deposits. U consists of explicit nonnegative external
  84 credits, not a residual. Same hypotheses as conservation; no solvency premise. -/
  85 theorem committed_sequence_solvency17
  86     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  87     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  88     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  89     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  90     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  91     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  92     (postInitialization : before key = initial) :
  93     ∃ aBase aEnd : Nat,
  94       vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  95       aBase + sequenceSum17 (deposits16 pool token key) observations ≤
  96         aEnd + sequenceSum17 (debits16 pool token key) observations := by
  97   obtain ⟨_,_,a,b,base,finish,equation⟩ := committed_sequence_conservation17
  98     pool system token mint pda key initial initialization canonical distinct ts observations source evidence
  99     before after thread postInitialization
 100   exact ⟨a,b,base,finish,by omega⟩
 101
 102 /-- Separate failed-transaction case. ONLY named pending RuntimeAtomic6
 103 supplies rollback, including outer aborts without a returned source log.
 104 The empty EFFECTIVE flow is used, never an attempted instruction log. -/
 105 theorem failed_transaction_amount17 (pool token key : solana_pubkey.Pubkey) (t : Transaction21)
 106     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
 107     vaultAmount1 (t.after key) = vaultAmount1 (t.before key) ∧
 108     (∀ a : Nat, vaultAmount1 (t.before key) = some a → Balance4 pool token key t.before t.after []) := by
 109   have endpoint := runtimeAtomic6 failed
 110   refine ⟨by rw [endpoint],?_⟩
 111   intro a observed
 112   exact ⟨a,a,observed,by rw [endpoint]; exact observed,by simp [totals4]⟩
 113
 114 set_option pp.fullNames true
 115 set_option pp.piBinderNames true
 116 #check @committed_sequence_conservation17
 117 #check @committed_sequence_solvency17
 118 #check @failed_transaction_amount17
 119 #print axioms telescope17
 120 #print axioms committed_sequence_conservation17
 121 #print axioms committed_sequence_solvency17
 122 #print axioms failed_transaction_amount17
 123 end AspisRefine.Pool.VaultCons.Sequence17
 124 end
```

## VAULT-CONS-r17-sequence-01

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
8417a1599df439b80e4afdb1a0b1b8dffaacd263b0e7d56c5e5853253f9babaa  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultSequenceSolvency17.lean
AspisRefine.Pool.VaultCons.Sequence17.committed_sequence_conservation17 : ∀
  (pool system token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (distinct : token ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1)
  (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (evidence :
    List.Forall₂ (AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 pool system token mint pda key initial) ts
      observations)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
  (postInitialization : before key = initial),
  (∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.TransactionResult13 token mint key initial t) ∧
    AspisRefine.Pool.VaultCons.transactionBalances4 pool token key ts observations ∧
      ∃ aBase aEnd,
        AspisRefine.Pool.VaultCons.vaultAmount1 (before key) = Option.some aBase ∧
          AspisRefine.Pool.VaultCons.vaultAmount1 (after key) = Option.some aEnd ∧
            aEnd +
                AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
                  (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key) observations =
              aBase +
                  AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
                    (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key) observations +
                AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
                  (AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key) observations
AspisRefine.Pool.VaultCons.Sequence17.committed_sequence_solvency17 : ∀
  (pool system token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (distinct : token ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1)
  (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (evidence :
    List.Forall₂ (AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 pool system token mint pda key initial) ts
      observations)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
  (postInitialization : before key = initial),
  ∃ aBase aEnd,
    AspisRefine.Pool.VaultCons.vaultAmount1 (before key) = Option.some aBase ∧
      AspisRefine.Pool.VaultCons.vaultAmount1 (after key) = Option.some aEnd ∧
        aBase +
            AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
              (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key) observations ≤
          aEnd +
            AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
              (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key) observations
AspisRefine.Pool.VaultCons.Sequence17.failed_transaction_amount17 : ∀ (pool token key : solana_pubkey.Pubkey)
  (t : AspisRefine.Payment.Transaction21) (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t)
  (failed : t.committed = Bool.false),
  AspisRefine.Pool.VaultCons.vaultAmount1 (t.after key) = AspisRefine.Pool.VaultCons.vaultAmount1 (t.before key) ∧
    ∀ (a : ℕ),
      AspisRefine.Pool.VaultCons.vaultAmount1 (t.before key) = Option.some a →
        AspisRefine.Pool.VaultCons.Balance4 pool token key t.before t.after []
'AspisRefine.Pool.VaultCons.Sequence17.telescope17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Sequence17.committed_sequence_conservation17' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultCons.Sequence17.committed_sequence_solvency17' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultCons.Sequence17.failed_transaction_amount17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## Inherited package source: AspisVaultConservationStatement4.lean

```lean
   1 import AspisVaultAmountEffect3
   2
   3 /-! Round 4 corrects the round-1 accounting specification (now superseded).
   4 Processor dependency: registry spl-token-interface 2.0.0 instruction.rs:497-513
   5 and 527-542: amount is the first eight bytes after the tag; checked forms also
   6 require a decimals byte; trailing bytes are ignored. instructionOp3 already
   7 implements this complete prefix domain, with decodedFlow1 as an exact-length
   8 fast path and fallbackOp3 for the rest. This projection keeps precisely its
   9 Transfer/TransferChecked and MintTo/MintToChecked cases. Burn/Close are NOT
  10 credits and remain visible to the classification theorem. No external decoder
  11 refinement or G2 receipt linkage is claimed. -/
  12 noncomputable section
  13 namespace AspisRefine.Pool.VaultCons
  14 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  15 open AspisRefine.Pool.VaultConfig.Split11
  16 open AspisRefine.Pool.VaultConfig.Sequence13
  17 attribute [local instance] Classical.propDecidable
  18
  19 def decodedFlow4 (r : Receipt1) :
  20     Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) :=
  21   match instructionOp3 r with
  22   | some (.transfer source dest n) => some (false, some source, dest, n)
  23   | some (.mint dest n) => some (true, none, dest, n)
  24   | _ => none
  25
  26 /-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
  27 actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
  28 contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
  29 excluding them is a required conservation proof obligation. -/
  30 def contribution4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  31   if r.1.program_id ≠ token then (0,0,0) else
  32   match decodedFlow4 r with
  33   | none => (0,0,0)
  34   | some (minted,source,destination,amount) =>
  35     if minted then (0,0,if destination = key then amount else 0)
  36     else if source = some destination then (0,0,0)
  37     else if pool ∈ r.2 then
  38       (if destination = key then amount else 0,
  39        if source = some key then amount else 0,0)
  40     else (0,0,if destination = key then amount else 0)
  41
  42 def totals4 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  43   rs.foldl (fun a r => let b := contribution4 pool token key r
  44     (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)
  45
  46 /-- No truncated Nat subtraction and no wraparound. Existential amounts must
  47 be exactly the two raw physical amount observations. -/
  48 def Balance4 (pool token key : solana_pubkey.Pubkey)
  49     (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  50   ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
  51     b + (totals4 pool token key rs).2.1 =
  52       a + (totals4 pool token key rs).1 + (totals4 pool token key rs).2.2
  53
  54 /-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
  55 identical observations cannot collapse into one map entry. -/
  56 -- Observations1 is reused unchanged from round 1.
  57
  58 def transactionBalances4 (pool token key : solana_pubkey.Pubkey) :
  59     List ObservedTransaction13 → Observations1 → Prop
  60   | [], [] => True
  61   | t :: ts, rs :: rss =>
  62       rs.length = t.2.length ∧
  63       List.Forall₂ (fun r receipts => Balance4 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
  64       Balance4 pool token key t.1.before t.1.after rs.flatten ∧
  65       transactionBalances4 pool token key ts rss
  66   | _, _ => False
  67
  68 /-- ONE target predicate: the accepted round-13 operational domain, plus the
  69 amount claim at every root, every transaction and the complete interval.
  70 This definition does not prove the predicate inhabited. Raw receipt linkage,
  71 D/W source attribution and amount semantics remain explicit record obligations.
  72 No conservation conclusion is used as a premise or adopted runtime contract. -/
  73 def VaultConservationStatement4 (pool system token mint pda key : solana_pubkey.Pubkey)
  74     (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
  75     (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  76   Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  77   (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  78   Transactions13 ts before after ∧ before key = initial ∧
  79   transactionBalances4 pool token key ts observations ∧
  80   Balance4 pool token key before after observations.flatten.flatten
  81
  82 set_option pp.fullNames true
  83 set_option pp.piBinderNames true
  84 #print decodedFlow4
  85 #print VaultConservationStatement4
  86 #print axioms VaultConservationStatement4
  87 end AspisRefine.Pool.VaultCons
  88 end
```

## Inherited package source: AspisVaultTransactionSequence13.lean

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

## Inherited package source: AspisVaultCommittedRoots13.lean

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

## Inherited package source: AspisVaultTransactionAccounting16.lean

```lean
   1 import AspisVaultRootAccounting16
   2
   3 /-! Round 16, ONE hybrid deliverable. Per-root and per-committed-transaction
   4 amount accounting, with actual physical amount observations and no truncated
   5 subtraction. Broader composition/composed conservation, deployment, Frozen
   6 coverage, NULLIFIER and double-spend are outside this statement. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons.Hybrid16
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  11 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  12 open AspisRefine.Pool.VaultConfig.Sequence13 Trace6
  13 attribute [local instance] Classical.propDecidable
  14
  15 /-- Operational amount evidence, indexed by the EXACT root receipt list.
  16 All source, raw-tree, endpoint and primitive contracts remain explicit.
  17 No constructor carries an amount, balance or custody-invariant conclusion. -/
  18 inductive AmountEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
  19     (initial : account_write.AccountCopyV1) (root : Execution21) : List Receipt1 → Prop where
  20   | pool
  21       (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  22       (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  23       (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  24       (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  25       (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  26       (readonly : Readonly16 v) (builders : SystemBuilders12)
  27       (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28       (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  29       (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  30       (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  31       (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32       (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33       (systemId : solana_sdk_ids.system_program.id = .ok system)
  34       (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  35       (entryOwner : Primitive3.EntryOwner accounts root)
  36       (computed : ComputedRoot16 pool root u s v w accounts data out)
  37       (domain : PoolDomain16 u s v w token key root.pre out) :
  38       AmountEvidence16 pool system token mint pda key initial root (computedReceipts16 pool out)
  39   | nonPool
  40       (writes : Writes6) (exec : Exec6) (validator : Execution21)
  41       (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator root)
  42       (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  43       (domain : AmountDomain6 token key root)
  44       (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  45       (rules : RawRules16 pool token pda initial current [] root) :
  46       AmountEvidence16 pool system token mint pda key initial root (scopedReceipts16 token [] root)
  47
  48 /-- A live custody-equal image has the complete legacy length. In particular,
  49 the final theorem never turns deletion into a surviving zero amount. -/
  50 theorem custody_amount16 (token mint pda : solana_pubkey.Pubkey)
  51     (initial b : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  52     (entry : custodyConfigurationBytes b = custodyConfigurationBytes initial) (live : Live11 b) :
  53     vaultAmount1 b = some (ledgerValue3 b) := by
  54   obtain ⟨parsed,parse,rest⟩ := initialization.2.2
  55   have initialSize := token_parse_length _ _ parse
  56   have size := live_size13 b live
  57   have lengths := congrArg (fun x => x.2.length) entry
  58   simp only [custodyConfigurationBytes,List.length_append,List.length_take,List.length_drop,initialSize] at lengths
  59   have full : b.copied_data.deref.val.length = 165 := by omega
  60   simp only [ledgerValue3,vaultAmount1,full,ite_true,Option.getD_some]
  61
  62 /-- (B), stated directly on physical amount observations. U is the computed
  63 nonnegative sum of external transfer/MintTo credits; it is not an endpoint
  64 residual. This is the ordinary-authority / Initialized G1 domain, with the
  65 named pending nested outcome row inside RawRules16. -/
  66 theorem nonPool_physical_amount16 (writes : Writes6) (exec : Exec6)
  67     (pool token mint pda key : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69     (canonical : Canonical11 pool pda)
  70     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  71     (e : Execution21) (valid : Raw6 writes exec e) (domain : AmountDomain6 token key e)
  72     (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  73     (rules : RawRules16 pool token pda initial current [] e)
  74     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
  75     (live : Live11 (e.pre key)) :
  76     ∃ a b, vaultAmount1 (e.pre key) = some a ∧ vaultAmount1 (e.post key) = some b ∧
  77       b = a + credits16 pool token key (scopedReceipts16 token [] e) ∧
  78       0 ≤ credits16 pool token key (scopedReceipts16 token [] e) ∧
  79       ∀ r ∈ scopedReceipts16 token [] e, ∃ op, instructionOp3 r = some op ∧
  80         unmatchedDebit4 pool key r op = 0 := by
  81   have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1
  82     ⟨mint,initialization⟩ canonical spl e valid domain current [] rules foreign (by simp) entry live
  83   exact ⟨ledgerValue3 (e.pre key),ledgerValue3 (e.post key),
  84     custody_amount16 token mint pda initial _ initialization entry live,
  85     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,
  86     result.2.2.1,Nat.zero_le _,fun r mem => (result.2.2.2 r mem).2.2⟩
  87
  88 /-- The sum notation is definitionally the existing round-4 accounting, not
  89 a new choice of D/W/U or a residual endpoint ledger. -/
  90 theorem totals_eq16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) :
  91     totals4 pool token key rs =
  92       (deposits16 pool token key rs,debits16 pool token key rs,credits16 pool token key rs) := by
  93   have aux (rs : List Receipt1) (acc : Nat × Nat × Nat) :
  94       rs.foldl (fun a r => let b := contribution4 pool token key r
  95         (a.1 + b.1,a.2.1 + b.2.1,a.2.2 + b.2.2)) acc =
  96       (acc.1 + deposits16 pool token key rs,acc.2.1 + debits16 pool token key rs,
  97         acc.2.2 + credits16 pool token key rs) := by
  98     induction rs generalizing acc with
  99     | nil => simp [deposits16,debits16,credits16]
 100     | cons r rs ih =>
 101       simp only [List.foldl_cons,ih]
 102       simp [deposits16,debits16,credits16,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
 103   simpa only [totals4,Nat.zero_add] using aux rs (0,0,0)
 104
 105 theorem zero_dw16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
 106     (zero : ∀ r ∈ rs, (contribution4 pool token key r).1 = 0 ∧
 107       (contribution4 pool token key r).2.1 = 0) :
 108     deposits16 pool token key rs = 0 ∧ debits16 pool token key rs = 0 := by
 109   induction rs with
 110   | nil => exact ⟨rfl,rfl⟩
 111   | cons r rs ih =>
 112     have one := zero r List.mem_cons_self
 113     have rest := ih (fun r mem => zero r (List.mem_cons_of_mem _ mem))
 114     constructor
 115     · change (contribution4 pool token key r).1 + deposits16 pool token key rs = 0
 116       omega
 117     · change (contribution4 pool token key r).2.1 + debits16 pool token key rs = 0
 118       omega
 119
 120 /-- Both root cases, with CONFIG supplying the initial domain and deriving
 121 the successor custody/live facts. (A) uses the computed endpoint, (B) the
 122 nested effective cut. Every hypothesis is operational or a named adopted /
 123 pending primitive row; no amount equation is an input. -/
 124 theorem root_accounting16
 125     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 126     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 127     (r : ObservedRoot13) (rs : List Receipt1)
 128     (source : Root13 pool token mint pda key initial r.1 r.2) (success : r.1.RootSuccess)
 129     (evidence : AmountEvidence16 pool system token mint pda key initial r.1 rs)
 130     (entry : custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial)
 131     (live : Live11 (r.1.pre key)) :
 132     custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
 133     Live11 (r.1.post key) ∧ Balance4 pool token key r.1.pre r.1.post rs := by
 134   have config := root_split13 pool token mint pda key initial initialization canonical r.1 r.2 source success entry live
 135   refine ⟨config.1,config.2.1,ledgerValue3 (r.1.pre key),ledgerValue3 (r.1.post key),
 136     custody_amount16 token mint pda initial _ initialization entry live,
 137     custody_amount16 token mint pda initial _ initialization config.1 config.2.1,?_⟩
 138   rw [totals_eq16]
 139   cases evidence with
 140   | pool u s v w arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy accounts data out systemId poolDistinct systemDistinct entryOwner computed domain =>
 141     obtain ⟨equation,zero⟩ := pool_root_accounting16 u s v w pool system token mint pda key initial
 142       arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy r.1 accounts data out
 143       initialization entry live systemId poolDistinct systemDistinct entryOwner computed success domain
 144     simp only at *
 145     omega
 146   | nonPool writes exec validator complete spl domain current foreign rules =>
 147     have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1 ⟨mint,initialization⟩ canonical
 148       spl r.1 (complete.1.symm ▸ complete.2) domain current [] rules foreign (by simp) entry live
 149     have zero := zero_dw16 pool token key _ (fun r mem => ⟨(result.2.2.2 r mem).1,(result.2.2.2 r mem).2.1⟩)
 150     simp only at *
 151     omega
 152
 153 /-- Arithmetic projection of the existing Balance4 witnesses. -/
 154 theorem balance_equation16 (pool token key : solana_pubkey.Pubkey)
 155     (b a : PhysicalAccountState) (rs : List Receipt1) (h : Balance4 pool token key b a rs) :
 156     ledgerValue3 (a key) + debits16 pool token key rs =
 157       ledgerValue3 (b key) + deposits16 pool token key rs + credits16 pool token key rs := by
 158   obtain ⟨x,y,before,after,equation⟩ := h
 159   rw [totals_eq16] at equation
 160   simpa only [ledgerValue3,before,after,Option.getD_some] using equation
 161
 162 /-- Ordered root induction, including empty transactions and repeated keys. -/
 163 theorem roots_accounting16
 164     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 165     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 166     (roots : List ObservedRoot13) (rss : List (List Receipt1))
 167     (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess)
 168     (evidence : List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) roots rss)
 169     (b a : PhysicalAccountState) (thread : Thread21 (roots.map Prod.fst) b a)
 170     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 171     custodyConfigurationBytes (a key) = custodyConfigurationBytes initial ∧ Live11 (a key) ∧
 172     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) roots rss ∧
 173     ledgerValue3 (a key) + debits16 pool token key rss.flatten =
 174       ledgerValue3 (b key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
 175   induction evidence generalizing b a with
 176   | nil =>
 177     cases thread
 178     exact ⟨entry,live,.nil,by simp [debits16,deposits16,credits16]⟩
 179   | @cons r rs roots rss one tail ih =>
 180     cases thread with
 181     | cons _ _ _ _ first rest =>
 182       have thisSource := source r List.mem_cons_self
 183       have result := root_accounting16 pool system token mint pda key initial initialization canonical r rs thisSource.1 thisSource.2 one
 184         (by rw [first]; exact entry) (by rw [first]; exact live)
 185       have later := ih (fun r mem => source r (List.mem_cons_of_mem _ mem)) r.1.post a rest result.1 result.2.1
 186       refine ⟨later.1,later.2.1,.cons result.2.2 later.2.2.1,?_⟩
 187       have equation := balance_equation16 pool token key _ _ rs result.2.2
 188       have begin := congrArg (fun st => ledgerValue3 (st key)) first
 189       simp only [List.flatten_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
 190       omega
 191
 192 /-- Complete amount evidence is positional, just like CONFIG's observations. -/
 193 def TransactionEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
 194     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
 195   List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) t.2 rss
 196
 197 /-- Transaction preprocessing changes no selected Token data. This is the
 198 raw owner/data preprocess13 contract, not before=entry or a balance premise. -/
 199 theorem preprocessing_amount16 (system token key : solana_pubkey.Pubkey) (t : Transaction21)
 200     (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
 201     (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
 202     ledgerValue3 (t.entry key) = ledgerValue3 (t.before key) := by
 203   obtain ⟨sameOwner,bytes | nonce⟩ := preprocess.2 key
 204   · exact data_ledger16 _ _ (Prod.ext sameOwner bytes)
 205   · exact False.elim (distinct (owner.symm.trans nonce))
 206
 207 /-- One actual committed transaction: raw observations at both endpoints,
 208 root balances, and A_post + W = A_pre + D + U without truncated subtraction. -/
 209 theorem committed_transaction16
 210     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 211     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 212     (distinct : token ≠ system) (t : ObservedTransaction13) (rss : List (List Receipt1))
 213     (source : CommittedTrace13 pool system token mint pda key initial t)
 214     (evidence : TransactionEvidence16 pool system token mint pda key initial t rss)
 215     (entry : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial)
 216     (live : Live11 (t.1.before key)) :
 217     custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧ Live11 (t.1.after key) ∧
 218     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) t.2 rss ∧
 219     Balance4 pool token key t.1.before t.1.after rss.flatten := by
 220   obtain ⟨committed,roots,thread,rootSource,preprocess⟩ := source
 221   have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 222   have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
 223   have preAmount := preprocessing_amount16 system token key t.1 preprocess distinct owner
 224   have preLive : Live11 (t.1.entry key) := by unfold Live11; rw [pre.2]; exact live
 225   rw [roots] at thread
 226   have result := roots_accounting16 pool system token mint pda key initial initialization canonical t.2 rss rootSource evidence
 227     t.1.entry t.1.tentative thread (pre.1.trans entry) preLive
 228   have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
 229   rw [← endpoint] at result
 230   refine ⟨result.1,result.2.1,result.2.2.1,ledgerValue3 (t.1.before key),ledgerValue3 (t.1.after key),
 231     custody_amount16 token mint pda initial _ initialization entry live,
 232     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,?_⟩
 233   rw [totals_eq16]
 234   rw [preAmount] at result
 235   exact result.2.2.2
 236
 237 theorem accounting_transactions16
 238     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 239     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 240     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 241     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 242     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 243     (b a : PhysicalAccountState) (thread : Transactions13 ts b a)
 244     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 245     transactionBalances4 pool token key ts observations := by
 246   induction evidence generalizing b a with
 247   | nil => trivial
 248   | @cons t rss ts observations one tail ih =>
 249     obtain ⟨first,rest⟩ := thread
 250     have result := committed_transaction16 pool system token mint pda key initial initialization canonical distinct t rss
 251       (source t List.mem_cons_self) one (by rw [first]; exact entry) (by rw [first]; exact live)
 252     refine ⟨?_,result.2.2.1,result.2.2.2,?_⟩
 253     · exact List.Forall₂.length_eq one |>.symm
 254     · exact ih (fun t mem => source t (List.mem_cons_of_mem _ mem)) t.1.after a rest result.1 result.2.1
 255
 256 /-- Principal round-16 theorem: CONFIG's accepted finite committed sequence
 257 supplies custody at every boundary; each positional transaction now has its
 258 own exact D/W/U equation and each root its hybrid balance. This adds no
 259 aggregate security/composition or deployment claim. -/
 260 theorem per_committed_transaction16
 261     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 262     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 263     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 264     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 265     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 266     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 267     (postInitialization : before key = initial) :
 268     (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
 269     transactionBalances4 pool token key ts observations := by
 270   have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 271     ts source before after thread postInitialization
 272   exact ⟨config.2.2.2,accounting_transactions16 pool system token mint pda key initial initialization canonical distinct
 273     ts observations source evidence before after thread (by rw [postInitialization])
 274     (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)⟩
 275
 276 set_option pp.fullNames true
 277 set_option pp.piBinderNames true
 278 #check @per_committed_transaction16
 279 #print axioms nonPool_physical_amount16
 280 #print axioms custody_amount16
 281 #print axioms totals_eq16
 282 #print axioms zero_dw16
 283 #print axioms root_accounting16
 284 #print axioms balance_equation16
 285 #print axioms roots_accounting16
 286 #print axioms preprocessing_amount16
 287 #print axioms committed_transaction16
 288 #print axioms accounting_transactions16
 289 #print axioms per_committed_transaction16
 290 end AspisRefine.Pool.VaultCons.Hybrid16
 291 end
```

## Inherited package source: AspisVaultNonPoolAccounting16.lean

```lean
   1 import AspisVaultAmountClassification4
   2 import RuntimePoolNestedOutcome15
   3 import RuntimeOwnerChange8
   4
   5 /-! Raw projections of the adopted SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   6 rows (round-13 items (i)/(iii)), with the NAMED PENDING nested outcome row.
   7 The input-domain restriction is the unchanged AmountDomain6, not Frozen
   8 coverage. Token scopes are counted once; foreign scopes expand their bodies.
   9 No endpoint amount or per-node custody invariant is a contract premise. -/
  10 noncomputable section
  11 namespace AspisRefine.Pool.VaultCons.Hybrid16
  12 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  13 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  14 attribute [local instance] Classical.propDecidable
  15
  16 /-- Scoped effective receipts. A Token instruction summarizes its complete
  17 callee effect; its implementation writes are not counted again. Failed scopes
  18 suppress all descendants, including forwarded privilege. -/
  19 def scopedReceipts16 (token : solana_pubkey.Pubkey)
  20     (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  21   | .atom _ _ => []
  22   | .seq a b => scopedReceipts16 token ancestors a ++ scopedReceipts16 token ancestors b
  23   | .call ix _ _ _ _ success body => if success then
  24       if ix.program_id = token then [(ix,ancestors)]
  25       else scopedReceipts16 token (ancestors ++ [ix.program_id]) body
  26     else []
  27
  28 def credits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  29   (rs.map (fun r => (contribution4 pool token key r).2.2)).sum
  30
  31 /-- Raw decoder domain of the adopted ordinary-authority branch. The legacy
  32 Token processor recognizes multisig authority accounts by Token ownership and
  33 355-byte length. This is a raw observation, not signer/debit exclusion. -/
  34 def OrdinaryAuthority16 (token pda : solana_pubkey.Pubkey) (b : PhysicalAccountState) : Prop :=
  35   (b pda).copied_owner ≠ token ∨ (b pda).copied_data.deref.val.length ≠ 355
  36
  37 end AspisRefine.Pool.VaultCons.Hybrid16
  38 namespace AspisX2
  39 open Aeneas Aeneas.Std AspisRefine.Payment
  40 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  41 open AspisRefine.Pool.VaultConfig.Split11
  42
  43 /-- Per-call SPL custody projection, on the existing clean live domain.
  44 It is the raw form of custodySplit11: packing retains custody and a live state;
  45 a mutation outside that packing alternative requires owner privilege.
  46 It mentions neither amounts nor conservation. -/
  47 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 (pool token pda : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  49     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  50     (success : Bool) : Prop :=
  51   Canonical11 pool pda →
  52   (∃ mint, Initial11 token mint pda initial) →
  53   ∀ key, ix.program_id = token → success = true → Live11 (b key) →
  54     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  55     OrdinaryAuthority16 token pda b →
  56     (PackedEffect11 (b key) (a key) ∧ Live11 (a key)) ∨ pda ∈ signers
  57
  58 /-- Round-13 (i), raw authority validation. An encoded positive debit of the
  59 selected clean account needs its owner signer; no delegate is configured.
  60 RawEffect3 supplies arithmetic separately. This is not debit exclusion. -/
  61 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 (pool token pda : solana_pubkey.Pubkey)
  62     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  63     (signers : List solana_pubkey.Pubkey) (b : PhysicalAccountState)
  64     (success : Bool) : Prop :=
  65   Canonical11 pool pda →
  66   (∃ mint, Initial11 token mint pda initial) →
  67   ∀ key ancestors op, ix.program_id = token → success = true →
  68     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  69     OrdinaryAuthority16 token pda b → NonNative3 token (b key) →
  70     instructionOp3 (ix,ancestors) = some op →
  71     0 < (movement3 key op).2 → pda ∈ signers
  72
  73 /-- Adopted owner-only DATA frame at the current executing program.
  74 Owner reassignment is governed separately by NAMED PENDING RuntimeOwnerChange8. -/
  75 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
  76     (current token : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  77   ∀ key, (b key).copied_owner = token → current ≠ token →
  78     (a key).copied_data = (b key).copied_data
  79
  80 /-- Canonical PDA privilege originates under a Pool ancestor; forwarding is
  81 retained. Canonical11 is supplied by the principal theorem's target domain. -/
  82 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
  83     (pool pda : solana_pubkey.Pubkey) (ancestors signers : List solana_pubkey.Pubkey) : Prop :=
  84   pda ∈ signers → pool ∈ ancestors
  85
  86 end AspisX2
  87 namespace AspisRefine.Pool.VaultCons.Hybrid16
  88 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  89 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  90
  91 attribute [local instance] Classical.propDecidable
  92
  93 abbrev TokenCustody16 := AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
  94 abbrev TokenAuthority16 := AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16
  95
  96 /-- Recursive raw projections at the SAME nodes as Raw6. Atoms use the
  97 current executing program, not the top-level program. The origin clause is
  98 round-13 (iii), including forwarding through arbitrary descendants. The
  99 nested clause uses observed deployed heights and the named pending row.
 100 Raw6 retains all raw bodies, including tentative failed bodies; these
 101 projections recurse only through surviving foreign scopes used by the fold. -/
 102 def RawRules16 (pool token pda : solana_pubkey.Pubkey)
 103     (initial : account_write.AccountCopyV1)
 104     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey) :
 105     Execution21 → Prop
 106   | .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current token b a ∧
 107       (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
 108         ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
 109           writable (b key).copied_data.deref.val)
 110   | .seq a b => RawRules16 pool token pda initial current ancestors a ∧
 111       RawRules16 pool token pda initial current ancestors b
 112   | .call ix infos signers b a success body =>
 113       (ix.program_id = token → success = true → OrdinaryAuthority16 token pda b) ∧
 114       TokenCustody16 pool token pda initial ix signers b a success ∧
 115       TokenAuthority16 pool token pda initial ix signers b success ∧
 116       AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 pool pda ancestors signers ∧
 117       (ix.program_id = pool → ∃ height top,
 118         processor.runtime_stack_height_v1 = .ok height ∧
 119         solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
 120         AspisContracts.RuntimePoolNestedOutcome15 pool height top
 121           (.call ix infos signers b a success body)) ∧
 122       (success = true → ix.program_id ≠ token → ix.program_id ≠ pool →
 123         RawRules16 pool token pda initial ix.program_id (ancestors ++ [ix.program_id]) body)
 124
 125 /-- Pure decoder accounting on the prefix-corrected domain. A surviving
 126 unsigned Token scope has no numeric debit, D or W, and its credit is U.
 127 A deleted account cannot satisfy the separate packed-custody alternative. -/
 128 theorem unsigned_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 129     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 130     (program : r.1.program_id = token) (noPool : pool ∉ r.2)
 131     (decoded : instructionOp3 r = some op) (effect : RawEffect3 op key b a)
 132     (noDebit : (movement3 key op).2 = 0) :
 133     ledgerValue3 a = ledgerValue3 b + (contribution4 pool token key r).2.2 ∧
 134     (contribution4 pool token key r).1 = 0 ∧
 135     (contribution4 pool token key r).2.1 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 136   have accounting := movement_accounting4 pool token key r op program decoded
 137   have raw := effect_ledger3 op key b a effect
 138   have d : (contribution4 pool token key r).1 = 0 := by
 139     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 140   have w : (contribution4 pool token key r).2.1 = 0 := by
 141     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 142   exact ⟨by omega,d,w,by omega⟩
 143
 144 /-- Full non-Pool effective-tree accounting. Custody is proved along the
 145 scoped induction, not assumed at raw predecessors. Nested Pool frames use
 146 nested_effective_identity15; successful Token scopes use the SAME exec as
 147 Raw6 and amountEffect3. U is an explicit receipt sum, never a residual. -/
 148 theorem nonPool_accounting16 (writes : Writes6) (exec : Exec6)
 149     (pool token pda key : solana_pubkey.Pubkey)
 150     (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
 151     (initialization : ∃ mint, Initial11 token mint pda initial)
 152     (canonical : Canonical11 pool pda)
 153     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 154     (e : Execution21) (valid : Raw6 writes exec e)
 155     (domain : AmountDomain6 token key e)
 156     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
 157     (rules : RawRules16 pool token pda initial current ancestors e)
 158     (foreign : current ≠ token) (noPool : pool ∉ ancestors)
 159     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
 160     (live : Live11 (e.pre key)) :
 161     custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
 162     Live11 (e.post key) ∧
 163     ledgerValue3 (e.post key) = ledgerValue3 (e.pre key) +
 164       credits16 pool token key (scopedReceipts16 token ancestors e) ∧
 165     (∀ r ∈ scopedReceipts16 token ancestors e,
 166       (contribution4 pool token key r).1 = 0 ∧
 167       (contribution4 pool token key r).2.1 = 0 ∧
 168       ∃ op, instructionOp3 r = some op ∧ unmatchedDebit4 pool key r op = 0) := by
 169   induction e generalizing current ancestors with
 170   | atom b a =>
 171     have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
 172     have bytes := rules.1 key own foreign
 173     have owner : (a key).copied_owner = (b key).copied_owner := by
 174       by_contra changed
 175       obtain ⟨writable,row⟩ := rules.2 key changed
 176       exact foreign (row.1.trans own)
 177     have custody : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
 178       simp only [custodyConfigurationBytes,owner,bytes]
 179     have state : stateByte11 (a key) = stateByte11 (b key) := by simp only [stateByte11,bytes]
 180     refine ⟨custody.trans entry,?_,?_,?_⟩
 181     · change Live11 (a key)
 182       change Live11 (b key) at live
 183       unfold Live11 at *; rw [state]; exact live
 184     · change ledgerValue3 (a key) = ledgerValue3 (b key) + 0
 185       simp only [Nat.add_zero,ledgerValue3,vaultAmount1,bytes]
 186     · simp [scopedReceipts16]
 187   | seq a b ia ib =>
 188     have first := ia valid.1 domain.1 current ancestors rules.1 foreign noPool entry live
 189     have second := ib valid.2.1 domain.2 current ancestors rules.2 foreign noPool
 190       (valid.2.2 ▸ first.1) (valid.2.2 ▸ first.2.1)
 191     refine ⟨second.1,second.2.1,?_,?_⟩
 192     · have thread := congrArg (fun s => ledgerValue3 (s key)) valid.2.2
 193       simp only [Execution21.pre,Execution21.post,scopedReceipts16,credits16,List.map_append,List.sum_append] at *
 194       omega
 195     · intro r mem
 196       rcases List.mem_append.mp mem with ha | hb
 197       · exact first.2.2.2 r ha
 198       · exact second.2.2.2 r hb
 199   | call ix infos signers b a success body ih =>
 200     obtain ⟨ordinary,custody,authority,origin,nested,bodyRules⟩ := rules
 201     by_cases isPool : ix.program_id = pool
 202     · obtain ⟨height,top,stack,constant,nonTop,outcome⟩ := nested isPool
 203       have failed := (nested_effective_identity15 pool height top stack constant nonTop ix isPool
 204         infos signers b a success body outcome [] ancestors).1
 205       subst success
 206       exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 207     · cases success with
 208       | false =>
 209         exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 210       | true =>
 211         have absent : pda ∉ signers := fun signed => noPool (origin signed)
 212         by_cases isToken : ix.program_id = token
 213         · have packed := custody canonical initialization key isToken rfl live entry (ordinary isToken rfl)
 214           rcases packed with packed | signed
 215           · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key isToken (domain.1 isToken) valid.1
 216             have zero : (movement3 key op).2 = 0 := by
 217               by_contra h
 218               exact absent (authority canonical initialization key ancestors op isToken rfl entry (ordinary isToken rfl) (domain.1 isToken) decoded (by omega))
 219             obtain ⟨equation,d,w,x⟩ := unsigned_ledger16 pool token key (ix,ancestors) op
 220               (b key) (a key) isToken noPool decoded effect zero
 221             refine ⟨(packed_effect_custody11 _ _ packed.1).trans entry,packed.2,?_,?_⟩
 222             · simpa [Execution21.pre,Execution21.post,scopedReceipts16,isToken,credits16] using equation
 223             · intro r mem
 224               have equal : r = (ix,ancestors) := by simpa [scopedReceipts16,isToken] using mem
 225               subst r
 226               exact ⟨d,w,op,decoded,x⟩
 227           · exact False.elim (absent signed)
 228         · have nextNoPool : pool ∉ ancestors ++ [ix.program_id] := by simp [noPool,Ne.symm isPool]
 229           have childEntry : custodyConfigurationBytes (body.pre key) = custodyConfigurationBytes initial := by
 230             rw [valid.2.2.1]; exact entry
 231           have childLive : Live11 (body.pre key) := by rw [valid.2.2.1]; exact live
 232           have child := ih valid.2.1 domain.2 ix.program_id (ancestors ++ [ix.program_id])
 233             (bodyRules rfl isToken isPool) isToken nextNoPool childEntry childLive
 234           rw [valid.2.2.1,valid.2.2.2] at child
 235           simpa only [Execution21.pre,Execution21.post,ite_true,scopedReceipts16,if_neg isToken] using child
 236
 237 #print axioms unsigned_ledger16
 238 #print axioms nonPool_accounting16
 239 end AspisRefine.Pool.VaultCons.Hybrid16
 240 end
```

## Inherited package source: AspisVaultPoolAccounting16.lean

```lean
   1 import AspisVaultPoolArithmetic16
   2 import AspisVaultPoolSource16
   3
   4 /-! Round 16: amount accounting on the actual computed Pool log. The amount
   5 contracts constrain the same primitive interpretations as the adopted endpoint.
   6 The domain is explicitly the existing Initialized non-native G1 domain;
   7 Frozen-input extension and physical deployment linkage remain separate. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14
  15 def debits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  16   (rs.map (fun r => (contribution4 pool token key r).2.1)).sum
  17
  18 def deposits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  19   (rs.map (fun r => (contribution4 pool token key r).1)).sum
  20
  21 /-- Receipt instructions are computed from the actual source log. System and
  22 InitializeAccount3 contribute zero; only the planned Token transfers survive
  23 numeric accounting. Verifier and WRITE are framed separately, not CPI terms. -/
  24 def computedReceipts16 {R : Type} (pool : solana_pubkey.Pubkey) : List (Entry R) → List Receipt1 :=
  25   List.filterMap (fun e => match e with | .pool c => some (instruction c,[pool]) | _ => none)
  26
  27 /-- Repeats the unchanged G1 caller domain at each actual primitive state.
  28 This contains no effect or amount equation. -/
  29 def PoolDomain16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  30     (v : InvocationPostState) (w : WriteDataPostState) (token key : solana_pubkey.Pubkey) :
  31     PhysicalAccountState → List (Entry R) → Prop
  32   | _, [] => True
  33   | b, e :: es =>
  34       (match e with | .pool c => (instruction c).program_id = token → NonNative3 token (b key) | _ => True) ∧
  35       PoolDomain16 u s v w token key (effect u s v w b e) es
  36
  37 theorem noTransfer_contribution16 (builders : SystemBuilders12)
  38     (pool token key : solana_pubkey.Pubkey)
  39     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  40     (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
  41     contribution4 pool token key (ix,[pool]) = (0,0,0) := by
  42   rcases good with built | tag
  43   · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
  44     have ne := system_built_not_token a b c d e f g h ix built token tokenId
  45     simp [contribution4,ne]
  46   · have decoded : instructionOp3 (ix,[pool]) = some .unchanged := by
  47       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
  48     simp [contribution4,decodedFlow4,decoded]
  49
  50 theorem data_ledger16 (b a : account_write.AccountCopyV1)
  51     (same : systemConfig5 a = systemConfig5 b) : ledgerValue3 a = ledgerValue3 b := by
  52   have bytes : a.copied_data = b.copied_data := congrArg Prod.snd same
  53   simp only [ledgerValue3,vaultAmount1,bytes]
  54
  55 /-- Source-classified fold, not a preservation callback. Every nonzero term
  56 is a successful source-planned Token transfer and uses round 3's full amount
  57 projection. The induction also derives custody/liveness at each fold input. -/
  58 theorem pool_fold_accounting16 {R : Type}
  59     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  60     (pool token mint pda key : solana_pubkey.Pubkey)
  61     (arithmetic : PoolArithmetic16 token u s)
  62     (init : ExistingInit16 u s)
  63     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  64     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  65     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  66     (readonly : Readonly16 v) (builders : SystemBuilders12)
  67     (initial : account_write.AccountCopyV1)
  68     (initialization : Initial11 token mint pda initial)
  69     (b : PhysicalAccountState) (log : List (Entry R))
  70     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
  71     (live : Live11 (b key)) (shape : GoodEntries16 log)
  72     (domain : PoolDomain16 u s v w token key b log)
  73     (excluded : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ log → a.key ≠ key) :
  74     custodyConfigurationBytes (fold u s v w b log key) = custodyConfigurationBytes initial ∧
  75     Live11 (fold u s v w b log key) ∧
  76     ledgerValue3 (fold u s v w b log key) + debits16 pool token key (computedReceipts16 pool log) =
  77       ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool log) ∧
  78     credits16 pool token key (computedReceipts16 pool log) = 0 := by
  79   induction log generalizing b with
  80   | nil => exact ⟨entry,live,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
  81   | cons e es ih =>
  82     have good := shape e List.mem_cons_self
  83     have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  84     have one : custodyConfigurationBytes (effect u s v w b e key) = custodyConfigurationBytes (b key) ∧
  85         stateByte11 (effect u s v w b e key) = stateByte11 (b key) ∧
  86         ledgerValue3 (effect u s v w b e key) + debits16 pool token key (computedReceipts16 pool [e]) =
  87           ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool [e]) ∧
  88         credits16 pool token key (computedReceipts16 pool [e]) = 0 := by
  89       cases e with
  90       | pool c =>
  91         rcases good with nt | ⟨safe,success⟩
  92         · have same := noTransfer_step16 u s foreign init builders token mint pda initial initialization b key entry live c nt
  93           have split := same_data_split12 _ _ same
  94           have eq := data_ledger16 _ _ same
  95           have zero := noTransfer_contribution16 builders pool token key initialization.2.1 (instruction c) nt
  96           exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
  97             by simp [computedReceipts16,credits16,zero]⟩
  98         · have split := pool_step12 u s spl foreign builders token mint pda initial initialization b key entry live c safe
  99           by_cases isToken : (instruction c).program_id = token
 100           · obtain ⟨op,decoded,raw⟩ := call_rawEffect16 u s token key arithmetic c b isToken (domain.1 isToken) success [pool]
 101             have tags : (instruction c).data.slice.val.head? = some (12#u8) ∨
 102                 (instruction c).data.slice.val.head? = some (18#u8) := by
 103               rcases safe with built | ⟨tag,tail,bytes,tagEq⟩
 104               · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 105                 exact False.elim (system_built_not_token a b c d e f g h _ built token initialization.2.1 isToken)
 106               · change (instruction c).data.val.head? = _ ∨ (instruction c).data.val.head? = _
 107                 rw [bytes]
 108                 rcases tagEq with rfl | rfl <;> simp
 109             obtain ⟨eq,zero,_⟩ := pool_ledger16 pool token key (instruction c,[pool]) op (b key)
 110               (poolEffect u s b c key) isToken (by simp) decoded (allowed_op16 _ _ tags decoded) raw
 111             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16] using eq,
 112               by simpa [computedReceipts16,credits16] using zero⟩
 113           · have raw := foreign token (instruction c) b key owner isToken
 114             have same : systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 115               cases c <;> first | exact raw.1 _ | exact raw.2 _ _
 116             have eq := data_ledger16 _ _ same
 117             have zero : contribution4 pool token key (instruction c,[pool]) = (0,0,0) := by simp [contribution4,isToken]
 118             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
 119               by simp [computedReceipts16,credits16,zero]⟩
 120       | verifier c =>
 121         cases c with
 122         | invoke_for_return_data r a ix infos ans =>
 123           have same := readonly ix infos b key (good key)
 124           change custodyConfigurationBytes (v ix infos b key) = _ ∧ _
 125           simp only [effect,same]
 126           exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 127       | WRITE a lo hi bytes ans =>
 128         have same := writeFrame a lo hi bytes b key (excluded a lo hi bytes ans List.mem_cons_self)
 129         change custodyConfigurationBytes (w a lo hi bytes b key) = _ ∧ _
 130         simp only [effect,same]
 131         exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 132     have nextLive : Live11 (effect u s v w b e key) := by unfold Live11 at *; rw [one.2.1]; exact live
 133     have rest := ih (effect u s v w b e) (one.1.trans entry) nextLive
 134       (fun x mem => shape x (List.mem_cons_of_mem _ mem)) domain.2
 135       (fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem))
 136     refine ⟨rest.1,rest.2.1,?_,?_⟩
 137     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 138         cases e <;> rfl
 139       simp only [fold,List.foldl_cons,receipts,debits16,deposits16,List.map_append,List.sum_append] at *
 140       exact (by omega)
 141     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 142         cases e <;> rfl
 143       simp only [receipts,credits16,List.map_append,List.sum_append] at *
 144       omega
 145
 146 #print axioms noTransfer_contribution16
 147 #print axioms data_ledger16
 148 #print axioms pool_fold_accounting16
 149 end AspisRefine.Pool.VaultCons.Hybrid16
 150 end
```

## Inherited package source: AspisVaultRootAccounting16.lean

```lean
   1 import AspisVaultPoolAccounting16
   2
   3 /-! Round 16 endpoint specialization. ComputedRoot16 stores only emitted
   4 source equations and the unchanged named endpoint contracts, never a balance
   5 or preservation conclusion. EntryOwner remains NAMED PENDING. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons.Hybrid16
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   9 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  10 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  11 open AspisRefine.State.Log5
  12 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  13
  14 inductive ComputedRoot16 (pool : solana_pubkey.Pubkey) (root : Execution21)
  15     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  16     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  17     (out : List (Entry processor.SolanaPoolCpiRuntimeV1)) : Prop where
  18   | terminal (slot : U64) (rent : solana_rent.Rent) (runtime after : processor.SolanaPoolCpiRuntimeV1)
  19       (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent runtime u s v w root)
  20       (computed : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
  21       ComputedRoot16 pool root u s v w accounts data out
  22   | handler (kind : Write6.HandlerKind) (other : kind ≠ .terminal)
  23       (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
  24       (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
  25       (source : Write6.SourceLog solana pool accounts kind out) :
  26       ComputedRoot16 pool root u s v w accounts data out
  27
  28 theorem computed_source16
  29     (pool : solana_pubkey.Pubkey) (root : Execution21)
  30     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  31     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  34     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  35     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  36     (evidence : ComputedRoot16 pool root u s v w accounts data out)
  37     (success : root.RootSuccess) :
  38     (∃ kind, Write6.SourceLog solana pool accounts kind out) ∧ GoodEntries16 out ∧
  39       root.post = fold u s v w root.pre out := by
  40   cases evidence with
  41   | terminal slot rent runtime after faithful computed =>
  42     exact ⟨⟨.terminal,.terminal data slot rent runtime after out computed⟩,
  43       terminal_shape16 metas signedCopy pool accounts data slot rent runtime after out computed,
  44       faithful success after out computed⟩
  45   | handler kind other faithful computed source =>
  46     refine ⟨⟨kind,source⟩,?_,faithful success out computed⟩
  47     cases source with
  48     | «initialize» d rent r after log h => exact initialize_shape16 solana _ _ _ _ _ _ _ h
  49     | checkpoint d rent r after log h => exact checkpoint_shape16 solana _ _ _ _ _ _ _ h
  50     | deposit d rent r after log h => exact deposit_shape16 unsignedCopy _ _ _ _ _ _ _ h
  51     | terminal => exact False.elim (other rfl)
  52
  53 /-- (A): the root's D/W equation follows from the adopted endpoint and its
  54 actual computed source log. All WRITE exclusions are proved from source;
  55 primitive custody/liveness and amount states are threaded by the fold proof.
  56 No raw child translation or RuntimeCpiExact13 is an input. -/
  57 theorem pool_root_accounting16
  58     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  59     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  60     (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  61     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  62     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  63     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  64     (readonly : Readonly16 v) (builders : SystemBuilders12)
  65     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  66     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  67     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  68     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  69     (root : Execution21) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  70     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  71     (initialization : Initial11 token mint pda initial)
  72     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
  73     (live : Live11 (root.pre key))
  74     (systemId : solana_sdk_ids.system_program.id = .ok system)
  75     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  76     (entryOwner : Primitive3.EntryOwner accounts root)
  77     (computed : ComputedRoot16 pool root u s v w accounts data out)
  78     (success : root.RootSuccess)
  79     (domain : PoolDomain16 u s v w token key root.pre out) :
  80     ledgerValue3 (root.post key) + debits16 pool token key (computedReceipts16 pool out) =
  81       ledgerValue3 (root.pre key) + deposits16 pool token key (computedReceipts16 pool out) ∧
  82     credits16 pool token key (computedReceipts16 pool out) = 0 := by
  83   obtain ⟨⟨kind,source⟩,shape,endpoint⟩ := computed_source16 pool root u s v w accounts data out
  84     metas signedCopy unsignedCopy computed success
  85   have excluded a lo hi bytes ans (mem : Entry.WRITE a lo hi bytes ans ∈ out) : a.key ≠ key :=
  86     Write6.every_write_ne_vault eqRow solana pool system token key accounts kind out systemId source root entryOwner
  87       ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a lo hi bytes ans mem
  88   have result := pool_fold_accounting16 u s v w pool token mint pda key arithmetic init spl foreign writeFrame readonly
  89     builders initial initialization root.pre out entry live shape domain excluded
  90   rw [endpoint]
  91   exact result.2.2
  92
  93 #print axioms computed_source16
  94 #print axioms pool_root_accounting16
  95 end AspisRefine.Pool.VaultCons.Hybrid16
  96 end
```

## Inherited package source: AspisVaultPoolArithmetic16.lean

```lean
   1 import AspisVaultNoTransferSource16
   2 import AspisVaultNonPoolAccounting16
   3
   4 /-! Round-16 primitive arithmetic, using the same unsigned/signed functions as
   5 Faithful31.fold. SPL amountEffect3 is specialized at successful actual runtime
   6 boundaries; the raw InitializeAccount3 and readonly frames are projections of
   7 the adopted full SPL/runtime semantics, not balance assumptions. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14
  15 def unsignedExec16 (u : InvocationPostState) (infos : Slice solana_account_info.AccountInfo) : Exec6 :=
  16   fun ix b => if solana_program.program.invoke ix infos = .ok (.Ok ()) then some (u ix infos b) else none
  17
  18 def signedExec16 (s : SignedInvocationPostState) (infos : Slice solana_account_info.AccountInfo)
  19     (seeds : Slice (Slice (Slice U8))) : Exec6 :=
  20   fun ix b => if solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) then some (s ix infos seeds b) else none
  21
  22 end AspisRefine.Pool.VaultCons.Hybrid16
  23 namespace AspisX2
  24 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
  25 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  26 open AspisRefine.Pool.VaultConfig.Split11
  27
  28 /-- Full adopted SPL amount row at the actual successful invoke boundary.
  29 Its content is exactly amountEffect3, with no source shape or fold equation. -/
  30 def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16 (token : solana_pubkey.Pubkey)
  31     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  32   (∀ infos, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (unsignedExec16 u infos) token) ∧
  33   (∀ infos seeds, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (signedExec16 s infos seeds) token)
  34
  35 /-- Existing initialized accounts cannot be reinitialized by opcode 18.
  36 Rejected CPI has no effective owner/data mutation. No amount equation occurs. -/
  37 def _root_.AspisContracts.SPL_LEGACY_EXEC21.existingInit16 (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  38   ∀ token mint pda initial, Initial11 token mint pda initial →
  39   ∀ ix b key, ix.program_id = token → ix.data.slice.val.head? = some (18#u8) →
  40     Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  41     (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
  42     (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key))
  43
  44 /-- Validator writable privilege frame, including rejected calls. -/
  45 def _root_.AspisContracts.RuntimeCpi.readonly16 (v : InvocationPostState) : Prop :=
  46   ∀ ix infos b key, ¬ instructionWritable ix key → v ix infos b key = b key
  47
  48 end AspisX2
  49 namespace AspisRefine.Pool.VaultCons.Hybrid16
  50 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  51 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  52 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  53 attribute [local instance] Classical.propDecidable
  54
  55 abbrev PoolArithmetic16 := AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
  56 abbrev ExistingInit16 := AspisContracts.SPL_LEGACY_EXEC21.existingInit16
  57 abbrev Readonly16 := AspisContracts.RuntimeCpi.readonly16
  58
  59 /-- The primitive instruction is literally the source log record's instruction. -/
  60 theorem call_rawEffect16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  61     (token key : solana_pubkey.Pubkey) (arithmetic : PoolArithmetic16 token u s)
  62     (c : CallRecord R) (b : PhysicalAccountState)
  63     (program : (instruction c).program_id = token) (domain : NonNative3 token (b key))
  64     (success : System5.success c) (ancestors : List solana_pubkey.Pubkey) :
  65     ∃ op, instructionOp3 (instruction c,ancestors) = some op ∧
  66       RawEffect3 op key (b key) (poolEffect u s b c key) := by
  67   cases c with
  68   | invoke r a ix infos result =>
  69     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  70     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  71     simp only [unsignedExec16,success,ite_true]
  72     rfl
  73   | invoke_signed r a ix infos seeds result =>
  74     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  75     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  76     simp only [signedExec16,success,ite_true]
  77     rfl
  78   | invoke_copy_v1 r a ix infos index result =>
  79     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  80     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  81     simp only [unsignedExec16,success,ite_true]
  82     rfl
  83   | invoke_copy_two_v1 r a ix infos first second result =>
  84     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  85     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  86     simp only [unsignedExec16,success,ite_true]
  87     rfl
  88   | invoke_signed_copy_v1 r a ix infos seeds index result =>
  89     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  90     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  91     simp only [signedExec16,success,ite_true]
  92     rfl
  93   | invoke_signed_copy_owner_and_account_v1 r a ix infos seeds oi ai result =>
  94     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  95     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  96     simp only [signedExec16,success,ite_true]
  97     rfl
  98   | invoke_signed_copy_two_v1 r a ix infos seeds first second result =>
  99     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
 100     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
 101     simp only [signedExec16,success,ite_true]
 102     rfl
 103
 104 /-- Only the existing two source-allowed Token tags can occur. The decoder's
 105 successful result at tag 12 is a transfer; tag 18 is unchanged. -/
 106 theorem allowed_op16 (r : Receipt1) (op : AmountOp3)
 107     (tag : r.1.data.slice.val.head? = some (12#u8) ∨
 108       r.1.data.slice.val.head? = some (18#u8))
 109     (decoded : instructionOp3 r = some op) :
 110     (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged := by
 111   rcases tag with tag | tag
 112   · simp only [instructionOp3,decodedFlow1,fallbackOp3,tag] at decoded
 113     simp at decoded
 114     split_ifs at decoded <;>
 115       cases hs : metaKey1 r.1 0 <;> cases hd : metaKey1 r.1 2 <;>
 116       simp [hs,hd] at decoded
 117     all_goals first
 118       | (subst op; exact Or.inl ⟨_,_,_,rfl⟩)
 119       | contradiction
 120   · have same : instructionOp3 r = some .unchanged := by
 121       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
 122     exact Or.inr (Option.some.inj (decoded.symm.trans same))
 123
 124 /-- No unplanned numeric debit/credit remains in a Pool transfer occurrence.
 125 The existing prefix-corrected D/W terms use the actual encoded instruction. -/
 126 theorem pool_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 127     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 128     (program : r.1.program_id = token) (ancestry : pool ∈ r.2)
 129     (decoded : instructionOp3 r = some op)
 130     (allowed : (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged)
 131     (raw : RawEffect3 op key b a) :
 132     ledgerValue3 a + (contribution4 pool token key r).2.1 =
 133       ledgerValue3 b + (contribution4 pool token key r).1 ∧
 134     (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 135   have accounting := movement_accounting4 pool token key r op program decoded
 136   have equation := effect_ledger3 op key b a raw
 137   have zero : (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 138     rcases allowed with ⟨src,dst,n,rfl⟩ | rfl <;>
 139       simp [contribution4,decodedFlow4,decoded,program,ancestry,unmatchedDebit4] <;>
 140       split_ifs <;> simp_all
 141   exact ⟨by omega,zero⟩
 142
 143 /-- No-transfer source helper on the SAME fold primitive. Ownership and all
 144 bytes are retained; this is stronger than erasing the amount bytes. -/
 145 theorem noTransfer_step16 {R : Type}
 146     (u : InvocationPostState) (s : SignedInvocationPostState)
 147     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
 148     (init : ExistingInit16 u s) (builders : SystemBuilders12)
 149     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 150     (initialization : Initial11 token mint pda initial)
 151     (b : PhysicalAccountState) (key : solana_pubkey.Pubkey)
 152     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
 153     (live : Live11 (b key)) (c : CallRecord R) (shape : NoTransferIx16 (instruction c)) :
 154     systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 155   have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 156   have step (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
 157       (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
 158       (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key)) := by
 159     by_cases isToken : ix.program_id = token
 160     · rcases good with system | tag
 161       · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 162         exact False.elim (system_built_not_token a b c d e f g h ix system token initialization.2.1 isToken)
 163       · exact init token mint pda initial initialization ix b key isToken tag live entry
 164     · obtain ⟨up,sp⟩ := foreign token ix b key owner isToken
 165       exact ⟨up,sp⟩
 166   cases c <;> first | exact (step _ shape).1 _ | exact (step _ shape).2 _ _
 167
 168 #print axioms call_rawEffect16
 169 #print axioms allowed_op16
 170 #print axioms pool_ledger16
 171 #print axioms noTransfer_step16
 172 end AspisRefine.Pool.VaultCons.Hybrid16
 173 end
```


## Inherited package source: AspisVaultRootSequence13.lean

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

## Inherited package source: AspisVaultCustodyBytes11.lean

```lean
   1 import AspisVaultFreezeGap10
   2 import AspisVaultConfiguration
   3
   4 /-! Round 11: explicit split of round 9, as ruled in the round-10 FINDING.
   5 The earlier configurationBytes and freeze counterexample are retained unchanged.
   6
   7 Contracts below project the ADOPTED SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   8 paragraphs quoted verbatim in AspisVaultFreezeGap10. They introduce no axioms.
   9 SPL's full transition semantics supplies the packing/authorization alternatives;
  10 runtime supplies writer ownership and PDA signature provenance. Deployment
  11 linkage of the Token decoder/image and complete trace remains a release input.
  12
  13 IMPORTANT SCOPE: absence of Pool ANYWHERE in the invocation ancestry is stronger
  14 than a non-Pool top-level program. We prove the former and expose the remaining
  15 source/trace link for the latter. We do not install the false projection that a
  16 non-Pool top-level caller precludes a nested Pool invoke_signed.
  17
  18 Freeze authorization includes legacy Token multisig validation: the authority
  19 account itself need not carry signer privilege in that branch. 'Signed by the
  20 mint freeze authority' must mean this authorization, not always is_signer=true.
  21 -/
  22 noncomputable section
  23 namespace AspisRefine.Pool.VaultConfig.Split11
  24 open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
  25
  26 /-- Program owner and the serialized custody fields: mint [0,32), authority
  27 [32,64), delegate [72,108), is_native [109,121), delegated_amount [121,129),
  28 close_authority [129,165). Amount [64,72) and state byte 108 are excluded.
  29 Optional payloads as well as tags are retained, as in the earlier projection. -/
  30 def custodyConfigurationBytes (account : account_write.AccountCopyV1) :=
  31   (account.copied_owner, account.copied_data.deref.val.take 64 ++
  32     (account.copied_data.deref.val.drop 72).take 36 ++
  33     account.copied_data.deref.val.drop 109)
  34
  35 def stateByte11 (account : account_write.AccountCopyV1) : Option U8 :=
  36   (account.copied_data.deref.val.drop 108).head?
  37
  38 /-- Full symbolic legacy packing; every component is variable. -/
  39 def packed11 (head amount delegate : List U8) (state : U8) (tail : List U8) :=
  40   head ++ amount ++ delegate ++ [state] ++ tail
  41
  42 /-- Pure byte fact, independent of Token/runtime trust and concrete numerals. -/
  43 theorem packed_custody11 (account : account_write.AccountCopyV1)
  44     (head amount delegate tail : List U8) (state : U8)
  45     (headLength : head.length = 64) (amountLength : amount.length = 8)
  46     (delegateLength : delegate.length = 36)
  47     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  48     custodyConfigurationBytes account = (account.copied_owner, head ++ delegate ++ tail) := by
  49   simp [custodyConfigurationBytes, bytes, packed11, List.take_append,
  50     List.drop_append, headLength, amountLength, delegateLength]
  51
  52 theorem packed_state11 (account : account_write.AccountCopyV1)
  53     (head amount delegate tail : List U8) (state : U8)
  54     (headLength : head.length = 64) (amountLength : amount.length = 8)
  55     (delegateLength : delegate.length = 36)
  56     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  57     stateByte11 account = some state := by
  58   simp [stateByte11, bytes, packed11, List.drop_append,
  59     headLength, amountLength, delegateLength]
  60
  61 /-- Raw amount/state packing effect. This permits independent amount and state
  62 changes; authorization and opcode restrictions are separate clauses. -/
  63 def PackedEffect11 (before after : account_write.AccountCopyV1) : Prop :=
  64   after.copied_owner = before.copied_owner ∧
  65   ∃ head oldAmount newAmount delegate tail oldState newState,
  66     head.length = 64 ∧ oldAmount.length = 8 ∧ newAmount.length = 8 ∧
  67     delegate.length = 36 ∧ tail.length = 56 ∧
  68     before.copied_data.deref.val = packed11 head oldAmount delegate oldState tail ∧
  69     after.copied_data.deref.val = packed11 head newAmount delegate newState tail
  70
  71 theorem packed_effect_custody11 (before after : account_write.AccountCopyV1)
  72     (effect : PackedEffect11 before after) :
  73     custodyConfigurationBytes after = custodyConfigurationBytes before := by
  74   obtain ⟨owner,h,oa,na,d,t,os,ns,hl,ol,nl,dl,_,b,a⟩ := effect
  75   rw [packed_custody11 after h na d t ns hl nl dl a,
  76     packed_custody11 before h oa d t os hl ol dl b,owner]
  77
  78 /-- Named round-1 initial domain, not an assumed preservation fact. Borrowed
  79 and copied images must still be linked to the physical initial image. -/
  80 def Initial11 (token mint pda : solana_pubkey.Pubkey)
  81     (initial : account_write.AccountCopyV1) : Prop :=
  82   initial.copied_owner = token ∧
  83   vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  84   ∃ parsed, vault.parse_legacy_token_account_v1 initial.copied_data.deref = .ok (.Ok parsed) ∧
  85     parsed.mint = mint ∧ parsed.authority = pda ∧ Clean parsed
  86
  87 /-- The named canonical-address precondition of RUNTIME-CUSTODY21. -/
  88 def Canonical11 (program pda : solana_pubkey.Pubkey) : Prop :=
  89   ∃ pool bump, vault.pool_v1_vault_authority_address program pool = .ok (pda,bump)
  90
  91 def Live11 (account : account_write.AccountCopyV1) : Prop :=
  92   stateByte11 account = some (1#u8) ∨ stateByte11 account = some (2#u8)
  93
  94 /-- Observation carrier only. `ancestors` lists ALL caller program ids, not
  95 just the immediate caller. Mint freeze authority is read at THIS occurrence. -/
  96 structure Step11 where
  97   program : solana_pubkey.Pubkey
  98   ancestors : List solana_pubkey.Pubkey
  99   signers : List solana_pubkey.Pubkey
 100   opcode : U8
 101   -- Decoder observation: non-multisig, non-system/incinerator vault authority.
 102   ordinaryVaultAuthority : Bool
 103   mint : solana_pubkey.Pubkey
 104   freezeAccountAuthority : solana_pubkey.Pubkey
 105   freezeAuthority : Option solana_pubkey.Pubkey
 106   multisigMembers : List solana_pubkey.Pubkey
 107   threshold : Nat
 108   before : account_write.AccountCopyV1
 109   after : account_write.AccountCopyV1
 110
 111 /-- Exact authorization alternatives needed here. In the multisig alternative,
 112 observed distinct configured members provide the threshold. Decoder/linkage
 113 must identify the Token-owned initialized multisig, its m/n and member list.
 114 No fact about the state byte is contained in this predicate. -/
 115 def FreezeAuthorization11 (e : Step11) : Prop :=
 116   ∃ authority, e.freezeAuthority = some authority ∧
 117     e.freezeAccountAuthority = authority ∧
 118     (authority ∈ e.signers ∨
 119       (0 < e.threshold ∧ e.threshold ≤ e.multisigMembers.length ∧
 120        e.multisigMembers.Nodup ∧ ∀ key ∈ e.multisigMembers, key ∈ e.signers))
 121
 122 /-- Decoded FreezeAccount/ThawAccount, with matching vault mint supplied by the
 123 semantic projection. Opcodes 10/11 are the legacy Token discriminants. -/
 124 def FreezeInstruction11 (token mint : solana_pubkey.Pubkey) (e : Step11) : Prop :=
 125   e.program = token ∧ e.mint = mint ∧
 126   ((e.opcode = 10#u8 ∧ stateByte11 e.before = some (1#u8) ∧
 127       stateByte11 e.after = some (2#u8)) ∨
 128    (e.opcode = 11#u8 ∧ stateByte11 e.before = some (2#u8) ∧
 129       stateByte11 e.after = some (1#u8))) ∧ FreezeAuthorization11 e
 130
 131
 132 set_option pp.fullNames true
 133 set_option pp.piBinderNames true
 134 #check @packed_custody11
 135 #print axioms packed_custody11
 136 #check @packed_state11
 137 #print axioms packed_state11
 138 #check @packed_effect_custody11
 139 #print axioms packed_effect_custody11
 140
 141 end AspisRefine.Pool.VaultConfig.Split11
 142 end
```
