# BORROW-FIX round 79 — checkpoint reuse selection

Status: target not yet established. This is partial work on the requested checkpoint join. The successful handler and composed withdrawal witness are not established.

## Established

[`checkpoint_fresh_reuse79`](../lean/refine/AspisCheckpointFresh79.lean:9) proves that the emitted fresh-PDA planner selects `ProgramOwnedZeroed` for the supplied account, using the account's own key as the expected address. It is a local source-helper theorem, not a source-to-model refinement or a successful checkpoint run. Its full statement is:

```lean
theorem checkpoint_fresh_reuse79 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (executable : info.executable = false) (signer : info.is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize))) :
    processor.plan_fresh_program_pda info pool info.key 192#usize =
      .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed)
```

`fixed` supplies the adopted SDK/core contracts, including Pubkey equality. `owner`, `writable`, `executable` and `signer` are the branch's account metadata conditions. `borrow` and `read` are the account's SDK observations and specify its 192-byte zero image. These are conditional observations, not a construction of a physical account. The PDA address still has to be linked to the account key through the checkpoint address observation. The metadata and zero-image conditions overlap the round-78 zeroed validation conditions; the signer condition is required by this planner.

The [receipt](BORROW-FIX-ROUND79-20261118-evidence/COMPILES.json) records the source hash, source base, attempt, resources, printed axioms and ordered X21 search path at pin `25693841f3e`; the [path list](BORROW-FIX-ROUND79-20261118-evidence/LEAN-PATH.txt) is committed separately. The one focused compile exits 0 in an eight-GiB, zero-swap scope. Existing dependency objects were reused. The runner's revision marker predates the source base; the receipt records the actual checked-out source base. No limit was raised and no unchanged compile was repeated. No background job remains.

The printed logical axioms are `propext`, `Classical.choice`, and `Quot.sound`. The emitted Pubkey, key operations and SDK id externals are SdkTypeModels; `Rc`, `Ref`, `RefCell`, account data operations and dereference are S2TrustedSdkBorrow; slice comparisons are CoreArraySliceOps; option/result operations are CoreOptionResultCombinators; chunks and iterator operations are CoreSliceIteratorModel; account-meta constructors are SdkInstructionBuilders. The printed closure includes inherited `Fixed10` dependencies and unused branches; it does not assert those calls occur on this path. The external-site mapping is in [round 12](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md). Owner item 32 adopts row R, and item 33 adopts the array rows; neither is used to derive a physical call-tree claim here.

## Item 31 scope and stopping point

Stopped in item 0 at positive planning. The pure planner checks master validity, the initialized-lane mask, root canonicality, eight lane sequences, progression when there is a prior checkpoint, checked sequence increment, and next-master validity. The emitted account planner additionally computes the global root and checkpoint address and encodes the plan's master and checkpoint. These steps have not been proved successful from the same table's existing hypotheses. `plan_checkpoint57` and `plan_value60` characterize a successful pure plan and do not prove one exists. The reuse selection theorem above supplies one missing step, but does not prove the plan or encodings.

Item 1, `checkpoint_run_success77`, was not reached. The wire, table, payer, decoder, master, planning, reuse, zeroed and write pieces have not been joined on one table. Item 2 was not reached: `joint_load64` still assumes a successful checkpoint run and its stated observations and validity conditions, and the later withdrawal stages are not composed over that table. Item 31 remains suspended. No counterexample is claimed. Next prove positive pure planning and the encoders from the stated master and lane conditions, link the derived checkpoint address to the account, then form the handler join before composing withdrawal.

landing check exits 0.

Status: target not yet established.
