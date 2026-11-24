# BORROW-FIX round 111

[withdraw_checkpoint_reads111](../lean/refine/AspisWithdrawCheckpointReads111.lean#L12) is a local physical-state helper. It connects the two withdrawal borrow reads to the preceding checkpoint's committed master and checkpoint image bytes. It applies round 110 twice and uses the adopted borrow-carried observation. It does not construct the transactions, prove that their observations coexist, or establish a withdrawal witness or source-to-model refinement.

Its full statement is:

```lean
theorem withdraw_checkpoint_reads111
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (root : Execution21) (cells : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo)
    (master ck : solana_account_info.AccountInfo) (im ic : Usize)
    (gm gc : core.cell.Ref (Slice U8))
    (rm rc : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (mb cb mi ci : Slice U8)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (rootEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (soleRoot : withdrawal.2.map Prod.fst = [root])
    (threading : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (masterOwner : (root.pre master.key).copied_owner = pool)
    (ckOwner : (root.pre ck.key).copied_owner = pool)
    (entry : AspisContracts.EntryData cells accounts root)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (masterIndex : Slice.index_usize accounts im = .ok master)
    (ckIndex : Slice.index_usize accounts ic = .ok ck)
    (masterBorrow : solana_account_info.AccountInfo.try_borrow_data master = .ok (.Ok gm,rm))
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data ck = .ok (.Ok gc,rc))
    (masterRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok mb)
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gc = .ok cb)
    (masterImage : (checkpoint.1.after master.key).copied_data.deref.val = mi.val)
    (ckImage : (checkpoint.1.after ck.key).copied_data.deref.val = ci.val) :
    mb.val = mi.val ∧ cb.val = ci.val
```

Hypotheses: `system`, `pool`, `checkpoint`, `withdrawal`, `root`, `cells`, `accounts`, `master`, `ck`, `im`, `ic`, `gm`, `gc`, `rm`, `rc`, `mb`, `cb`, `mi`, and `ci` select the two transactions, invocation, account handles, read guards and images. `preprocess` is the runtime preprocessing contract; `different` distinguishes Pool and System. `rootEnumeration`, `soleRoot`, and `threading` describe the withdrawal transaction assembly; `transactions` threads the transaction endpoints. `masterOwner` and `ckOwner` say the withdrawal entry accounts are Pool-owned. `entry` and `carried` are the adopted entry-deserialization and borrow observations; `masterIndex` and `ckIndex` locate the accounts, and the four borrow/read hypotheses are observations at those accounts. `masterImage` and `ckImage` are the two endpoint equalities provided by round 109 when these account keys are identified with its table entries. None proves the observations jointly satisfiable.

The [receipt](BORROW-FIX-ROUND111-20261118-evidence/COMPILES.json) records the focused X21 compile. The revision is the source parent and the source hash identifies the compiled new module. The logical axioms are `propext`, `Classical.choice`, and `Quot.sound`; `solana_pubkey.Pubkey` is SdkTypeModels, `solana_sdk_ids.system_program.id` is SdkConstant, and `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, `solana_account_info.AccountInfo.try_borrow_data`, and `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` are S2TrustedSdkBorrow. Item 32 adopts row R; item 33 adopts the Array each_ref and map rows used in the checkpoint construction. No unchanged compile was repeated.

The two image equalities still need instantiation at the round-109 table and identification with the round-60 withdrawal encodings. The selected lane, anchor, remaining withdrawal observations, checkpoint and withdrawal transaction classes, and `sequence_solvency58` remain to be assembled. The common-satisfier audit must check the separate invocation cells, borrow and write observations, all account metadata and indices, lane selection and the transaction endpoints together; it has not been established here.

## Item 31 scope

Item 31 remains suspended. This helper does not provide a composed withdrawal witness over images from a real checkpoint run. Its conditional byte equalities are one connection needed by that witness; they do not establish the rest of the withdrawal or the joint satisfiability of the assumptions.

landing check exits 0.

Status: target not yet established.
