# Round 120 theorem statements

## AspisCheckpointSelectedReads120

```lean
theorem checkpoint_selected_reads120
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (ckroot wroot : Execution21) (ckcells wcells : PoolCellBytes)
    (ckaccounts waccounts : Slice solana_account_info.AccountInfo)
    (table : Fin 12 → solana_account_info.AccountInfo) (i : Fin 8)
    (unique : Function.Injective (fun j => (table j).key))
    (wa : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (cr wr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (cb wb : Slice U8)
    (keys : wa.key = (table ⟨i.val + 1, by omega⟩).key)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (ckEnumeration : checkpoint.1.instructions = checkpoint.2.map Prod.fst)
    (ckSole : checkpoint.2.map Prod.fst = [ckroot])
    (ckThread : Thread21 checkpoint.1.instructions checkpoint.1.entry checkpoint.1.tentative)
    (ckEntry : AspisContracts.EntryData ckcells ckaccounts ckroot)
    (ckCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried ckcells)
    (ckIndex : Slice.index_usize ckaccounts ci = .ok (table ⟨i.val + 1, by omega⟩))
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data (table ⟨i.val + 1, by omega⟩) = .ok (.Ok cg,cr))
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok cb)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (wEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (wSole : withdrawal.2.map Prod.fst = [wroot])
    (wThread : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (wroot.pre wa.key).copied_owner = pool)
    (wEntry : AspisContracts.EntryData wcells waccounts wroot)
    (wCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried wcells)
    (wIndex : Slice.index_usize waccounts wi = .ok wa)
    (wBorrow : solana_account_info.AccountInfo.try_borrow_data wa = .ok (.Ok wg,wr))
    (wRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok wb) :
    cb = wb
```

## AspisCheckpointSelectedLane120

```lean
theorem checkpoint_selected_lane120
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (ckroot wroot : Execution21) (ckcells wcells : PoolCellBytes)
    (ckaccounts waccounts : Slice solana_account_info.AccountInfo)
    (table : Fin 12 → solana_account_info.AccountInfo) (i : Fin 8)
    (unique : Function.Injective (fun j => (table j).key))
    (wa : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (cr wr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,⟨b 4,master,4#u8,t 4⟩,
      ⟨b 5,master,5#u8,t 5⟩,⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (wm : Array U8 32#usize) (wid wbump : U8) (wt : Tree12) (empty : EmptyRoots12)
    (cn : master.val ≠ List.replicate 32 (0#u8)) (wn : wm.val ≠ List.replicate 32 (0#u8))
    (wrange : wid.val < 8) (cindex : (t i).next_leaf_index.val ≤ 2^20)
    (windex : wt.next_leaf_index.val ≤ 2^20)
    (croot : CanonicalWords11 (t i).root) (wrootCanonical : CanonicalWords11 wt.root)
    (cf : CanonicalNodes12 (t i).frontier) (wf : CanonicalNodes12 wt.frontier)
    (cv : IncrementalMerkleTreeV1.validate_with_empty_roots (t i) empty = .ok (.Ok ()))
    (wv : IncrementalMerkleTreeV1.validate_with_empty_roots wt empty = .ok (.Ok ()))
    (keys : wa.key = (table ⟨i.val + 1, by omega⟩).key)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (ckEnumeration : checkpoint.1.instructions = checkpoint.2.map Prod.fst)
    (ckSole : checkpoint.2.map Prod.fst = [ckroot])
    (ckThread : Thread21 checkpoint.1.instructions checkpoint.1.entry checkpoint.1.tentative)
    (ckEntry : AspisContracts.EntryData ckcells ckaccounts ckroot)
    (ckCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried ckcells)
    (ckIndex : Slice.index_usize ckaccounts ci = .ok (table ⟨i.val + 1, by omega⟩))
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data (table ⟨i.val + 1, by omega⟩) = .ok (.Ok cg,cr))
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok (Array.to_slice (laneBytes3 master (UScalar.ofNat i.val (by scalar_tac)) (b i) (t i))))
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (wEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (wSole : withdrawal.2.map Prod.fst = [wroot])
    (wThread : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (wroot.pre wa.key).copied_owner = pool)
    (wEntry : AspisContracts.EntryData wcells waccounts wroot)
    (wCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried wcells)
    (wIndex : Slice.index_usize waccounts wi = .ok wa)
    (wBorrow : solana_account_info.AccountInfo.try_borrow_data wa = .ok (.Ok wg,wr))
    (wRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok (Array.to_slice (laneBytes3 wm wid wbump wt))) :
    (lanes.val[i.val]'(by simp)) = (⟨wbump,wm,wid,wt⟩ : PoolV1PairForestLaneStateV1)
```
