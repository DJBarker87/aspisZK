## AspisCheckpointAlias78.lean

```lean
theorem checkpoint_alias_free78 (a : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    pair_forest.require_alias_free (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok ())
```

## AspisCheckpointZeroed78.lean

```lean
theorem checkpoint_zeroed78 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (rent : solana_rent.Rent)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64)
    (owner : info.owner = pool) (writable : info.is_writable = true) (executable : info.executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize)))
    (balance : solana_account_info.AccountInfo.impl.lamports info = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 192#usize = .ok true) :
    pair_forest.checkpoint_zeroed_data_len_v1 pool info none rent = .ok (.Ok 192#usize)
```

## AspisCheckpointWrites78.lean

```lean
theorem checkpoint_writes78
    (checkpoint master : solana_account_info.AccountInfo)
    (checkpointImage : Array U8 192#usize) (masterImage : Array U8 384#usize)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (masterBytes : Array U8 384#usize)
    (borrow : solana_account_info.AccountInfo.try_borrow_data master = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice masterBytes))
    (writeCheckpoint : account_write.write_account_data_v1 checkpoint 0#usize
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
      (Array.to_slice checkpointImage) = .ok (.Ok ()))
    (writeMaster : account_write.write_account_data_v1 master 0#usize
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
      (Array.to_slice masterImage) = .ok (.Ok ())) :
    pair_forest.write_checkpoint_accounts_v1 checkpoint master 192#usize checkpointImage masterImage = .ok (.Ok ())
```

