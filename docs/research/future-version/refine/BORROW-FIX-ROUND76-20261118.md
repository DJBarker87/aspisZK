# BORROW-FIX round 76 — checkpoint master boundary

Status: target not yet established.

`checkpoint_master_from_image76` is a local source-helper theorem, not a successful checkpoint run or source-to-model refinement. It establishes the checkpoint decoder's successful result for a writable master account given the following conditions. The account has the supplied pool owner and is writable, nonsigning and non-executable by construction. `fixed` is the adopted `Fixed10` collection of SDK and core contracts; `borrow` and `read` are successful observations of the account's own borrow and byte read; `decode` is the pure master codec result; `keyBytes` is a successful key observation; `pda` is the successful address derivation. These observations are conditional, not a claim that a real invocation has occurred. The codec result can be supplied by the applicable previously proved codec, subject to its hypotheses.

Full statement ([source](../lean/refine/AspisCheckpointMasterBoundary76.lean), line 13):

```lean
theorem checkpoint_master_from_image76
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 384#usize) (fixed : Fixed10)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (CheckpointMasterInfo76 info pool) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (decode : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      (Array.to_slice bytes) = .ok (.Ok master))
    (keyBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (pda : solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump)
      pool = .ok (.Ok info.key)) :
    pair_forest.decode_checkpoint_master_box_v1 pool (CheckpointMasterInfo76 info pool) = .ok (.Ok master)
```

The compile receipt and ordered path are [COMPILES.json](BORROW-FIX-ROUND76-20261118-evidence/COMPILES.json) and [LEAN-PATH.txt](BORROW-FIX-ROUND76-20261118-evidence/LEAN-PATH.txt). The printed external constants belong to the pinned emission; their trust-row mapping is in [EXTERNAL-SITES.md](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md). `Fixed10` and the observations are described in the round 10 and 12 records. The slice inequality contract is an instance of adopted CoreArraySliceOps, census line 111; owner items 32 and 33 are adopted.

Item 1 remains open at the joint handler: alias-free planning, the plan and encoding, account creation or reuse and writes still need to be joined with the existing decoder and table gates. The successful run hypothesis of `joint_load64` has not been established. Item 2 was not reached: item 31 remains suspended; no composed withdrawal witness over images written by a checkpoint run is claimed. Item 3 was not reached. Next: establish the planning and write stages under individual source-level observations, then join the one-table run.
