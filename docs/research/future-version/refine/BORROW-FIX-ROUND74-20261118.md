# BORROW-FIX round 74 — checkpoint entry gates

Status: target not yet established. Item 31 remains suspended. This is partial work within item 1. The requested successful checkpoint handler and the composed withdrawal witness are not established. Items 2 and 3 were not reached.

[Compile receipts](BORROW-FIX-ROUND74-20261118-evidence/COMPILES.json); [ordered search path](BORROW-FIX-ROUND74-20261118-evidence/LEAN-PATH.txt). The source base is `8fc513a55a0c49ad15d1cf937c6c900072ba4604`, with X21 pin `25693841f3e`. The entry, wire, table and views modules and the comparison contract have source-matching successful compiles. Failed elaborations are included in the receipts; their recovery terms are not evidence of proofs. No unchanged failed compile was repeated.

## Established

The full theorem statements and binders are reproduced below. These are local emitted-source helpers, not source-to-model refinements. The wire is `[65,83,56,67,1,8,1,0]`. The table holds twelve supplied accounts, ordered master, lanes 0–7, checkpoint, payer, system. The account count and unique-key scan succeed for that table, and the four named index reads and eight-lane range produce the corresponding views. This does not establish account observations, a successful handler, or consistent observations across its stages.

The shared-slice inequality external reached by the checkpoint instruction is distinct from the slice inequality external used by the older contract. `poolSharedSliceArrayNe74` states the length-sensitive byte-slice/array inequality contract for the former, under CoreArraySliceOps (HM-D); the trust map identifies this precise shared-reference implementation at the checkpoint decoder. Rust core `array/equality.rs` gives the comparison behavior. The contract is a proposition and is a hypothesis where used, not an axiom or proof of handler success.

`checkpoint_count74` assumes only the exact count. `checkpoint_instruction74` assumes the comparison row and a successful encoder equation; `checkpoint_wire_encoded74` discharges the latter for the concrete wire, and `checkpoint_wire_decodes74` retains the row. `checkpoint_table_count74` and `checkpoint_table_views74` require only the supplied table. `checkpoint_table_unique74` assumes distinct account keys and the SdkTypeModels Pubkey equality and byte contracts, as in `unique_eight14`. These are branch/domain and external-row assumptions, not proof that a deployment supplies such a table.

All successful `#print axioms` outputs are in the receipts. The nonlogical constants there are the pinned emission externals: shared-slice inequality is CoreArraySliceOps; Pubkey, its constructor, byte conversion and equality are SdkTypeModels; Rc and RefCell are S2TrustedSdkBorrow. No new axiom is declared. No limit was raised.

## Full statements

`AspisCheckpointEntry74.lean:9`

```lean
theorem checkpoint_count74 (accounts : Slice solana_account_info.AccountInfo)
    (h : Slice.len accounts = pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT) :
    pair_forest.require_exact_account_count accounts
      pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT = .ok (.Ok ()) 
```

`AspisCheckpointEntry74.lean:15`

```lean
theorem checkpoint_instruction74
    (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (wire : Array U8 8#usize)
    (encoded : pair_forest.encode_pair_forest_checkpoint_instruction_v1 = .ok wire) :
    pair_forest.decode_pair_forest_checkpoint_instruction_v1 (Array.to_slice wire) = .ok (.Ok ()) 
```

`AspisCheckpointWire74.lean:11`

```lean
theorem checkpoint_wire_encoded74 :
    pair_forest.encode_pair_forest_checkpoint_instruction_v1 = .ok checkpointWire74 
```

`AspisCheckpointWire74.lean:21`

```lean
theorem checkpoint_wire_decodes74 (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74) :
    pair_forest.decode_pair_forest_checkpoint_instruction_v1 (Array.to_slice checkpointWire74) = .ok (.Ok ())
```

`AspisCheckpointTable74.lean:13`

```lean
theorem checkpoint_table_count74 (a : Fin 12 → solana_account_info.AccountInfo) :
    pair_forest.require_exact_account_count (checkpointTable74 a)
      pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT = .ok (.Ok ()) 
```

`AspisCheckpointTable74.lean:19`

```lean
theorem checkpoint_table_unique74 (a : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (checkpointTable74 a) = .ok (.Ok ()) 
```

`AspisCheckpointTableViews74.lean:11`

```lean
theorem checkpoint_table_views74 (a : Fin 12 → solana_account_info.AccountInfo) :
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok (a 0) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok (a 9) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX = .ok (a 10) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX = .ok (a 11) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (checkpointTable74 a) {start := 1#usize, «end» := 9#usize} = .ok (checkpointLanes74 a) 
```

## Item 31 scope

No item-31 witness is established. `joint_load64` remains conditional on a successful checkpoint run and its stated observation and validity hypotheses. The account table constructed here has not been connected to the lane decoder, master, checkpoint images or later withdrawal stages. This does not lift the withdrawal suspension.

## Stopping point and handoff

Stopped in item 1 after the instruction, account-count, unique-key and indexed-view gates. Next derive the payer and system check from their account observations, connect the eight indexed lane reads to `checkpoint_decoder_roots73`, establish master decoding and the successful plan and encoders on the same table, then construct the creation or reuse and write stages and apply `checkpoint_run_stored60`. The table's observation compatibility remains to be checked. Item 32 adopts row R; item 33 adopts the array rows. Neither `AtSuccessfulSites26` nor `AtSitesCk59` is derived here, and history is not built. No counterexample is claimed.

Validation used the focused X21 builds in the receipts, each in its own eight-GiB, zero-swap scope; earlier proof objects were reused. There was no full manifest replay and no background job remains.

Status: target not yet established.

landing check exits 0.
