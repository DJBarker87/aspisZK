# REBUILD-X20 switchover replay

> **Round 2 provenance FINDING:** landed `AspisSemanticHighRanges` and
> `AspisSemanticRound7Audit` import `TrustedStd_rangeClone`, while the committed
> source is `contracts/TrustedStd_rangeClone.lean` (module
> `contracts.TrustedStd_rangeClone`). Nineteen landed modules reach this missing
> module name. They are findings, not exclusions. The historical
> `contracts.SdkTypeModels_poolAccountInfoClone` name also differs from the actual
> landed `contracts.S2TrustedSdkBorrow_poolAccountInfoClone`; no rename was made.
> Round 2 stopped after B for evidence landing; no replay gate has run.

Status: target not yet established.

Gate: **FAIL; no switchover approval**. Frozen `origin/future-version` and source revision: `fc414b0e6e0a7abce98bce3c9068b626149c2165`. All 1,067 landed refine source files, including bind/contracts, are inventoried. No Rust, emission, Aeneas, model or proof source was edited. [HOLD](rebuild-x20/HOLD-retained.txt) remains the lead's and was retained.

The run records {'pass': 461, 'failed': 7, 'blocked': 801, 'axioms-failed': 1} across 1270 selected modules; landed refine results: {'pass': 453, 'blocked': 610, 'failed': 3, 'axioms-failed': 1}. Another 81 old-set/namespace modules have no byte-identical committed source. Blocked modules were not compiled. Failed branches and their dependants were stopped; independent modules continued.

## Inputs and import graph

Read the X20 README and lead disposition before starting. The disposition re-baselines the library inventory to the same-recipe unpatched control. This replay reuses the accepted patched library and emission objects; it does not repeat their build or inventory gate.

The compiled-header tool [Imports](rebuild-x20/Imports.lean.txt) read 3,960 `.olean` headers through `REBUILD-X20-import-headers-01` (exit 0). Its [complete output](rebuild-x20/import-headers.tsv), combined with the prior [R33 compiled import graph](rebuild-x20/r33-import-graph.tsv.gz), has zero unresolved nodes. [Classification](rebuild-x20/import-classification.json), with [one explicit Aeneas-import witness per set](rebuild-x20/import-witnesses.json), is transitive and conservative across duplicate historical module names. Every listed object set contains Aeneas-dependent modules; no whole set is treated as a pure Mathlib set. Aeneas-free subgraphs are reused read-only by reference, with prerequisite checks forbidding affected old-object fallback.

| Old object root relative to W | Modules | Aeneas-dependent | Aeneas-free |
|---|---:|---:|---:|
| `x6/objs` | 1392 | 158 | 1234 |
| `x7/runs/cand-ad4956469732/verifier/native/out` | 4 | 4 | 0 |
| `x7/runs/cand-ad4956469732/pool/native/out` | 4 | 4 | 0 |
| `p0/abs/objs` | 400 | 374 | 26 |
| `p0/acc/objs` | 64 | 63 | 1 |
| `p0/acc/pool-objs` | 102 | 102 | 0 |
| `p0/bind/objs` | 828 | 442 | 386 |
| `p0/codec/objs` | 17 | 17 | 0 |
| `p0/coll/objs` | 6 | 6 | 0 |
| `p0/dig/objs` | 136 | 136 | 0 |
| `p0/env/objs` | 50 | 50 | 0 |
| `p0/geom/objs` | 306 | 280 | 26 |
| `p0/geom/reuse-objs` | 170 | 158 | 12 |
| `p0/lead/objs` | 1 | 1 | 0 |
| `p0/merkle/objs` | 86 | 86 | 0 |
| `p0/parse/objs` | 126 | 103 | 23 |
| `p0/rr/objs` | 13 | 9 | 4 |
| `p0/sem/objs` | 137 | 136 | 1 |
| `p0/semb/objs` | 44 | 44 | 0 |
| `p0/wts/objs` | 74 | 48 | 26 |

The old verifier path begins `p0/bind/objs:p0/env/objs:x6/objs`, then the pinned verifier native objects, old x3 Aeneas and nine x3 packages. The old Pool path additionally begins `p0/acc/pool-objs`. Both advertised `W/x20/lean_path_*_bind.txt` inputs were absent. Their absence and the exact old, package and joint path contents are preserved in [input-environments.json](rebuild-x20/input-environments.json). All twelve checks of the four principal pinned/raw/native/joint source hashes passed ([hashes](rebuild-x20/emission-hashes.json)).

The [host `LEAD-NOTES.md`](rebuild-x20/host-lead-notes.txt) requires packaged `W/x20/joint/out` objects and joint-built contracts. Both candidate program paths therefore use the packaged program objects, rather than mixing standalone and packaged external namespaces. The three new environment files are under `W/p0/rebuild-x20/`: `lean_path_verifier_bind.txt`, `lean_path_pool_bind.txt`, and `lean_path_joint.txt`; their exact contents are also copied beside this record. JSON rows classify verifier, Pool, joint and model modules by their transitive program imports and identify the corresponding environment file; all three files deliberately select the same packaged program universe. They are **candidate, gate-failed environments**, not a release environment. Shared lead environment files were not modified.

## Source provenance and stopped branches

Every compiled source is copied byte-for-byte from a tracked blob at the frozen revision. [source-plan.json](rebuild-x20/source-plan.json) records the committed path, hash, original host match and imports. The exhaustive [catalog check](rebuild-x20/full-source-catalog-check.json) hashed all 29,613 tracked Lean paths (19,076 unique blobs, 200,752,734 bytes): none of the available missing host sources occurs under another committed Lean filename. Four old object modules have no retained host-source candidate in the scanned source roots. This is a direct-byte committed-source check; it does not claim that the earlier X6 port transformations cannot reconstruct a source. No port or proof changes were applied here. A source-provenance gap is a build blocker, not evidence of a false theorem. No older unported source was substituted for a different host source.

The initial driver split new `R0P` files between output roots. Four compiles failed on missing objects in the selected namespace root. This was a job setup error. The job was checkpointed after its active capped scope completed; eight of this job's new object artifacts were moved, byte-for-byte with hashes recorded, into one complete new root. Old objects were untouched. Failed branches were not retried. On checkpoint resumes, this job's candidate path files were re-serialized in place with identical contents, and the lane-owned axiom baseline manifest was expanded in place; those metadata writes did not follow the requested rename replacement rule. No shared file or proof source was replaced. The final candidate path files were written atomically. Subsequent compiles use the single complete new root. [Relocations](rebuild-x20/object-relocations.json) retain original and final paths; original receipt commands remain unchanged.

Exact compiler errors, stdout (including rejected `sorryAx` from failed elaboration), stderr and cgroup/timing receipts are retained in [REBUILD-X20.json](REBUILD-X20.json). Failed elaboration output is not admitted proof evidence. The external-resolution map below is diagnostic only; no mechanical reference rename or proof adaptation was performed.

| Failed module | Exit | Receipt attempt |
|---|---:|---|
| `R0P.PositivityChain` | 1 | `REBUILD-X20-R0P_PositivityChain-1794867917341002603` |
| `R0P.Zerocheck` | 1 | `REBUILD-X20-R0P_Zerocheck-1794867938887506293` |
| `R0P.CopyRegistry` | 1 | `REBUILD-X20-R0P_CopyRegistry-1794867942544089686` |
| `R0P.LogUpCompress` | 1 | `REBUILD-X20-R0P_LogUpCompress-1794867944108663810` |
| `contracts.CoreArraySliceOps_sliceArrayEq` | 1 | `REBUILD-X20-contracts_CoreArraySliceOps_sliceArrayEq-1794868171544897413` |
| `AspisP1AccRound12PoolAudit` | 0 | `REBUILD-X20-AspisP1AccRound12PoolAudit-1794869123480100947` |
| `AspisSemanticPublicFinding` | 1 | `REBUILD-X20-AspisSemanticPublicFinding-1794869502748796885` |
| `AspisSemanticPublicEquation` | 1 | `REBUILD-X20-AspisSemanticPublicEquation-1794869522952280161` |

### `R0P.PositivityChain`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/R0P/PositivityChain.lean:1:0: error: object file '/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/refine-objs/R0P/PositivityWired.olean' of module R0P.PositivityWired does not exist

```

### `R0P.Zerocheck`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/R0P/Zerocheck.lean:1:0: error: object file '/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/refine-objs/R0P/Sumcheck.olean' of module R0P.Sumcheck does not exist

```

### `R0P.CopyRegistry`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/R0P/CopyRegistry.lean:1:0: error: object file '/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/refine-objs/R0P/Copy.olean' of module R0P.Copy does not exist

```

### `R0P.LogUpCompress`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/R0P/LogUpCompress.lean:1:0: error: object file '/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/refine-objs/R0P/Copy.olean' of module R0P.Copy does not exist

```

### `contracts.CoreArraySliceOps_sliceArrayEq`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/contracts/CoreArraySliceOps_sliceArrayEq.lean:21:4: error(lean.unknownIdentifier): Unknown constant `Aeneas.Std.Slice.Insts.CoreCmpPartialEqArray.eq`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/contracts/CoreArraySliceOps_sliceArrayEq.lean:22:6: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.ok` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Except.ok`
  [apply] `EST.Out.ok`
  [apply] `EStateM.Result.ok`
  [apply] `MatchResult.ok`
  [apply] `Result.ok`
  [apply] `Lean.Meta.DefEqArgsFirstPassResult.ok`
  [apply] `Std.Http.Response.ok`
  [apply] `Std.Http.Status.ok`
  [apply] `Result.match.ok`
  [apply] `Lean.Grind.CommRing.InvAtoms.ok`
  [apply] `Lean.Grind.CommRing.InvVars.ok`
  [apply] `Lean.Meta.Grind.CheckCoverageResult.ok`
'AspisContracts.CoreArraySliceOps.sliceArrayEq' depends on axioms: [sorryAx]

```

### `AspisP1AccRound12PoolAudit`

```text
keys_repeat_false : AspisContracts.SdkTypeModels.poolPubkeyEq →
  ∀ (keys : Aeneas.Std.Array solana_pubkey.Pubkey 18#usize) (count : Aeneas.Std.Usize),
    ↑count ≤ 18 →
      AspisX2.processor.keys_repeat keys count = Aeneas.Std.Result.ok false →
        ∀ (i j : Aeneas.Std.Usize),
          ↑i < ↑j →
            ↑j < ↑count →
              ∀ (a b : solana_pubkey.Pubkey),
                keys.index_usize i = Aeneas.Std.Result.ok a → keys.index_usize j = Aeneas.Std.Result.ok b → a ≠ b
'AspisRefine.Pool.keys_repeat_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
account_index_bound : ∀ (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (i : Aeneas.Std.Usize)
  (a : AspisX2.solana_account_info.AccountInfo),
  accounts.index_usize i = Aeneas.Std.Result.ok a → ↑i < (↑accounts).length
'AspisRefine.Pool.account_index_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
unique_accounts_disjoint : AspisContracts.SdkTypeModels.poolPubkeyEq →
  ∀ (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
      ∀ (i j : Aeneas.Std.Usize) (a b : AspisX2.solana_account_info.AccountInfo),
        i ≠ j →
          accounts.index_usize i = Aeneas.Std.Result.ok a →
            accounts.index_usize j = Aeneas.Std.Result.ok b → a.key ≠ b.key
'AspisRefine.Pool.unique_accounts_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
spend_layout_checks : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1),
  AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) →
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
      (↑layout.marker_index = 4 ∨ ↑layout.marker_index = 5) ∧
        ↑layout.payer_index = ↑layout.marker_index + 1 ∧
          ↑layout.token_start = ↑layout.marker_index + 7 ∧
            match layout.page with
            | AspisX2.pair_forest.PairForestSpendPageV1.Rollover n a => n = 4#usize ∧ ↑layout.marker_index = 5
            | x => ↑layout.marker_index = 4
'AspisRefine.Pool.spend_layout_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
range_account_index : ∀ (accounts tokens : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (start stop i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
  Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice AspisX2.solana_account_info.AccountInfo) accounts
        { start := start, «end» := stop } =
      Aeneas.Std.Result.ok tokens →
    tokens.index_usize i = Aeneas.Std.Result.ok a →
      ↑(start.wrapping_add i) = ↑start + ↑i ∧ accounts.index_usize (start.wrapping_add i) = Aeneas.Std.Result.ok a
'AspisRefine.Pool.range_account_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@prepare_layout_call : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize),
  AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut) →
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane inputs.withdrawal inputs.hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout)
'AspisRefine.Pool.prepare_layout_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
terminal_write_locations : ∀ (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize),
  AspisX2.pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
    ∃ laneAccount pageAccount markerAccount pageIndex pageWrite pageError laneEnd laneLen pageLen markerLen,
      accounts.index_usize 2#usize = Aeneas.Std.Result.ok laneAccount ∧
        accounts.index_usize pageIndex = Aeneas.Std.Result.ok pageAccount ∧
          accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok markerAccount ∧
            AspisX2.pair_forest.terminal_page_write_v1 layout.page laneAccount.key lane.tree.root
                  verified.authenticated.value.verified_afterstate =
                Aeneas.Std.Result.ok (pageIndex, pageWrite, pageError) ∧
              AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES =
                  Aeneas.Std.Result.ok laneEnd ∧
                AspisX2.pair_forest.account_data_len_v1 laneAccount =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok laneLen) ∧
                  AspisX2.pair_forest.account_data_len_v1 pageAccount =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok pageLen) ∧
                    AspisX2.pair_forest.created_or_account_data_len_v1 created markerAccount =
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok markerLen) ∧
                      AspisX2.pair_forest.write_range_fits_v1 laneLen 0#usize laneEnd
                            verified.next_lane_image.to_slice.len =
                          Aeneas.Std.Result.ok true ∧
                        AspisX2.pair_forest.root_page_write_fits_v1 pageWrite pageLen = Aeneas.Std.Result.ok true ∧
                          AspisX2.pair_forest.write_range_fits_v1 markerLen 0#usize
                                AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                                image.to_slice.len =
                              Aeneas.Std.Result.ok true ∧
                            AspisX2.account_write.write_account_data_v1 laneAccount 0#usize laneEnd
                                  verified.next_lane_image.to_slice =
                                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                              AspisX2.pair_forest.write_root_page_v1 pageAccount pageWrite =
                                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                                AspisX2.account_write.write_account_data_v1 markerAccount 0#usize
                                    AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                                    image.to_slice =
                                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.terminal_write_locations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
layout_prefix_token_disjoint : AspisContracts.SdkTypeModels.poolPubkeyEq →
  ∀ (accounts tokens : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
    (v d : AspisX2.solana_account_info.AccountInfo),
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
      Aeneas.Std.core.slice.index.Slice.index
            (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice AspisX2.solana_account_info.AccountInfo) accounts
            { start := start, «end» := stop } =
          Aeneas.Std.Result.ok tokens →
        tokens.index_usize 1#usize = Aeneas.Std.Result.ok v →
          tokens.index_usize 2#usize = Aeneas.Std.Result.ok d →
            ∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
              ↑i < ↑start → accounts.index_usize i = Aeneas.Std.Result.ok a → a.key ≠ v.key ∧ a.key ≠ d.key
'AspisRefine.Pool.layout_prefix_token_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
terminal_page_index_source : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1),
  AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) →
    ∀ (key : solana_pubkey.Pubkey)
      (afterstate : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
      (pageIndex : Aeneas.Std.Usize) (pageWrite : AspisX2.pair_forest.RootPageWriteV1)
      (pageError : AspisX2.error.PoolV1ProgramError),
      AspisX2.pair_forest.terminal_page_write_v1 layout.page key lane.tree.root afterstate =
          Aeneas.Std.Result.ok (pageIndex, pageWrite, pageError) →
        (↑pageIndex = 3 ∨ ↑pageIndex = 4) ∧ ↑pageIndex < ↑layout.marker_index
'AspisRefine.Pool.terminal_page_index_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
marker_stage_thread : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ∀ (execute : AspisX2.SignedCopyOneSemantics),
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute →
      ∀ (post : AspisX2.SignedInvocationPostState),
        AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post →
          ∀
            (unsignedPost :
              AspisX2.solana_instruction.Instruction →
                Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
                  AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState),
            AspisContracts.SdkInstructionBuilders.createWithSeedWritable →
              AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable →
                AspisContracts.SdkInstructionBuilders.assignWithSeedWritable →
                  AspisContracts.SdkInstructionBuilders.transferWritable →
                    AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost →
                      AspisContracts.RuntimeCpi.poolInvokeSignedFrame post →
                        AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post →
                          ∀ (before : AspisX2.PhysicalAccountState)
                            (runtime out : AspisX2.processor.SolanaPoolCpiRuntimeV1) (program : solana_pubkey.Pubkey)
                            (master account payer system : AspisX2.solana_account_info.AccountInfo)
                            (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
                            (planned marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
                            (rent : AspisX2.solana_rent.Rent) (created : Option Aeneas.Std.Usize),
                            AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1
                                  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                  runtime program master seeds account payer system planned rent =
                                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (marker, created), out) →
                              ∃ after,
                                MarkerStage execute post unsignedPost program master account payer system seeds created
                                    before after ∧
                                  (∀ (key : solana_pubkey.Pubkey),
                                      key ≠ payer.key → key ≠ account.key → after key = before key) ∧
                                    (∀ (n : Aeneas.Std.Usize),
                                        created = some n → ↑n = (↑(after account.key).copied_data.deref).length) ∧
                                      (created = none → after = before)
'AspisRefine.Pool.marker_stage_thread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
write_trace_apply : ∀ (post : AspisX2.WriteDataPostState),
  AspisContracts.AccountWriteBoundary.poolWriteData post →
    ∀ (before : AspisX2.PhysicalAccountState) (la pa ma : AspisX2.solana_account_info.AccountInfo)
      (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
      (pw : AspisX2.pair_forest.RootPageWriteV1) (le ll pl ml : Aeneas.Std.Usize),
      ↑ll = (↑(before la.key).copied_data.deref).length →
        ↑pl = (↑(before pa.key).copied_data.deref).length →
          ↑ml = (↑(before ma.key).copied_data.deref).length →
            AspisX2.pair_forest.write_range_fits_v1 ll 0#usize le verified.next_lane_image.to_slice.len =
                Aeneas.Std.Result.ok true →
              AspisX2.pair_forest.root_page_write_fits_v1 pw pl = Aeneas.Std.Result.ok true →
                AspisX2.pair_forest.write_range_fits_v1 ml 0#usize
                      AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                      image.to_slice.len =
                    Aeneas.Std.Result.ok true →
                  AspisX2.account_write.write_account_data_v1 la 0#usize le verified.next_lane_image.to_slice =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                    AspisX2.pair_forest.write_root_page_v1 pa pw =
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                      AspisX2.account_write.write_account_data_v1 ma 0#usize
                            AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                            image.to_slice =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                        (∀ (key : solana_pubkey.Pubkey),
                            (↑(terminalWritePost post la pa ma le verified image pw before
                                        key).copied_data.deref).length =
                              (↑(before key).copied_data.deref).length) ∧
                          ∀ (key : solana_pubkey.Pubkey),
                            key ≠ la.key →
                              key ≠ pa.key →
                                key ≠ ma.key →
                                  terminalWritePost post la pa ma le verified image pw before key = before key
'AspisRefine.Pool.write_trace_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
@prepare_terminal_creation_exact : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize),
  AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut) →
    ∃ master markerAccount payer system planned,
      accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok markerAccount ∧
          accounts.index_usize layout.payer_index = Aeneas.Std.Result.ok payer ∧
            accounts.index_usize layout.system_program_index = Aeneas.Std.Result.ok system ∧
              AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
                    layout.token_start inputs.hints =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan) ∧
                AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master
                    (terminalMarkerSeeds inputs) markerAccount payer system planned rent =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (marker, created), runtimeOut)
'AspisRefine.Pool.prepare_terminal_creation_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@settle_withdrawal_calls_exact : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1),
  AspisX2.pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master start (some p) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut) →
    ↑(start.wrapping_add 5#usize) = ↑start + 5 ∧
      ∃ tokenAccounts infos back poolBytes v d,
        Aeneas.Std.core.slice.index.Slice.index
              (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice AspisX2.solana_account_info.AccountInfo) accounts
              { start := start, «end» := start.wrapping_add 5#usize } =
            Aeneas.Std.Result.ok tokenAccounts ∧
          AspisX2.vault.exact_withdrawal_transfer_account_infos_v1 tokenAccounts =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok infos, back) ∧
            solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = Aeneas.Std.Result.ok poolBytes ∧
              inst.invoke_signed_copy_two_v1 runtime p.instruction infos.to_slice (terminalSettlementSeeds poolBytes p)
                    0#usize 2#usize =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (v, d), runtimeOut) ∧
                AspisX2.vault.validate_exact_withdrawal_delta_v1 tokenAccounts p v.copied_data.deref
                    d.copied_data.deref =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.settle_withdrawal_calls_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
copied_delta_physical : ∀ (executeAndCopy : AspisX2.SignedCopyTwoSemantics) (postData : AspisX2.InvocationPostData),
  AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      AspisContracts.SdkTypeModels.poolPubkeyEq →
        ∀ (tokens : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
          (infos : Aeneas.Std.Array AspisX2.solana_account_info.AccountInfo 5#usize)
          (back :
            Aeneas.Std.core.result.Result (Aeneas.Std.Array AspisX2.solana_account_info.AccountInfo 5#usize)
                AspisX2.solana_program_error.ProgramError →
              Unit)
          (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
          (v d : AspisX2.account_write.AccountCopyV1) (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1),
          AspisX2.vault.exact_withdrawal_transfer_account_infos_v1 tokens =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok infos, back) →
            executeAndCopy p.instruction infos.to_slice seeds 0#usize 2#usize =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (v, d)) →
              AspisX2.vault.validate_exact_withdrawal_delta_v1 tokens p v.copied_data.deref d.copied_data.deref =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                AspisPayout.DeltaOk (payoutPlan p) (worldOfData (postData p.instruction infos.to_slice seeds))
'AspisRefine.Pool.copied_delta_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
terminal_handler_final_step : AspisContracts.SdkTypeModels.poolPubkeyEq →
  AspisContracts.SdkTypeModels.poolPubkeyBytes →
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd →
      AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
        AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
          AspisContracts.SdkInstructionBuilders.poolAccountMeta →
            ∀ (before : AspisX2.PhysicalAccountState),
              (AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref) →
                ∀ (fallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
                  (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
                  (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1)
                  (createExecute : AspisX2.SignedCopyOneSemantics) (createPost : AspisX2.SignedInvocationPostState),
                  AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute →
                    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost →
                      ∀
                        (unsignedPost :
                          AspisX2.solana_instruction.Instruction →
                            Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
                              AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState),
                        AspisContracts.SdkInstructionBuilders.createWithSeedWritable →
                          AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable →
                            AspisContracts.SdkInstructionBuilders.assignWithSeedWritable →
                              AspisContracts.SdkInstructionBuilders.transferWritable →
                                AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost →
                                  AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost →
                                    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost →
                                      ∀ (VerifierAccepts : VerifierAcceptance) (response : AspisX2.InvocationSemantics),
                                        AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
                                            (verifierInvocation VerifierAccepts response) →
                                          ∀ (verifierPost : AspisX2.InvocationPostState),
                                            AspisContracts.RuntimeCpi.poolInvokeFrame
                                                (verifierInvocation VerifierAccepts response) verifierPost →
                                              ∀ (execute : AspisX2.SignedCopyTwoSemantics)
                                                (settlementPost : AspisX2.SignedInvocationPostState),
                                                AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
                                                    execute →
                                                  (∀ (state : AspisX2.PhysicalAccountState),
                                                      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
                                                        (physicalPostData settlementPost state)) →
                                                    AspisContracts.RuntimeCpi.poolFrame execute settlementPost →
                                                      ∀ (writePost : AspisX2.WriteDataPostState),
                                                        AspisContracts.AccountWriteBoundary.poolWriteData writePost →
                                                          ∀ (program : solana_pubkey.Pubkey)
                                                            (accounts :
                                                              Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
                                                            (data : Aeneas.Std.Slice Aeneas.Std.U8)
                                                            (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
                                                            (runtime runtimeOut :
                                                              AspisX2.processor.SolanaPoolCpiRuntimeV1)
                                                            (hostOut :
                                                              AspisX2.pair_forest.SolanaPairForestTerminalHostV1),
                                                            (∀ (inputs : AspisX2.pair_forest.TerminalInputsV1)
                                                                (master : AspisX2.solana_account_info.AccountInfo)
                                                                (vh : AspisX2.vault.VaultBumpHintsV1),
                                                                AspisX2.pair_forest.load_terminal_inputs_v1 program
                                                                      accounts data =
                                                                    Aeneas.Std.Result.ok
                                                                      (Aeneas.Std.core.result.Result.Ok inputs) →
                                                                  accounts.index_usize 0#usize =
                                                                      Aeneas.Std.Result.ok master →
                                                                    inputs.hints.vault = Aeneas.Std.Result.ok vh →
                                                                      DirectoryPolicyAt sharedIdentity
                                                                        (fun key =>
                                                                          (masterDirectory
                                                                              (fun key =>
                                                                                (before key).copied_data.deref)
                                                                              fallback key).identity)
                                                                        sharedHints (fun x => vh) master.key) →
                                                              AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
                                                                    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                    AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
                                                                    program accounts data slot rent runtime () =
                                                                  Aeneas.Std.Result.ok
                                                                    (Aeneas.Std.core.result.Result.Ok (), runtimeOut,
                                                                      hostOut) →
                                                                ∃ inputs master,
                                                                  AspisX2.pair_forest.load_terminal_inputs_v1 program
                                                                        accounts data =
                                                                      Aeneas.Std.Result.ok
                                                                        (Aeneas.Std.core.result.Result.Ok inputs) ∧
                                                                    accounts.index_usize 0#usize =
                                                                        Aeneas.Std.Result.ok master ∧
                                                                      ∀
                                                                        (pub :
                                                                          AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1),
                                                                        inputs.request.public =
                                                                            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal
                                                                              pub →
                                                                          ∃ p vh layout ready created rt1 rt2 verified
                                                                            image markerAccount payer system markerSeeds
                                                                            planned afterMarker b selected vm vi sent
                                                                            returned common statement infos seeds v d la
                                                                            pa pw le settleTokens back poolBytes,
                                                                            AspisX2.pair_forest.prepare_terminal_marker_v1
                                                                                  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                  program accounts inputs rent runtime =
                                                                                Aeneas.Std.Result.ok
                                                                                  (Aeneas.Std.core.result.Result.Ok
                                                                                      (layout, ready, some p, created),
                                                                                    rt1) ∧
                                                                              inputs.hints.vault =
                                                                                  Aeneas.Std.Result.ok vh ∧
                                                                                AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1
                                                                                      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                      runtime program master markerSeeds
                                                                                      markerAccount payer system planned
                                                                                      rent =
                                                                                    Aeneas.Std.Result.ok
                                                                                      (Aeneas.Std.core.result.Result.Ok
                                                                                          (ready, created),
                                                                                        rt1) ∧
                                                                                  markerSeeds =
                                                                                      terminalMarkerSeeds inputs ∧
                                                                                    accounts.index_usize
                                                                                          layout.payer_index =
                                                                                        Aeneas.Std.Result.ok payer ∧
                                                                                      accounts.index_usize
                                                                                            layout.system_program_index =
                                                                                          Aeneas.Std.Result.ok system ∧
                                                                                        MarkerStage createExecute
                                                                                            createPost unsignedPost
                                                                                            program master markerAccount
                                                                                            payer system markerSeeds
                                                                                            created before afterMarker ∧
                                                                                          payoutEncode inputs.request
                                                                                                (requestPayout
                                                                                                  inputs.request) =
                                                                                              some b ∧
                                                                                            payoutDecode b =
                                                                                                some
                                                                                                  (requestPayout
                                                                                                    inputs.request) ∧
                                                                                              ↑sent.slice = ↑b ∧
                                                                                                VerifierAccepts
                                                                                                    {
                                                                                                      program_id :=
                                                                                                        selected,
                                                                                                      accounts := vm,
                                                                                                      data := sent }
                                                                                                    vi
                                                                                                    (some
                                                                                                      (selected,
                                                                                                        returned)) ∧
                                                                                                  verifierPost
                                                                                                        {
                                                                                                          program_id :=
                                                                                                            selected,
                                                                                                          accounts :=
                                                                                                            vm,
                                                                                                          data := sent }
                                                                                                        vi afterMarker =
                                                                                                      afterMarker ∧
                                                                                                    terminalStatement
                                                                                                          common
                                                                                                          inputs.request.public =
                                                                                                        Aeneas.Std.Result.ok
                                                                                                          statement ∧
                                                                                                      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
                                                                                                            statement
                                                                                                            verified.authenticated.value =
                                                                                                          Aeneas.Std.Result.ok
                                                                                                            (Aeneas.Std.core.result.Result.Ok
                                                                                                              ()) ∧
                                                                                                        AspisX2.pair_forest.verify_terminal_v1
                                                                                                              AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
                                                                                                              program
                                                                                                              accounts
                                                                                                              inputs
                                                                                                              layout
                                                                                                              slot () =
                                                                                                            Aeneas.Std.Result.ok
                                                                                                              (Aeneas.Std.core.result.Result.Ok
                                                                                                                  verified,
                                                                                                                ()) ∧
                                                                                                          AspisX2.pair_forest.settle_terminal_withdrawal_v1
                                                                                                                AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                                                rt1
                                                                                                                accounts
                                                                                                                master
                                                                                                                layout.token_start
                                                                                                                (some
                                                                                                                  p) =
                                                                                                              Aeneas.Std.Result.ok
                                                                                                                (Aeneas.Std.core.result.Result.Ok
                                                                                                                    (),
                                                                                                                  rt2) ∧
                                                                                                            Aeneas.Std.core.slice.index.Slice.index
                                                                                                                  (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice
                                                                                                                    AspisX2.solana_account_info.AccountInfo)
                                                                                                                  accounts
                                                                                                                  {
                                                                                                                    start :=
                                                                                                                      layout.token_start,
                                                                                                                    «end» :=
                                                                                                                      layout.token_start.wrapping_add
                                                                                                                        5#usize } =
                                                                                                                Aeneas.Std.Result.ok
                                                                                                                  settleTokens ∧
                                                                                                              AspisX2.vault.exact_withdrawal_transfer_account_infos_v1
                                                                                                                    settleTokens =
                                                                                                                  Aeneas.Std.Result.ok
                                                                                                                    (Aeneas.Std.core.result.Result.Ok
                                                                                                                        infos,
                                                                                                                      back) ∧
                                                                                                                solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
                                                                                                                      master.key =
                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                      poolBytes ∧
                                                                                                                  seeds =
                                                                                                                      terminalSettlementSeeds
                                                                                                                        poolBytes
                                                                                                                        p ∧
                                                                                                                    execute
                                                                                                                          p.instruction
                                                                                                                          infos.to_slice
                                                                                                                          seeds
                                                                                                                          0#usize
                                                                                                                          2#usize =
                                                                                                                        Aeneas.Std.Result.ok
                                                                                                                          (Aeneas.Std.core.result.Result.Ok
                                                                                                                            (v,
                                                                                                                              d)) ∧
                                                                                                                      AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
                                                                                                                            ready =
                                                                                                                          Aeneas.Std.Result.ok
                                                                                                                            image ∧
                                                                                                                        AspisX2.pair_forest.write_terminal_accounts_v1
                                                                                                                              accounts
                                                                                                                              layout
                                                                                                                              inputs.lane
                                                                                                                              verified
                                                                                                                              image
                                                                                                                              created =
                                                                                                                            Aeneas.Std.Result.ok
                                                                                                                              (Aeneas.Std.core.result.Result.Ok
                                                                                                                                ()) ∧
                                                                                                                          accounts.index_usize
                                                                                                                                2#usize =
                                                                                                                              Aeneas.Std.Result.ok
                                                                                                                                la ∧
                                                                                                                            (∃
                                                                                                                                pi
                                                                                                                                pe,
                                                                                                                                accounts.index_usize
                                                                                                                                      pi =
                                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                                      pa ∧
                                                                                                                                  (↑pi =
                                                                                                                                        3 ∨
                                                                                                                                      ↑pi =
                                                                                                                                        4) ∧
                                                                                                                                    AspisX2.pair_forest.terminal_page_write_v1
                                                                                                                                        layout.page
                                                                                                                                        la.key
                                                                                                                                        inputs.lane.tree.root
                                                                                                                                        verified.authenticated.value.verified_afterstate =
                                                                                                                                      Aeneas.Std.Result.ok
                                                                                                                                        (pi,
                                                                                                                                          pw,
                                                                                                                                          pe)) ∧
                                                                                                                              AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES =
                                                                                                                                  Aeneas.Std.Result.ok
                                                                                                                                    le ∧
                                                                                                                                AspisX2.account_write.write_account_data_v1
                                                                                                                                      la
                                                                                                                                      0#usize
                                                                                                                                      le
                                                                                                                                      verified.next_lane_image.to_slice =
                                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                                      (Aeneas.Std.core.result.Result.Ok
                                                                                                                                        ()) ∧
                                                                                                                                  AspisX2.pair_forest.write_root_page_v1
                                                                                                                                        pa
                                                                                                                                        pw =
                                                                                                                                      Aeneas.Std.Result.ok
                                                                                                                                        (Aeneas.Std.core.result.Result.Ok
                                                                                                                                          ()) ∧
                                                                                                                                    AspisX2.account_write.write_account_data_v1
                                                                                                                                          markerAccount
                                                                                                                                          0#usize
                                                                                                                                          AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                                                                                                                                          image.to_slice =
                                                                                                                                        Aeneas.Std.Result.ok
                                                                                                                                          (Aeneas.Std.core.result.Result.Ok
                                                                                                                                            ()) ∧
                                                                                                                                      accounts.index_usize
                                                                                                                                            layout.marker_index =
                                                                                                                                          Aeneas.Std.Result.ok
                                                                                                                                            markerAccount ∧
                                                                                                                                        have
                                                                                                                                          preCpi :=
                                                                                                                                          verifierPost
                                                                                                                                            {
                                                                                                                                              program_id :=
                                                                                                                                                selected,
                                                                                                                                              accounts :=
                                                                                                                                                vm,
                                                                                                                                              data :=
                                                                                                                                                sent }
                                                                                                                                            vi
                                                                                                                                            afterMarker;
                                                                                                                                        have
                                                                                                                                          afterSettlement :=
                                                                                                                                          settlementPost
                                                                                                                                            p.instruction
                                                                                                                                            infos.to_slice
                                                                                                                                            seeds
                                                                                                                                            preCpi;
                                                                                                                                        have
                                                                                                                                          final :=
                                                                                                                                          terminalWritePost
                                                                                                                                            writePost
                                                                                                                                            la
                                                                                                                                            pa
                                                                                                                                            markerAccount
                                                                                                                                            le
                                                                                                                                            verified
                                                                                                                                            image
                                                                                                                                            pw
                                                                                                                                            afterSettlement;
                                                                                                                                        preCpi
                                                                                                                                              p.vault =
                                                                                                                                            before
                                                                                                                                              p.vault ∧
                                                                                                                                          preCpi
                                                                                                                                                p.destination =
                                                                                                                                              before
                                                                                                                                                p.destination ∧
                                                                                                                                            (∀
                                                                                                                                                (n :
                                                                                                                                                  Aeneas.Std.Usize),
                                                                                                                                                created =
                                                                                                                                                    some
                                                                                                                                                      n →
                                                                                                                                                  ↑n =
                                                                                                                                                    (↑(afterSettlement
                                                                                                                                                              markerAccount.key).copied_data.deref).length) ∧
                                                                                                                                              (∀
                                                                                                                                                  (key :
                                                                                                                                                    solana_pubkey.Pubkey),
                                                                                                                                                  key ≠
                                                                                                                                                      la.key →
                                                                                                                                                    key ≠
                                                                                                                                                        pa.key →
                                                                                                                                                      key ≠
                                                                                                                                                          markerAccount.key →
                                                                                                                                                        final
                                                                                                                                                            key =
                                                                                                                                                          afterSettlement
                                                                                                                                                            key) ∧
                                                                                                                                                AspisPayout.step
                                                                                                                                                    (fixedPoolIds
                                                                                                                                                      program
                                                                                                                                                      sharedIdentity
                                                                                                                                                      sharedHints)
                                                                                                                                                    (terminalWithdrawalRequest
                                                                                                                                                      master.key
                                                                                                                                                      pub)
                                                                                                                                                    (payoutPlan
                                                                                                                                                        p).keys
                                                                                                                                                    (physicalWorld
                                                                                                                                                      before)
                                                                                                                                                    (fun
                                                                                                                                                        x =>
                                                                                                                                                      physicalWorld
                                                                                                                                                        final)
                                                                                                                                                    id =
                                                                                                                                                  some
                                                                                                                                                    (physicalWorld
                                                                                                                                                      final)
'AspisRefine.Pool.terminal_handler_final_step' depends on axioms: [propext,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
terminal_process_final_step : AspisContracts.SdkTypeModels.poolPubkeyEq →
  AspisContracts.SdkTypeModels.poolPubkeyBytes →
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd →
      AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
        AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
          AspisContracts.SdkInstructionBuilders.poolAccountMeta →
            ∀ (before : AspisX2.PhysicalAccountState),
              (AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref) →
                ∀ (fallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
                  (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
                  (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1)
                  (createExecute : AspisX2.SignedCopyOneSemantics) (createPost : AspisX2.SignedInvocationPostState),
                  AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute →
                    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost →
                      ∀
                        (unsignedPost :
                          AspisX2.solana_instruction.Instruction →
                            Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
                              AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState),
                        AspisContracts.SdkInstructionBuilders.createWithSeedWritable →
                          AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable →
                            AspisContracts.SdkInstructionBuilders.assignWithSeedWritable →
                              AspisContracts.SdkInstructionBuilders.transferWritable →
                                AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost →
                                  AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost →
                                    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost →
                                      ∀ (VerifierAccepts : VerifierAcceptance) (response : AspisX2.InvocationSemantics),
                                        AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
                                            (verifierInvocation VerifierAccepts response) →
                                          ∀ (verifierPost : AspisX2.InvocationPostState),
                                            AspisContracts.RuntimeCpi.poolInvokeFrame
                                                (verifierInvocation VerifierAccepts response) verifierPost →
                                              ∀ (execute : AspisX2.SignedCopyTwoSemantics)
                                                (settlementPost : AspisX2.SignedInvocationPostState),
                                                AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
                                                    execute →
                                                  (∀ (state : AspisX2.PhysicalAccountState),
                                                      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
                                                        (physicalPostData settlementPost state)) →
                                                    AspisContracts.RuntimeCpi.poolFrame execute settlementPost →
                                                      ∀ (writePost : AspisX2.WriteDataPostState),
                                                        AspisContracts.AccountWriteBoundary.poolWriteData writePost →
                                                          ∀ (program : solana_pubkey.Pubkey)
                                                            (accounts :
                                                              Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
                                                            (data : Aeneas.Std.Slice Aeneas.Std.U8)
                                                            (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
                                                            (runtime runtimeOut :
                                                              AspisX2.processor.SolanaPoolCpiRuntimeV1),
                                                            (∀ (inputs : AspisX2.pair_forest.TerminalInputsV1)
                                                                (master : AspisX2.solana_account_info.AccountInfo)
                                                                (vh : AspisX2.vault.VaultBumpHintsV1),
                                                                AspisX2.pair_forest.load_terminal_inputs_v1 program
                                                                      accounts data =
                                                                    Aeneas.Std.Result.ok
                                                                      (Aeneas.Std.core.result.Result.Ok inputs) →
                                                                  accounts.index_usize 0#usize =
                                                                      Aeneas.Std.Result.ok master →
                                                                    inputs.hints.vault = Aeneas.Std.Result.ok vh →
                                                                      DirectoryPolicyAt sharedIdentity
                                                                        (fun key =>
                                                                          (masterDirectory
                                                                              (fun key =>
                                                                                (before key).copied_data.deref)
                                                                              fallback key).identity)
                                                                        sharedHints (fun x => vh) master.key) →
                                                              AspisX2.pair_forest.process_pair_forest_terminal_v1
                                                                    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                    program accounts data slot rent runtime =
                                                                  Aeneas.Std.Result.ok
                                                                    (Aeneas.Std.core.result.Result.Ok (), runtimeOut) →
                                                                ∃ inputs master,
                                                                  AspisX2.pair_forest.load_terminal_inputs_v1 program
                                                                        accounts data =
                                                                      Aeneas.Std.Result.ok
                                                                        (Aeneas.Std.core.result.Result.Ok inputs) ∧
                                                                    accounts.index_usize 0#usize =
                                                                        Aeneas.Std.Result.ok master ∧
                                                                      ∀
                                                                        (pub :
                                                                          AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1),
                                                                        inputs.request.public =
                                                                            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal
                                                                              pub →
                                                                          ∃ p vh layout ready created rt1 rt2 verified
                                                                            image markerAccount payer system markerSeeds
                                                                            planned afterMarker b selected vm vi sent
                                                                            returned common statement infos seeds v d la
                                                                            pa pw le settleTokens back poolBytes,
                                                                            AspisX2.pair_forest.prepare_terminal_marker_v1
                                                                                  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                  program accounts inputs rent runtime =
                                                                                Aeneas.Std.Result.ok
                                                                                  (Aeneas.Std.core.result.Result.Ok
                                                                                      (layout, ready, some p, created),
                                                                                    rt1) ∧
                                                                              inputs.hints.vault =
                                                                                  Aeneas.Std.Result.ok vh ∧
                                                                                AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1
                                                                                      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                      runtime program master markerSeeds
                                                                                      markerAccount payer system planned
                                                                                      rent =
                                                                                    Aeneas.Std.Result.ok
                                                                                      (Aeneas.Std.core.result.Result.Ok
                                                                                          (ready, created),
                                                                                        rt1) ∧
                                                                                  markerSeeds =
                                                                                      terminalMarkerSeeds inputs ∧
                                                                                    accounts.index_usize
                                                                                          layout.payer_index =
                                                                                        Aeneas.Std.Result.ok payer ∧
                                                                                      accounts.index_usize
                                                                                            layout.system_program_index =
                                                                                          Aeneas.Std.Result.ok system ∧
                                                                                        MarkerStage createExecute
                                                                                            createPost unsignedPost
                                                                                            program master markerAccount
                                                                                            payer system markerSeeds
                                                                                            created before afterMarker ∧
                                                                                          payoutEncode inputs.request
                                                                                                (requestPayout
                                                                                                  inputs.request) =
                                                                                              some b ∧
                                                                                            payoutDecode b =
                                                                                                some
                                                                                                  (requestPayout
                                                                                                    inputs.request) ∧
                                                                                              ↑sent.slice = ↑b ∧
                                                                                                VerifierAccepts
                                                                                                    {
                                                                                                      program_id :=
                                                                                                        selected,
                                                                                                      accounts := vm,
                                                                                                      data := sent }
                                                                                                    vi
                                                                                                    (some
                                                                                                      (selected,
                                                                                                        returned)) ∧
                                                                                                  verifierPost
                                                                                                        {
                                                                                                          program_id :=
                                                                                                            selected,
                                                                                                          accounts :=
                                                                                                            vm,
                                                                                                          data := sent }
                                                                                                        vi afterMarker =
                                                                                                      afterMarker ∧
                                                                                                    terminalStatement
                                                                                                          common
                                                                                                          inputs.request.public =
                                                                                                        Aeneas.Std.Result.ok
                                                                                                          statement ∧
                                                                                                      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
                                                                                                            statement
                                                                                                            verified.authenticated.value =
                                                                                                          Aeneas.Std.Result.ok
                                                                                                            (Aeneas.Std.core.result.Result.Ok
                                                                                                              ()) ∧
                                                                                                        AspisX2.pair_forest.verify_terminal_v1
                                                                                                              AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
                                                                                                              program
                                                                                                              accounts
                                                                                                              inputs
                                                                                                              layout
                                                                                                              slot () =
                                                                                                            Aeneas.Std.Result.ok
                                                                                                              (Aeneas.Std.core.result.Result.Ok
                                                                                                                  verified,
                                                                                                                ()) ∧
                                                                                                          AspisX2.pair_forest.settle_terminal_withdrawal_v1
                                                                                                                AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                                                                                rt1
                                                                                                                accounts
                                                                                                                master
                                                                                                                layout.token_start
                                                                                                                (some
                                                                                                                  p) =
                                                                                                              Aeneas.Std.Result.ok
                                                                                                                (Aeneas.Std.core.result.Result.Ok
                                                                                                                    (),
                                                                                                                  rt2) ∧
                                                                                                            Aeneas.Std.core.slice.index.Slice.index
                                                                                                                  (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice
                                                                                                                    AspisX2.solana_account_info.AccountInfo)
                                                                                                                  accounts
                                                                                                                  {
                                                                                                                    start :=
                                                                                                                      layout.token_start,
                                                                                                                    «end» :=
                                                                                                                      layout.token_start.wrapping_add
                                                                                                                        5#usize } =
                                                                                                                Aeneas.Std.Result.ok
                                                                                                                  settleTokens ∧
                                                                                                              AspisX2.vault.exact_withdrawal_transfer_account_infos_v1
                                                                                                                    settleTokens =
                                                                                                                  Aeneas.Std.Result.ok
                                                                                                                    (Aeneas.Std.core.result.Result.Ok
                                                                                                                        infos,
                                                                                                                      back) ∧
                                                                                                                solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
                                                                                                                      master.key =
                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                      poolBytes ∧
                                                                                                                  seeds =
                                                                                                                      terminalSettlementSeeds
                                                                                                                        poolBytes
                                                                                                                        p ∧
                                                                                                                    execute
                                                                                                                          p.instruction
                                                                                                                          infos.to_slice
                                                                                                                          seeds
                                                                                                                          0#usize
                                                                                                                          2#usize =
                                                                                                                        Aeneas.Std.Result.ok
                                                                                                                          (Aeneas.Std.core.result.Result.Ok
                                                                                                                            (v,
                                                                                                                              d)) ∧
                                                                                                                      AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
                                                                                                                            ready =
                                                                                                                          Aeneas.Std.Result.ok
                                                                                                                            image ∧
                                                                                                                        AspisX2.pair_forest.write_terminal_accounts_v1
                                                                                                                              accounts
                                                                                                                              layout
                                                                                                                              inputs.lane
                                                                                                                              verified
                                                                                                                              image
                                                                                                                              created =
                                                                                                                            Aeneas.Std.Result.ok
                                                                                                                              (Aeneas.Std.core.result.Result.Ok
                                                                                                                                ()) ∧
                                                                                                                          accounts.index_usize
                                                                                                                                2#usize =
                                                                                                                              Aeneas.Std.Result.ok
                                                                                                                                la ∧
                                                                                                                            (∃
                                                                                                                                pi
                                                                                                                                pe,
                                                                                                                                accounts.index_usize
                                                                                                                                      pi =
                                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                                      pa ∧
                                                                                                                                  (↑pi =
                                                                                                                                        3 ∨
                                                                                                                                      ↑pi =
                                                                                                                                        4) ∧
                                                                                                                                    AspisX2.pair_forest.terminal_page_write_v1
                                                                                                                                        layout.page
                                                                                                                                        la.key
                                                                                                                                        inputs.lane.tree.root
                                                                                                                                        verified.authenticated.value.verified_afterstate =
                                                                                                                                      Aeneas.Std.Result.ok
                                                                                                                                        (pi,
                                                                                                                                          pw,
                                                                                                                                          pe)) ∧
                                                                                                                              AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES =
                                                                                                                                  Aeneas.Std.Result.ok
                                                                                                                                    le ∧
                                                                                                                                AspisX2.account_write.write_account_data_v1
                                                                                                                                      la
                                                                                                                                      0#usize
                                                                                                                                      le
                                                                                                                                      verified.next_lane_image.to_slice =
                                                                                                                                    Aeneas.Std.Result.ok
                                                                                                                                      (Aeneas.Std.core.result.Result.Ok
                                                                                                                                        ()) ∧
                                                                                                                                  AspisX2.pair_forest.write_root_page_v1
                                                                                                                                        pa
                                                                                                                                        pw =
                                                                                                                                      Aeneas.Std.Result.ok
                                                                                                                                        (Aeneas.Std.core.result.Result.Ok
                                                                                                                                          ()) ∧
                                                                                                                                    AspisX2.account_write.write_account_data_v1
                                                                                                                                          markerAccount
                                                                                                                                          0#usize
                                                                                                                                          AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                                                                                                                                          image.to_slice =
                                                                                                                                        Aeneas.Std.Result.ok
                                                                                                                                          (Aeneas.Std.core.result.Result.Ok
                                                                                                                                            ()) ∧
                                                                                                                                      accounts.index_usize
                                                                                                                                            layout.marker_index =
                                                                                                                                          Aeneas.Std.Result.ok
                                                                                                                                            markerAccount ∧
                                                                                                                                        have
                                                                                                                                          preCpi :=
                                                                                                                                          verifierPost
                                                                                                                                            {
                                                                                                                                              program_id :=
                                                                                                                                                selected,
                                                                                                                                              accounts :=
                                                                                                                                                vm,
                                                                                                                                              data :=
                                                                                                                                                sent }
                                                                                                                                            vi
                                                                                                                                            afterMarker;
                                                                                                                                        have
                                                                                                                                          afterSettlement :=
                                                                                                                                          settlementPost
                                                                                                                                            p.instruction
                                                                                                                                            infos.to_slice
                                                                                                                                            seeds
                                                                                                                                            preCpi;
                                                                                                                                        have
                                                                                                                                          final :=
                                                                                                                                          terminalWritePost
                                                                                                                                            writePost
                                                                                                                                            la
                                                                                                                                            pa
                                                                                                                                            markerAccount
                                                                                                                                            le
                                                                                                                                            verified
                                                                                                                                            image
                                                                                                                                            pw
                                                                                                                                            afterSettlement;
                                                                                                                                        preCpi
                                                                                                                                              p.vault =
                                                                                                                                            before
                                                                                                                                              p.vault ∧
                                                                                                                                          preCpi
                                                                                                                                                p.destination =
                                                                                                                                              before
                                                                                                                                                p.destination ∧
                                                                                                                                            (∀
                                                                                                                                                (n :
                                                                                                                                                  Aeneas.Std.Usize),
                                                                                                                                                created =
                                                                                                                                                    some
                                                                                                                                                      n →
                                                                                                                                                  ↑n =
                                                                                                                                                    (↑(afterSettlement
                                                                                                                                                              markerAccount.key).copied_data.deref).length) ∧
                                                                                                                                              (∀
                                                                                                                                                  (key :
                                                                                                                                                    solana_pubkey.Pubkey),
                                                                                                                                                  key ≠
                                                                                                                                                      la.key →
                                                                                                                                                    key ≠
                                                                                                                                                        pa.key →
                                                                                                                                                      key ≠
                                                                                                                                                          markerAccount.key →
                                                                                                                                                        final
                                                                                                                                                            key =
                                                                                                                                                          afterSettlement
                                                                                                                                                            key) ∧
                                                                                                                                                AspisPayout.step
                                                                                                                                                    (fixedPoolIds
                                                                                                                                                      program
                                                                                                                                                      sharedIdentity
                                                                                                                                                      sharedHints)
                                                                                                                                                    (terminalWithdrawalRequest
                                                                                                                                                      master.key
                                                                                                                                                      pub)
                                                                                                                                                    (payoutPlan
                                                                                                                                                        p).keys
                                                                                                                                                    (physicalWorld
                                                                                                                                                      before)
                                                                                                                                                    (fun
                                                                                                                                                        x =>
                                                                                                                                                      physicalWorld
                                                                                                                                                        final)
                                                                                                                                                    id =
                                                                                                                                                  some
                                                                                                                                                    (physicalWorld
                                                                                                                                                      final)
'AspisRefine.Pool.terminal_process_final_step' depends on axioms: [propext,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]

```

### `AspisSemanticPublicFinding`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicFinding.lean:17:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  1456 ≤ a ≤ 1524
where
 a := ↑bytes.length
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicFinding.lean:50:50: error: Insufficient number of fields for `⟨...⟩` constructor: Constructor `AspisR1.SemanticPublicWire.Common.mk` has 11 explicit field, but only 8 were provided
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicFinding.lean:51:78: error: unsolved goals
wire : SemanticPublicWire.Wire :=
  SemanticPublicWire.Wire.transfer
    { anchor := 0, nullifier := 0, assetId := 0, change := 0, nextPairIndex := 0, snapshotFrontier := 0, nextRoot := 0,
      nextFrontier := 0, pool := sorry, deploymentDomain := sorry, destination := sorry }
    0
⊢ sorry () = none ∧
    PublicOptionShape.bindingLengths
      { variant := R0P.Variant.privateTransfer, anchor := 0, nullifier := 0, assetId := 0, recipient := some 0,
        change := 0, withdrawalAmount := none, nextPairIndex := 0, snapshotFrontier := 0, nextRoot := 0,
        nextFrontier := 0, pool := ↑(sorry ()), deploymentDomain := ↑(sorry ()), destination := (sorry ()).unattach }
'AspisRefine.Semantic.public_binding_mismatch_satisfiable' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'AspisRefine.Semantic.public_oversized_rejected' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Semantic.public_binding_suffix_rejected' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'AspisRefine.Semantic.canonical_public_binding_mismatch' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]

```

### `AspisSemanticPublicEquation`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:12:12: error: Fields missing: `pool`, `deploymentDomain`, `destination`

Hint: Add missing fields:

  ̲ ̲ ̲ ̲ ̲p̲o̲o̲l̲ ̲:̲=̲ ̲_̲
  ̲ ̲ ̲ ̲ ̲d̲e̲p̲l̲o̲y̲m̲e̲n̲t̲D̲o̲m̲a̲i̲n̲ ̲:̲=̲ ̲_̲
  ̲ ̲ ̲ ̲ ̲d̲e̲s̲t̲i̲n̲a̲t̲i̲o̲n̲ ̲:̲=̲ ̲_̲
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:70:2: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:40:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:45:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:50:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:55:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:59:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:68:35: warning: This simp argument is unused:
  absDigest

Hint: Omit it from the simp argument list.
  [apply] simp only [SemanticPublicWire.encode, transferWire, SemanticPublicWire.header, SemanticPublicWire.afterBytes,
    PublicFieldBlockCodec.encodeDigest, List.append_assoc]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:67:40: warning: declaration uses `sorry`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:75:14: error: Fields missing: `pool`, `deploymentDomain`, `destination`

Hint: Add missing fields:

  ̲ ̲ ̲ ̲ ̲p̲o̲o̲l̲ ̲:̲=̲ ̲_̲
  ̲ ̲ ̲ ̲ ̲d̲e̲p̲l̲o̲y̲m̲e̲n̲t̲D̲o̲m̲a̲i̲n̲ ̲:̲=̲ ̲_̲
  ̲ ̲ ̲ ̲ ̲d̲e̲s̲t̲i̲n̲a̲t̲i̲o̲n̲ ̲:̲=̲ ̲_̲
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:132:2: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:103:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:108:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:113:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:117:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:121:47: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:130:35: warning: This simp argument is unused:
  absDigest

Hint: Omit it from the simp argument list.
  [apply] simp only [SemanticPublicWire.encode, withdrawalWire, SemanticPublicWire.header,
    SemanticPublicWire.afterBytes, PublicFieldBlockCodec.encodeDigest, List.append_assoc]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/src/AspisSemanticPublicEquation.lean:129:40: warning: declaration uses `sorry`
'AspisRefine.Semantic.transferByteList_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.withdrawalByteList_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.public_transfer_model_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Semantic.public_withdrawal_model_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]

```

The Pool terminal source print matches its 59-name baseline, but `AspisP1AccRound12PoolAudit` (compiler exit 0) prints the same theorem with packaged `AspisX2.` qualification. That strict comparison fails and the audit branch stops. The source print's namespace context must not be mistaken for a passed complete axiom gate. The exact removed/added sets and name-map-only diagnostic are retained in `axiom-name-differences.json`; no comparison predicate was relaxed. The only terminal theorem dependant is this stopped audit.

The rejected audit's generated object was retained under `W/p0/rebuild-x20/quarantine/axiom-name-failed/`, not left in the candidate object root ([quarantine receipt](rebuild-x20/quarantined-objects.json)). The [new object manifest](rebuild-x20/new-object-manifest.json) contains the 461 successful objects.

The complete missing-source list and every blocking dependency appear in the JSON and the per-module table below. The lead's [external name map](rebuild-x20/lead-name-map.tsv) maps raw `Slice.Insts.CoreCmpPartialEqArray.eq` to `AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq` (Verifier), and the Pool counterpart to `AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq`, trust row `CoreArraySliceOps (HM-D)`. The compiler's former `Aeneas.Std.Slice...` lookup does not resolve in the packaged environment. This is recorded for lead reconciliation.

## Theorem and axiom gate

No new theorem or hypothesis was introduced and no assumption was discharged. Existing mathematical, local-helper and conditional-refinement statements retain their scope. Full source statements, surrounding variables/hypotheses and proofs for the requested tops are preserved with original line numbers in [top-statements-and-proofs.txt](rebuild-x20/top-statements-and-proofs.txt). Their prior records explain the hypotheses and limitations; this rebuild claims only the recorded elaboration results.

| Requested top | Pre-switchover axiom record | Replay gate |
|---|---|---|
| `AspisRefine.Stage2.rust_failure_bound_oca_six_ctx` | [P3-JOIN-R18-STATEMENTS.txt](P3-JOIN-R18-STATEMENTS.txt) (27 axioms) | NOT ESTABLISHED: blocked |
| `AspisRefine.Stage2.deployed_acceptance_oca_six` | [P3-JOIN-R18-STATEMENTS.txt](P3-JOIN-R18-STATEMENTS.txt) (30 axioms) | NOT ESTABLISHED: blocked |
| `AspisRefine.Join.hfirst_oca_proved` | [P0-ABS-R7-DRAFTS.json](P0-ABS-R7-DRAFTS.json) (13 axioms) | NOT ESTABLISHED: blocked |
| `AspisRefine.Pool.terminal_process_final_step` | [P1-ACC-ROUND12-AXIOMS.json](P1-ACC-ROUND12-AXIOMS.json) (59 axioms) | MISMATCH in audit; source print MATCH |
| `AspisR33.FailureBoundModel.failure_bound40P_model` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.FailureBoundModel.failure_le_per_query_model` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.effectiveProof_eq` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.claims_canonical` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.run_agreement` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.execution_agreement` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.verifier_effective` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.derived_canonical` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.finalPart_iff` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.verify_iff` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.typed_row33` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.decision_eq` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.run_effective` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.old_accepts_new` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.new_accepts_old` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |
| `AspisR33.Correspondence.prover_accepted_iff` | [P0-ENV.md](P0-ENV.md) (3 axioms) | NOT ESTABLISHED: blocked |

[Axiom baselines](rebuild-x20/axioms-baselines.json) retain exact sets; emitted externals are not silently renamed during comparison. [Printed axioms](rebuild-x20/printed-axioms.json) retain all successful-module outputs, and [trust-row mappings](rebuild-x20/printed-external-trust-rows.json) map their printed externals to X19's map. An empty row match remains unresolved; it is not a new accepted trust assumption. The short printed `choice` is the standard `Classical.choice` opened by its source, and is not classified as an emitted external. Blocked tops have no new axiom audit and no equality claim is made for them.

The verifier tops remain conditional on the named semantic/context premises and library contracts in their full statements. `hfirst_oca_proved` is the first-fold endpoint family under four contracts. The Pool terminal theorem retains the SDK/runtime contract hypotheses, DirectoryPolicyAt, variable VerifierAccepts/response and successful-handler antecedent; it does not establish the concrete cross-program verifier join. R33 failure bounds are model statements with their prover/query and experiment premises, not a deployed security result.

## Per-module receipts

Each compile ran through `FV_CAP_G=8 bash W/fv_slot.sh <unique-attempt> 600 <lean...>` with `lean -j1 -M7000 -DElab.async=false`, one capped scope at a time, no lake. The [fv_slot recipe](rebuild-x20/fv_slot.sh.txt) is retained as collected; per-attempt receipt `limits.txt` specifies MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; admission logs record the aggregate host reservation. Full command, LEAN_PATH, exact revision, exit, wall, peak RSS, swaps, memory events and stdout/stderr are in JSON. GNU time `Swaps` is reported below; cgroup swap allowance is zero. The [header-tool receipt](rebuild-x20/header-receipt.json) separately records exit 0, wall 0:01.24, peak RSS 2,201,128 KiB and zero swaps. Its source hash is included in the local record manifest. No full manifest or unrelated runtime suite was rerun.

`LP1` denotes the exact LEAN_PATH in [lean_path_joint.txt](rebuild-x20/lean_path_joint.txt), also retained verbatim on every attempted JSON row. `—` means not run, not a successful zero. Source hashes on missing-source rows are unavailable for a committed source; their host-source hashes remain in the source-plan JSON.

| Module | Committed source SHA-256 | LEAN_PATH | Exit/status | Wall | Peak RSS KiB | Swaps |
|---|---|---|---|---|---:|---:|
| `R0P.Core` | `02ad7afb5fcf340da6a30b5410ae3b0e52c5b603ddd7c4a79f5c24184d6ce724` | LP1 | 0/pass | 0:01.36 | 3442528 | 0 |
| `R0P.PoseidonConstants` | `c87e94b63a575b96cecff98eea6a84385945d5481054a688d24ba162452340b0` | LP1 | 0/pass | 0:01.37 | 3429776 | 0 |
| `R0P.CoreExt` | `7b0a6820f1f6d446943447509edd40babf84801eb1f06aeabd868ff033d41188` | LP1 | 0/pass | 0:01.33 | 3440128 | 0 |
| `R0P.Path` | `bb8ecd5b7b3880bd6cdf71ec06c6066195ce9a25b532111a21b861cc5833cb79` | LP1 | 0/pass | 0:03.78 | 3451200 | 0 |
| `R0P.Poseidon` | `faeeefd8f3a6c25e1896eb827d9bd12d9bda901ff0171675186064baa5c369c8` | LP1 | 0/pass | 0:06.98 | 3525584 | 0 |
| `R0P.Positivity` | `0a7eaab784bc129b9995e3b7f18efde393e7d383686d1798bbe9fa7893a6ad1c` | LP1 | 0/pass | 0:01.70 | 3440300 | 0 |
| `R0P.Value` | `90afff5dd9c8b70c6c183f6b3f2322d85d57fbcb548b530a98f69a91f1bccc12` | LP1 | 0/pass | 0:01.92 | 3455164 | 0 |
| `R0P.Positive` | `7c318b973fcda478a003fb302d75eb75b6af318cca6d8e572ca66cd17dcfba3a` | LP1 | 0/pass | 0:01.39 | 3432284 | 0 |
| `R0P.PositivityWired` | `9d601f1920c4700f2f08566cef66c9e43b5d3e9fceb9f9d9cc1ef4ce4471c7f2` | LP1 | 0/pass | 0:01.52 | 3440400 | 0 |
| `R0P.CopyConstants` | `cca9bdd0d2988693652d23010e068155abe0bc52fe36d030dbd8c163fe4f4f68` | LP1 | 0/pass | 0:01.76 | 3454752 | 0 |
| `R0P.Copy` | `28a37fcfab1c2a6235e42932d44156c7952e6311958317ce843adb9737709d0f` | LP1 | 0/pass | 0:02.65 | 3473912 | 0 |
| `R0P.PositivityChain` | `480aaa1f5393862e55becb598566f85fe54ab6116f729ba11c1f5918440b481c` | LP1 | 1/failed | 0:00.08 | 202756 | 0 |
| `R0P.Schedule` | `393e5edd57671f64647056130ea5b184a65dabb2b0069c45b1cf9afa1f058fb6` | LP1 | 0/pass | 0:12.81 | 3535476 | 0 |
| `R0P.EmptyRoots` | `648c9aaccf1691b634b2a91f46348ecb1e2d7382a982dcbddff1dcc786b77cbc` | LP1 | 0/pass | 0:01.37 | 3430536 | 0 |
| `R0P.Digest` | `928d531c7ae80fdb2a3865bf3b2eac2d1dea84c2892c413f5c4a63709947d26b` | LP1 | 0/pass | 0:05.82 | 3475488 | 0 |
| `R0P.Semantics` | `9309c5faa3de30d4f35bfe46509fe335a821d89a43051201a97232c0b89dc615` | — | —/blocked | — | — | — |
| `R0P.SemSource` | `e79ce46d3ce2dc99e65aa99c78581f5069c66eec3dba4dae0dce09ec86f7a024` | — | —/blocked | — | — | — |
| `R0P.SemView` | `a8e8fab6e0efaa76bf64f1197edb5ab51327f8906aecdb668c55885e94837fbd` | — | —/blocked | — | — | — |
| `R0P.Sumcheck` | `c47147f826d471b479004d70328ea549c06d07f0b05d976f57bee3563d8c267d` | LP1 | 0/pass | 0:00.90 | 2045036 | 0 |
| `R0P.Zerocheck` | `ca1cbef230abd8829f89deb5638658a0b9c38b0c788fe3c34792e3bdc185a41b` | LP1 | 1/failed | 0:00.08 | 202628 | 0 |
| `R0P.Occupancy` | `2e12accc73c539ef79731f59f0a2b6ee760412afb90d5275c8ddedd36b77059d` | LP1 | 0/pass | 0:01.68 | 3438304 | 0 |
| `R0P.Asset` | `2c36ba0a589d2e982ca55716f5093e6c5da4152454f24de26c71f9ad9d9ef424` | LP1 | 0/pass | 0:01.55 | 3431816 | 0 |
| `R0P.LaneMap` | `122aa0b15111da62ae6672051c43a1cfe792e6cd240974669af87732539f6e17` | — | —/blocked | — | — | — |
| `R0P.SemDecision` | `cf8c98e1bf6d5da3a2e725efd3790c4efc7e75fc32b0c650c310d875bf1f8971` | — | —/blocked | — | — | — |
| `R0P.CopyInputLinks` | `7575812a8719c53c74a7736037a0f109dc34420f69709e0cf41f0de96a84ff95` | — | —/blocked | — | — | — |
| `R0P.Extraction` | `7f7736179026639936fa5d7ad1647e9804676863cf328cb416ea8723d2b72804` | — | —/blocked | — | — | — |
| `R0P.SemAssembly` | `7ef49bd9a94338bc5b8aeda48fa08f415bdb57cf14bd483e4475ceff0b6c17fc` | — | —/blocked | — | — | — |
| `R0P.CopyRegistry` | `42a78275bbe6dccebc1a7843e7260b2591c25ed5add271c79e1db99d4e820906` | LP1 | 1/failed | 0:00.09 | 202752 | 0 |
| `R0P.LogUpFrac` | `f4d1c635188c74aeb5e2150e94b8627c22439e0bf1a482a173c0a5b38566b0b2` | LP1 | 0/pass | 0:01.23 | 2186080 | 0 |
| `R0P.LogUpCompress` | `2a8ee84dbbc341e899441847ef68ed4f91c1a25d308a2124966bf3c587a32c4e` | LP1 | 1/failed | 0:00.22 | 724272 | 0 |
| `R0P.LogUpAssembly` | `a166c26c7adc833605f095ee693a317b5985a4fc6ed8c61743d61c26087e178f` | — | —/blocked | — | — | — |
| `R0P.LogUpChain` | `89e6f1477c616f5ab887fec3a5479d29fd0f33c6c5d0283d263186fdee30f6bd` | — | —/blocked | — | — | — |
| `R0P.SemClosed` | `05ed018167483ebe6cb14b4064d2dd7aa4a4ec8da950592bc88ee7ab4f30f7cf` | — | —/blocked | — | — | — |
| `R0P.SemD3` | `68cd2542aff4f20ead2f5855663cf3e743817725f2714cc3400a21b0f651c74b` | — | —/blocked | — | — | — |
| `R0P.SemD2` | `2b68437dfd6ba62cd023013a5b514987255550124c0eca4abb03a26a560397c0` | — | —/blocked | — | — | — |
| `PublicOptionShape` | `2db231feaefa321835f9f8c1e2bafd7875ed75619e7f8ed5ead3e67227fe13ad` | LP1 | 0/pass | 0:01.46 | 3431556 | 0 |
| `R1SemanticPublicWire` | `a294db2c89aa1cc74c9651d8ed128b7844717a387f5a51a7d112d29bb1f6b60a` | LP1 | 0/pass | 0:01.62 | 3445300 | 0 |
| `R1SemanticPublicWireRoundTrip` | `69592cadd03e0b0f92e1fc20cab890f51d776f8f9a60a641ece75a87d1fa83ab` | LP1 | 0/pass | 0:03.09 | 3442180 | 0 |
| `R1SemanticPublicWireSound` | `cc46f33e64690b1ec9aa78ba2d6882ac3a7346da92afb5a33e5e3399751d81a9` | LP1 | 0/pass | 0:04.90 | 3457956 | 0 |
| `R1SemanticPublicWireInjective` | `6f2e72bd8df1bc891d263f04e74a5252e1ed70d45d75e6d17d982c299ecd2b66` | LP1 | 0/pass | 0:01.50 | 3435736 | 0 |
| `R1SemanticPublicByteBinding` | `9801a714afae8bb78c71165d5ab72f7a472bd40f1da81fbf5c519105139e320b` | LP1 | 0/pass | 0:01.47 | 3429576 | 0 |
| `R1SemanticPublicWireSurjective` | `141dd4aaade5c64f593f8c0dab22be1f4604338285eaf22b1dc8a9f06d0b31a9` | LP1 | 0/pass | 0:01.35 | 3431228 | 0 |
| `R1SemanticPublicCodecComplete` | `b633d6561de70f802e3998bc2b0ac65d059a420ad1a1a4e986daf3f9e651b440` | LP1 | 0/pass | 0:01.37 | 3437592 | 0 |
| `R0P.SemAccept` | `02a046a9703bf95c8f5fa3cb489084e0862379ae6f020a48f0a4374b542019b4` | — | —/blocked | — | — | — |
| `R0P.SemHonest` | `63c890ceebfe82d2ef16e73aed51b4acac0e6bc0af8c5fb3b0d5eca05034234f` | — | —/blocked | — | — | — |
| `R0P.SemDeg` | `ed059e7d1a94b7f3819398fb7f03762c743ab04d51d0ccd1ba795e8f5d96294e` | — | —/blocked | — | — | — |
| `R0P.SemDegFamilies` | `60daa294e557252938f4d87fb9eb93df7aca5eff51795abf595c140a3b15c3e1` | — | —/blocked | — | — | — |
| `R0P.SemVirtualDeg` | `c7660c31f4d9c72d6b8b654450ffb6d4e6dc180de99b158c84e79d4f4874f4ee` | — | —/blocked | — | — | — |
| `R0P.SemPad` | `b5cd6f82b930644a81bbeabdfc4003425e52ddf5eefdc0c9485698d9e82de164` | — | —/blocked | — | — | — |
| `R0P.MessageDescent` | `79c8eae0dee9f4a094646b36ac44271d098a62a155008ff3b85549b9ac13be2c` | LP1 | 0/pass | 0:01.22 | 3353644 | 0 |
| `R0P.SemD3Glue` | `60830349937666ec050499c10bdb51e5c17811a949edd494f9205f0ee45ad852` | — | —/blocked | — | — | — |
| `R0P.MaskProtocol` | `370faede24fa9a3afedb872da2d2e5843091d4653ad8a69f668d2facecc5aa5b` | — | —/blocked | — | — | — |
| `R0P.MaskView` | `f27198834fa43256002cce83de7eeef675fecd88e89db0ee7a2bc00ef3a8b44b` | — | —/blocked | — | — | — |
| `R0P.SemD2Glue` | `223aba01f619245855e513c552c17a027e7d1cf427fe227a5bf0edacd4ef91a4` | — | —/blocked | — | — | — |
| `R0P.MaskD2` | `22af138da175023e657cd78ca98c15468b7c29ca166d5d14e3d02abb687e1041` | — | —/blocked | — | — | — |
| `R0P.MaskBadSets` | `18b0499811001773be7ec5d2ff2e9463a2ff22048281595b76008033427862f7` | — | —/blocked | — | — | — |
| `R0P.MaskDensity` | `46e58b3e93b3c4193810e13a8bcfd95c896a74342f787643ccfd5eb0ec7ee605` | — | —/blocked | — | — | — |
| `R0P.SemDuplexDecoder` | `cc8dc9b73d6f98a43ba8a41771e1cf356cac5ad3a7e87b062f031e4e0ba86236` | — | —/blocked | — | — | — |
| `R0P.MaskDuplexDecoder` | `17b1b947a0e15271565d9c956aabaeccd5a9d3ce58ad75f4b0b6b63fd7aafc6c` | — | —/blocked | — | — | — |
| `R0P.MaskSource` | `299712d96b2025176c6b959be149b1b546beda21e3c60d2fa8514c367a3e304d` | — | —/blocked | — | — | — |
| `R0P.MaskD2Glue` | `c0d9044c08be9cd252224ebc460dbca98898bc22747702ea5ca52d2983b5f910` | — | —/blocked | — | — | — |
| `R0P.MaskValue` | `0f2747b346e2c8880e067b4877f94ee26fd8610c0555384262013a16780edd4a` | — | —/blocked | — | — | — |
| `R1SpendDataMap` | `5cb095044937ca718abdbd01899f123b989a98f732f7a0dbc61da5a93e5424d8` | — | —/blocked | — | — | — |
| `R0P.MaskSemantics` | `801ca30d6263bd352843a7f3198029860f742d4699ed2240e1c5556e5f3ce500` | — | —/blocked | — | — | — |
| `R0P.MaskPrefix` | `4bbf715dd3c5cf4b1b8976ec81c3c657402369caab15b2f99fbc8fe3a40f52f5` | — | —/blocked | — | — | — |
| `R0P.MaskNoHit` | `31ffcd813d6aa662dbe6b4de4e4251857332a92b49f1361eb138e6160e00b889` | — | —/blocked | — | — | — |
| `R0P.MaskEarly` | `d059910517c04de436fcaa20d0c67bcc4e59ae80715a71ac6ce25f7a892c98b7` | — | —/blocked | — | — | — |
| `R1SpendRelationMap` | `3ab1b3328e5c3be67839bebb3867f1b9733203f52aa2f05656f9d0ea1fcb05f0` | — | —/blocked | — | — | — |
| `R1TraceValueDecode` | `8f1c6d5f66a7ca7940cdbf3b2ffe517dbe8c6e867077c43d4b07e1133d9308a9` | LP1 | 0/pass | 0:01.50 | 3436504 | 0 |
| `R1PublicByteCodec` | `cfc3e4f7ec32aa24864455cc56e46ec5e0335b5b61d0bd4f366f83d31bd46f0e` | LP1 | 0/pass | 0:01.74 | 3452108 | 0 |
| `R1PublicByteCodecLaws` | `f826c24253c9ef05a2ee392e39af60f38c3b4cb2ba8e052b6307400659b7f6a2` | LP1 | 0/pass | 0:06.22 | 3455464 | 0 |
| `PublicCodecAgreement` | `4d594b4057e6d9998f6a36db08f6ba3da8939aa35520d889c87dc5e291ea31cc` | LP1 | 0/pass | 0:13.04 | 3484932 | 0 |
| `PublicRawCore` | `6090c41b46f65a58157b10343df017d37050a28e42bfb57b3b35fa8dbb88a2f9` | LP1 | 0/pass | 0:00.38 | 755992 | 0 |
| `PublicRawAmountGuard` | `5cdf46e38796664585f2dfca0284508fd59aae6ef37a5fe2f8312dcb7bdd8701` | LP1 | 0/pass | 0:00.30 | 744124 | 0 |
| `R1PublicCodecAgreement` | `3e56ae08d7b3e0cd837953afa821246ac23e904191edfad4d212d972e54ff221` | LP1 | 0/pass | 0:14.83 | 3485024 | 0 |
| `AspisLib_SourceInputs` | `4a9136239561ff65b8f9364d34389eadd62ab818786afa6f8a841122189c49a4` | — | —/blocked | — | — | — |
| `AspisLib_Recorded` | `a025e3d757bd80a26596a14d40ca7a1edcf5dd981e21e765d6be9019378c72bd` | — | —/blocked | — | — | — |
| `AspisLib_QueryAccounting` | `79bf5819e35e10128d62069567ad013412490189059c1f68742afa31ce0d1f85` | — | —/blocked | — | — | — |
| `AspisRows40Starts` | `7072777dff57cd6e7e552a28944bb49b110dd2032c57993ea0c77294fdcb46bf` | — | —/blocked | — | — | — |
| `AspisRows40FinalStarts` | `eda02be55e2f3e629abb07d7e31211266464faacb1a7e395c8a3ba67f027fb20` | — | —/blocked | — | — | — |
| `AspisCharge40` | `0b0bf570f4706d9e4fb17e82ca3d51a47e1276a7106f3abeb892f17aab98e4eb` | — | —/blocked | — | — | — |
| `AspisRowStarts` | `1a5bb8ff84a6285a0e56307c872ac7f1c9d5a5c4dcef7b1717c2d79f82133fc3` | — | —/blocked | — | — | — |
| `AspisRowStarts40` | `933c44207cd0ab8310110762e06ffed347abe2c048519faf9f2f8d6928fa2dfd` | — | —/blocked | — | — | — |
| `R19BudgetSamplerReads` | `9f7077db81a207af16e4419a7bd92b2e0d3f44527a237c303f38ea8a5755c14b` | — | —/blocked | — | — | — |
| `OracleDecisionFeasibilityBudget` | `57557efa35b5d51234830d2926c93d48e29f05bb16bb4cd2c238efb4a90065a5` | — | —/blocked | — | — | — |
| `OracleDecisionPrereqSampler` | `042bf27a3f1d4da6c1c10f6b8ee65536ca065fb79ead719b27bf941599a4cda5` | — | —/blocked | — | — | — |
| `OracleDecisionFeasibilityBridge` | `c591a55ef9b8be2abd9f300eedfbf283ba15d98bf9450380c7919e33efc01fda` | — | —/blocked | — | — | — |
| `OracleDecisionPrereqPaths` | `b37e37a5d33c1a228287f153b2448560853708d891229e5c0d41f50805d58f5c` | — | —/blocked | — | — | — |
| `OracleDecisionPrereqLog` | `b8b0bf201d41eb333aa8f0de97dafd1b123283f5703ca311dedb8a69b1e52abb` | — | —/blocked | — | — | — |
| `OracleDecisionMultiTree` | `a1071a5522d19c00133a4f66a7145a48e5c1513608e3227b921b76337562ed6d` | — | —/blocked | — | — | — |
| `OracleDecisionMultiBuild` | `cd31f518c46444329f2a245e3c712f32c0ae6d2860e450d40e5c5917a573df68` | — | —/blocked | — | — | — |
| `OracleDecisionPrereqExact` | `4ad2e61c0ac8a79602cfc73d29fb2d964bb8d78467d33f436d1288ff203f9a0a` | — | —/blocked | — | — | — |
| `OracleDecisionMultiAccounting` | `f1731b1828ba6c9c98712d9c9359ea1d158dc67455f7eb6914f3a98cedc2b142` | — | —/blocked | — | — | — |
| `R16CanonExtractor` | `629d74371ae03dc9a15166bb1836788f95df38fbfd1185e51d5ae6273be66bfb` | — | —/blocked | — | — | — |
| `R16DecisionCheckpoint` | `ffb2e198c6c5f8f440003c457d784f25fec74683e93a9cf5dbab487ab835af92` | — | —/blocked | — | — | — |
| `R16DecisionQueryModel` | `da76bffd8fd9f88001f37b8f55b7d61d8404740a9972b2b967ccb69ee9659211` | — | —/blocked | — | — | — |
| `AspisLib_Guard` | `1ae0e63d2af5cc101efdfd821b89d36a697a2ae7c23a18efbf94e78fc35de351` | — | —/blocked | — | — | — |
| `D0TypedChecks` | `0c27552163fd8f47dec76e05bcd669e273856d0597fa038d9cf43d8f50f68917` | — | —/blocked | — | — | — |
| `OraclePortReplay` | `96ab10a74ebf6c4f54ba03722b11460839ece673bf1fdf3fa3906fc041407e0e` | — | —/blocked | — | — | — |
| `OraclePortWords` | `ade0bc8f793d2a8a787af38650cd1d78541bb32cff271298122b42b664099fbe` | — | —/blocked | — | — | — |
| `OraclePortSchedule` | `6e377472613ff9ba5af1b7e69cbc2d12446bfaac23e630f38fedceea76d70d12` | — | —/blocked | — | — | — |
| `OraclePortCleanModel` | `ec0afc1471f6d99d101e329fc0c823ef6e3d8e6b32e7d9baf44d4ddad6d933ca` | — | —/blocked | — | — | — |
| `OraclePortConsumer` | `15f018ea88641bbbb5ff09807a5cd56c5b96aa54743badafae438df94f28a50a` | — | —/blocked | — | — | — |
| `OraclePortHeader` | `dc01f216701760235d8c5b636e6af8a9954d213e6a87ad902327a417c6900045` | — | —/blocked | — | — | — |
| `OracleDecisionMultiRecovery` | `0349598706a9a049d9cbb9e453634276a3b585dae6a139ae35d65a3fc2363f02` | — | —/blocked | — | — | — |
| `OraclePortSelectedDraft` | `914444e62fefb811dcff02577c7719c5ca5853f4ebcc1d93f48146aa2e70ae98` | — | —/blocked | — | — | — |
| `OraclePortBatchDraft` | `4df77076c9b3c7ca7921c437970f795956a72f5b729aba239907b426e662bd9c` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderSlot` | `46a6b1de81cbb9dcc57505129dc37c75b5b38f454d7d26990f6eab54249582d8` | — | —/blocked | — | — | — |
| `OracleDecisionPrereqNumeric` | `9e0a176a6323adab2aed4fea2644c040898b4c9e97e2348cc27763ff1553c8b0` | — | —/blocked | — | — | — |
| `OracleDecisionMultiNumeric` | `3ba07950b4f0b3f4649a16e5ed0f8776717ff048a24d7bb4db3293028a987805` | — | —/blocked | — | — | — |
| `OraclePortCheckpoint` | `d72146376cb0546e23cce865e83a6715603ba8f08bb1a0126735adc1191fe99b` | — | —/blocked | — | — | — |
| `OraclePortCoverageDraft` | `c9160b66bfd5fc4f33c8422adc29a5d6c7058912051d9194887be7c2c207f9cb` | — | —/blocked | — | — | — |
| `OraclePortRouteIndexC4` | `b8fe7542ac8e120caf7e5426b2bcc249ef5785503baa102fa24268c144210cb2` | — | —/blocked | — | — | — |
| `OraclePortStoredExperimentC4` | `e32704a4916315572d10ae582bc32d6ccc6f0cae87708df279faecde32be4a5a` | — | —/blocked | — | — | — |
| `OraclePortRepresentativeCountC3` | `2871bb0b81b793b0b6b160631dd5a8b61bbfba9a8e50df9a967dee1a25e36cab` | — | —/blocked | — | — | — |
| `OraclePortPhysicalFrameDraft` | `89fa366138f0a946b1f8e30e55d90288fcf810624a7ed6906cb2043260a5b6f5` | — | —/blocked | — | — | — |
| `OraclePortSixSlotBudgetC3` | `9da0837c8e7330a3a4f10cb8ba7f2adae4383a6824e2a408ecc7c91ac03a7225` | — | —/blocked | — | — | — |
| `OraclePortStoredParserC4` | `2e58d7421b9f57c8c282d30022db601713682c33656f23bc4cf88967001dcaac` | — | —/blocked | — | — | — |
| `OraclePortDuplicateBindingDraft` | `74c5ad206e457f8c9abb6d49878838b94c27380d4f24adec83b7b26ac2fcc1b7` | — | —/blocked | — | — | — |
| `OraclePortStoredLeafRecoveryC4` | `16cfb20c3c2ecd80655f2ee82091b21bafc5c32a8da96e8ba11bd6b78a22c26f` | — | —/blocked | — | — | — |
| `OraclePortIndexedRecoveryC4` | `c293491cd10215fc1c9b062ca22c1cf00e5ce1b3716528d5cfe75b435e0027fb` | — | —/blocked | — | — | — |
| `OraclePortPackedChoiceC4` | `7e8f4ddcd98f22d54c5a79bac2075fa6707d1dffa3c175e01a9acb74c2207241` | — | —/blocked | — | — | — |
| `OraclePortStoredWidthsC4` | `f7f9ec4c25e3cc1d85a88fd5a20cfde0eac0ac0e22577d1b44e270ced7f5faf1` | — | —/blocked | — | — | — |
| `OraclePortAllSelectedRecoveryC6` | `5c88b061511501d2c287311bf96113fb42ce61e449476c4ebc3afb3e9eaf7b20` | — | —/blocked | — | — | — |
| `OraclePortSemanticObservationsC6` | `035c6f987a959b4718da39415babdd67125e8eabf8a671ccabd951452018b11b` | — | —/blocked | — | — | — |
| `OraclePortReaderPlumbingC6` | `f482b83b878713ba049e01cda703d9577b5c3afba831a8a61bcf81cdb583e37d` | — | —/blocked | — | — | — |
| `OraclePortOpeningRewordC6` | `d1428f5cd1ce9143bb9176dcbd7b8d326f742638d08503067c2fdb49ad6e167c` | — | —/blocked | — | — | — |
| `OraclePortSemanticProjectionC6` | `fe95c6ecaa138c5e862c6d53f3a19f7b07ad90219056406f4d4ada441243a0a1` | — | —/blocked | — | — | — |
| `OraclePortMatchingRewordC6` | `4bcd3082152dd6acd999e728b09c265f5de9e010142e19556c06a0d460db43d9` | — | —/blocked | — | — | — |
| `OraclePortObservationTransportC6` | `eb21e39032d25ec11be18f1a8d808a3918c0a86274fb8c0a246f2f9c096fc364` | — | —/blocked | — | — | — |
| `OraclePortMapObservationsC6` | `129d01497f39a0e13a8c66a84d8484612f5f332f8b9b01a21d1ba2301aa000a2` | — | —/blocked | — | — | — |
| `OraclePortCandidateWordsC6` | `10ef8aa748eea4e34eaa261b2439beca044c8f38fc438300bdcccc137d79d555` | — | —/blocked | — | — | — |
| `OraclePortStoredAccountingC4` | `0ffa1e2f82efd6692493986489f9f463ebe7eafdc2166a93a10a737b1e727bec` | — | —/blocked | — | — | — |
| `OraclePortFrameShapesC6` | `f6fe1745caad62789e7096418ab5c31f53902f0288f8e373dcd6c0901138da58` | — | —/blocked | — | — | — |
| `OraclePortParsedRootsC6` | `da207cbf0ef3462712036335d444092eecd451795bf9faa73d0b4ddeb6112153` | — | —/blocked | — | — | — |
| `OraclePortRootBytesC6` | `cfa7867e3c87f85f94c370fefe2e7002b5b59a403e90d3592182f59bb5abbc74` | — | —/blocked | — | — | — |
| `OraclePortRowsCanonicalC6` | `8e5b1461fd5ffe64569eebc22066c2003e8713cc848ec1c6211108aada5c51b0` | — | —/blocked | — | — | — |
| `OraclePortShortCircuitCore` | `56733eb189433369424e96a870d6a0dd915b682791c5a639d55f4eec72224bc6` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderRecoveryStep` | `cc698904ccd5d540d46f2d7c470a30c77d7a9158765ca7aa4734eb9b0967cdcd` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderRecoveryLevels` | `83d4f274d89cf0dd03f2b18be49b71cac49e69b6c2006f4642a776ffb6c5d4b6` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderLeaves` | `099609e2f61ac560d25593f0ac3ca66594c0bbb6fcd2b2edbdec5bd15a6d4f34` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderSlotPath` | `8ce45416e0ec1221cd73d829c1196cb7f87ed351799851f02c5bedc7e64dd3da` | — | —/blocked | — | — | — |
| `AspisOneTxSummedLayout` | `081883a481dfe7601047b9e0d783ae1ec8a24c117b8e69fdac7f23647d4927b9` | — | —/blocked | — | — | — |
| `AspisOneTxMergedSlot` | `22d342ec80961c9edacab998ac8de3635449774a1c297263bff2088b0be22149` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderBounds` | `1e5906c5f0216c26bf6dad2ae52d8be37f3ad7f482cde3a7206a147cd9375fb3` | — | —/blocked | — | — | — |
| `AspisOneTxMergedBudget` | `94290bae4f7d8aa5839c66967428a94086bd83271176f94be07503a5bb6567a4` | — | —/blocked | — | — | — |
| `AspisOneTxMergedRecovery` | `3cbbf64ec03a59fdf326797537cae1ae1a4e78ec2b537e826b159f9ca2cd029f` | — | —/blocked | — | — | — |
| `AspisOneTxDecision` | `0390bca5c7ea73d4347392e0cee2fb0d78d4713200b965d9051b97a7f1eff5e6` | — | —/blocked | — | — | — |
| `AspisR33Claims` | `cc1daa52aa2a7ad079168c1508a88b98db33c5f6594028b3141da1e0b3ccb31c` | — | —/blocked | — | — | — |
| `AspisR33Reader` | `a62c7a155edb2a4896854f79fa01e1c06b7105d4bbdc9a7661bf1651990137f7` | — | —/blocked | — | — | — |
| `AspisRec40Compiler` | `11c3510392da9eb8158d9f87360febe9c6232efa85dba7a93d412b179bee7536` | — | —/blocked | — | — | — |
| `AspisRec40ChargePrefix` | `4d9633e95348792f0cf04f3ba00762a7a278e537ca069251f74be181c8091eac` | — | —/blocked | — | — | — |
| `AspisRec40Decision` | `c5f31e1eb34b970002963e133ce769bb9556bb3499e6923da488b6c5fce51d32` | — | —/blocked | — | — | — |
| `AspisRec40HitMass` | `8d4e0ec6f88cec7d44e2fc42214f160b2594e853dd3d92ea8f5922270c43563f` | — | —/blocked | — | — | — |
| `AspisRec40CallBudget` | `ec324a479209efb443b6a7f123c3eb74463adc7e9ae629f00932ffbc312d8340` | — | —/blocked | — | — | — |
| `AspisR33Protocol` | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` | — | —/blocked | — | — | — |
| `OraclePortFrozenOrderCutRecovery` | `58adc11ce6888e497acbf9db92ad6513bd94eb440f19e47d832a8b7c46bde570` | — | —/blocked | — | — | — |
| `AspisPairResidualObservation` | `a81c216e1fa619e6a613281a3994e442786a7b1d1645de8d47d3b65662851cfd` | — | —/blocked | — | — | — |
| `AspisOneTxChecks` | `1f26406edc33660defb9785d500ec677726c73dfc2d8540209ff57dfcb2f04d2` | — | —/blocked | — | — | — |
| `AspisR33Decision` | `6346aedda91b11efac7ef50234a61202deb1ad1d3112cc0b25e4462b47e4a967` | — | —/blocked | — | — | — |
| `AspisR33Execution` | `0d85b49287656a79b408d155ecf6b94379443216621b1b012d678815fd268837` | — | —/blocked | — | — | — |
| `AspisR33Effective` | `f42f9a70a6a28759435246130dd28c4cd77d563064bd2ab61626423ca31b303f` | — | —/blocked | — | — | — |
| `AspisR33RowStarts40` | `73497a001111a36a6be001caf026e2ac0c08f9e7dbe5b8beab115c161008df85` | — | —/blocked | — | — | — |
| `AspisRec40CleanStatement` | `3c3fcfb22648354dded9919bcae06a532297a256a9972f122adb8eb6153dd837` | — | —/blocked | — | — | — |
| `AspisRec40FinalShape` | `461354d6becedef1b8c329e2803e345cce6e5dc81bad1d9a86777b343fa6a609` | — | —/blocked | — | — | — |
| `AspisR33FinalShape` | `54d5233c4760f14600f76a4419b3a8e380069b905e1a1acae8bd74fe729e2ce1` | — | —/blocked | — | — | — |
| `AspisRec40FinalLiteral` | `1b26dc0726091481dc70c06a0681b18f636a9b0bcfc2f159bc873d6029775220` | — | —/blocked | — | — | — |
| `AspisR33FinalLiteral` | `3cfe4a1edaa11b77e43d594fe249e58adeb5593b285834033bd422e6e9e84b0f` | — | —/blocked | — | — | — |
| `AspisRec40FinalLegacy` | `a4420aac78c88f60db74391856c42dd7e9a516a09bc93d0726cae3223bd291ee` | — | —/blocked | — | — | — |
| `AspisR33FinalLegacy` | `5587e860029cf0548e15ce302fbe4914437936512fcac9b97ae65949066ccca0` | — | —/blocked | — | — | — |
| `AspisR33FinalBridgeStatement` | `50712fb1a1b73aea4cf3e4f6014797e95c003262629ef30e1b84de1adc5afc37` | — | —/blocked | — | — | — |
| `AspisR33Experiment` | `47b78ca8d2d34707956fe5911d62adc40225c2e3d95903c74e6a1cbcd1fa9f27` | — | —/blocked | — | — | — |
| `AspisR33FinalRun` | `b88fcfc7f6e9560a48de1103f1323df419c5873a0ae1a7dcb2ee0adc20334df9` | — | —/blocked | — | — | — |
| `AspisR33ChargePrefix` | `a85520ffe823419b5bd439ac5474b52ec059a7c3d12749d2080499bb30f89332` | — | —/blocked | — | — | — |
| `AspisR33ChargedWeight40` | `c14967be1706f41264736ba756b83cb7bfcb13c0322a7190ec1d055490c162b7` | — | —/blocked | — | — | — |
| `AspisR33ChargeHitMass` | `dcb72470d8b5cec9531353b4f2c02756788e99b764ceacbfb5f82f6862b78ebb` | — | —/blocked | — | — | — |
| `AspisR33FinalBefore` | `2a8071d23a063fdac627a31636ed804bb560a870109c0009f7c1a6e23badf78f` | — | —/blocked | — | — | — |
| `AspisR33FinalAddr` | `a267bfe5045e5ff894aa543791d6338c60200c570b0ecc41ef761ec581037ee8` | — | —/blocked | — | — | — |
| `AspisRec40FinalBridge` | `06329741bafbb1ae1778b9a702b732a9f43d3571967d392c3e8b1b00d0efa4fa` | — | —/blocked | — | — | — |
| `AspisR33FinalBridge` | `9ded9c89b053d817b41b014a31de298714b58f83e3de329ac727c0f621edb418` | — | —/blocked | — | — | — |
| `AspisR33FirstReadPrefix` | `10a7dad306f60282636b5576da8ee0cffefda61ee2f4b1d777bdb37db08ed86b` | — | —/blocked | — | — | — |
| `AspisR33IgnoredSlot` | `23e368460050f41d3040bf2f4699903eba7ad12f3fb689af00adb5caf3ced32f` | — | —/blocked | — | — | — |
| `AspisRec40Frames` | `9da2706650d0817553b1e4d195c3677fbb0788f0036e2d2638e123430960a778` | — | —/blocked | — | — | — |
| `OraclePortCheckpointStateC3` | `a80fb4bf84e15a8c09da80713195793b8f9698fb47ee496c45f369b3558b9c31` | — | —/blocked | — | — | — |
| `OraclePortCheckpointAbiC5` | `fc3ea258fc6fd8bbf97bf67247b588083e1e93e725770e4c92d57955fcb8249d` | — | —/blocked | — | — | — |
| `OraclePortCheckpointSlicesC5` | `8d86ff7ff58ecfa5d78aec35e54b8e565f486b6dc961477a1d418fa68f4ccc5f` | — | —/blocked | — | — | — |
| `OraclePortCheckpointResumeC5` | `12703c7128cec0520bad915ae07d6e19eda95f8910464f0f2f863d7a35fc4f65` | — | —/blocked | — | — | — |
| `OraclePortCheckpointPreparedC5` | `d2801f03ea619f5eb36dec23099740f2f3ebcd595acb933787b25190a06aab71` | — | —/blocked | — | — | — |
| `OraclePortCheckpointOracleC5` | `c155188f4b8f70826a9f4d8de6679df05175aaa40ffdaee3529c5b430d7d6b09` | — | —/blocked | — | — | — |
| `OraclePortAcceptedContextC6` | `09c6bbfbbc74d92a1b4f6bc59c972bd856b77de5406d4698626f0393c353fd5f` | — | —/blocked | — | — | — |
| `AspisRec40CleanRun` | `2f43921b16c52acd995ce8cca130334a2846f14ef2446755f7bee7f2b71dcb2a` | — | —/blocked | — | — | — |
| `AspisRec40FinalWords` | `d41a005efe6bcde012b45f0e48aad31e9e6de98a9199bf71d5515c7d37fd9d4e` | — | —/blocked | — | — | — |
| `AspisR33WordRun` | `981871d1da4e79dc85bda30b4e5a48bd52f116efb14ea4ad2446ad24a673191d` | — | —/blocked | — | — | — |
| `AspisR33FinalWords` | `36a68e9b9395066676a222a6dad3d698529be21660e605f4675e2e0b286e307f` | — | —/blocked | — | — | — |
| `AspisR33WordStability` | `4139de263b31b910d60548072458a37c7e000dd469c5da46fab25ab9d7cd726b` | — | —/blocked | — | — | — |
| `AspisR33FinalDecoding` | `ccc3e25dea8de29b228d05ab640cca3ff573694b49db2d511ae7509e0597c2de` | — | —/blocked | — | — | — |
| `AspisR33ChargedFinalDecoding` | `09828f157eac7bb6f0ea7dad897c0f75268bda57f7c35ac6dce65a491f343d70` | — | —/blocked | — | — | — |
| `AspisR33CleanRun` | `f59bd16a4755401c28e4d358f09bdfca8f23ef387aec20170a0ddfa28772ae16` | — | —/blocked | — | — | — |
| `AspisR33Checks` | `2b68bb41f3be0d50586933209b4006144552d3c0f229e33a534efa7b6409ba08` | — | —/blocked | — | — | — |
| `AspisR33Run` | `2d5a5bb1cc3092aaac4cc16e7a0265051adbc2e1a0fae158479363389375d0bc` | — | —/blocked | — | — | — |
| `AspisR33CheckedAcceptance` | `d28945713926637ce57bf5df09d898d9255248398025b5e775033685e7dd9096` | — | —/blocked | — | — | — |
| `AspisRec40CleanB` | `e9a1fa0f7a0d026e5bb5f666cb3033496faec6bcd175a9fa3b598e7212c481dc` | — | —/blocked | — | — | — |
| `AspisRec40CleanWords` | `f7c35226e108b268a3e0415cd44635d45011f6ac502a1baa75a98ec0d401d2eb` | — | —/blocked | — | — | — |
| `AspisR33CleanFactsCore` | `283907f6530f11c7064d5363ca82a41262e2935e39f69450966faf850eaaa0ef` | — | —/blocked | — | — | — |
| `AspisR33CleanTagVerifier` | `6af05f4c51e6ae8be4285d5f8f51ed08ee12e5bfdcefc169daf10f21c391c42e` | — | —/blocked | — | — | — |
| `AspisR33CleanTag` | `92847930028c260a6c08477ef14c2dbf82ed6c778e3f0f3b6aeb9049869aed5d` | — | —/blocked | — | — | — |
| `AspisR33CleanWords` | `ef622faa12f2a95cf5d2ee26207125a3fa3b7bdb02b37fe53d92ea561dad39a1` | — | —/blocked | — | — | — |
| `AspisR33CleanFacts` | `9743ac8f8d3acbaa33c3ec601a3583f8293087f3cf31e3a92e4c829387ebf394` | — | —/blocked | — | — | — |
| `AspisR33ChargedHitMass40` | `8d8acec3a2f20b2ee7cd194b7bbe263ecfa17ed189ad7dddf78c0aa1c38f7b31` | — | —/blocked | — | — | — |
| `AspisR33AcceptanceLinkR40` | `611ced92df2903ff8bd1c4ae10e895d28cf7db7ebdd552c04dd2f1d6ce1e0d0f` | — | —/blocked | — | — | — |
| `AspisR33FailureBound` | `17ba41e06f1d1dec13ae2ade5144502b43baa5af969a4bd5b2d88abc3828315f` | — | —/blocked | — | — | — |
| `AspisR33CleanJoin` | `f577b5561326f656de8ec404dd4df7f2a07dbc450975b88bef767f868356d045` | — | —/blocked | — | — | — |
| `AspisR33FailureBoundJoined` | `ff632bdf1215b12665a6e4244e08b50152dd6beb4857a132596764441991e94a` | — | —/blocked | — | — | — |
| `AspisNumeric` | `dc2f0d20aaf8d6780a9ec49c9a83cbaafeec1e289648c92a8c72b429dc6318b5` | — | —/blocked | — | — | — |
| `AspisR33NumericBound` | `034f104f68a6317638b9bc47eb6085c911ce40834cf48baa843bff8e9c0b19d6` | — | —/blocked | — | — | — |
| `AspisRec40CleanA` | `148bf2dea5843a7d94a4d883f602c60f1f0a8b28f2421e5aada5c30c9063f499` | — | —/blocked | — | — | — |
| `R1PublicSourceRaw` | `78df73ad14fe5237bac69252d13c6ca9c9b30b5164ec9bca4508b0b80b166de7` | LP1 | 0/pass | 0:01.53 | 3442748 | 0 |
| `R1PublicSourceRawMap` | `b68b7e6111283ddb2642ca94896bee6a50b898b31b9a3a9553794de9f0bb5d36` | LP1 | 0/pass | 0:01.91 | 3443552 | 0 |
| `R1PublicSourceRawEncodingSuccess` | `2a0bf0a0f5853da9e33bfeca4a2e644d2244b51e17310f4733b38be44cc26051` | LP1 | 0/pass | 0:01.60 | 3436412 | 0 |
| `R1PublicSourceRawSuccess` | `fdcdfb2aaf28af445937ca010fb849f6aeab67da149e65c12789dd1543006c7b` | LP1 | 0/pass | 0:01.36 | 3428488 | 0 |
| `PublicRawCoreAgreement` | `4be060451eb779109b4fbececd32c161e4f0302b3b9e8e18074981b8c2341db5` | LP1 | 0/pass | 0:01.80 | 3554728 | 0 |
| `PublicRawAmountGuardAgreement` | `a504d95349dbf43dd2b53d0d386bbe85583182ecaacbabcb162cbefc54cbd20a` | LP1 | 0/pass | 0:01.48 | 3539288 | 0 |
| `R1PublicSourceBoundary` | `9ad1e632d2c9622ed1dea337ef649ebb55301eb676915afa628e57552050ffd1` | LP1 | 0/pass | 0:01.40 | 3430336 | 0 |
| `AspisRec40CleanTag` | `4b0fe565a0902c53746877a07ac32fc732c2ed94452fa2bf94277d8eabf43997` | — | —/blocked | — | — | — |
| `AspisRec40CallBudgetAspis` | `c6bf2d24c76668837ef5a5ae8c1ff5f72a8748d303adc271d49619ab3dcf88d9` | — | —/blocked | — | — | — |
| `AspisRec40Clean` | `638ab4794bdef025e4e2b87c9dd132b959c4a8fddd71dda9d6fe3c3d035f765e` | — | —/blocked | — | — | — |
| `AspisOneTxRun` | `26cbb3f61f10a5f6a4c14aae485cb90549c482013947d8b5c03591c03d60ec97` | — | —/blocked | — | — | — |
| `AspisOneTxCheckedAcceptance` | `cf5d5b2c22d7f49ba6ee02e6a802effffcf54e74ea6929f3fa7f4a220297383b` | — | —/blocked | — | — | — |
| `AspisChargedWeight40` | `934045c899af9bcf4d369fd90aa94820b2ed208ba333aa514443bf7751f1e404` | — | —/blocked | — | — | — |
| `AspisChargedHitMass40` | `7b9954b48c27842949158cbeddb6b148066b6f3318c3a363aa328cfc54664787` | — | —/blocked | — | — | — |
| `AspisFailureBound` | `343943661c3773ca6c5cf60c19f029efd3a711174364a72c36bbd18c358f0b84` | — | —/blocked | — | — | — |
| `AspisRec40CleanJoin` | `ee8551f5e46bcde1146a0e9510ca4dfbeed3e0434853a7e3762e2a9182f0f899` | — | —/blocked | — | — | — |
| `AspisFailureBoundJoined` | `f8ee9045b9c4006f6259ee9bfb9194385903e097cda495fac09679d16f600bd0` | — | —/blocked | — | — | — |
| `AspisNumericBound` | `f977d68d7d32c6c51531900104ccbd002c0996e4d813cddcdf6f48af67b37ebe` | — | —/blocked | — | — | — |
| `AspisR33Acceptance` | `89902b1291a7e2c19da2d7d00aa5a4f5f45ed051383dda2083317359529de141` | — | —/blocked | — | — | — |
| `AspisRec40FinalDecoding` | `dc8b33c9c281c7b6d52e4d1417bb60277df899d2e681e8d29db7514de9eb9837` | — | —/blocked | — | — | — |
| `AspisFailureBoundModel` | `450df4419691bb45dd02615deb7cf6b34ffc1d6095ac458cf81e2a12f43eeb2f` | — | —/blocked | — | — | — |
| `AspisR33Phase2DPrefixAudit` | `0d257d500acc3fa1182f53de7741f9defb48305e6dea2cd9debc781a4dc87f1c` | — | —/blocked | — | — | — |
| `AspisR33FailureBoundModel` | `6dbcc4f58e2327cfc61aa5b48a847f7a28cb1d0718c3ceb782cf72368f264dcf` | — | —/blocked | — | — | — |
| `AspisR33Phase2DAudit` | `c243e81646785cb50fedad4c3a1e67be2efb926779bb82920444057ef1701cc8` | — | —/blocked | — | — | — |
| `AspisR33ConstantWalk` | `ad6e7b256b15e355b2598ac4d4221526cf430df8b19f7ef68783fb9bb3fbde25` | — | —/blocked | — | — | — |
| `AspisR33Phase2CAudit` | `b0c037e7ce610b33b733bcf3b6d15f7e10acf5be37fee3a360763ba868f00d26` | — | —/blocked | — | — | — |
| `AspisR33Phase2BAudit` | `04d4f10d2ed5b99207c37bf8bb9b311e815d3a3b59b1d60f9e782ec6ecdad7af` | — | —/blocked | — | — | — |
| `ImportCheck` | `b00e06628ba491d1e03232cd4e33784fcba6ff850e63e067fb2d04890ef85a52` | LP1 | 0/pass | 0:01.32 | 3097944 | 0 |
| `AspisAbsField` | `7b705072a0bf339c1a325f1e9393d11321b731e672e08d03efe27555fd953dd5` | LP1 | 0/pass | 0:01.53 | 3114716 | 0 |
| `AspisScalarNoWrap` | `78443ddd8be6131715ea1779538ff2a7ce739f8114dcbca62c2cf7a7d5d3de9c` | LP1 | 0/pass | 0:01.23 | 2715780 | 0 |
| `AspisM31Refine` | `ba85ad661a7fd17427c28e3591119e46d5cd16894779e35a7e7cdc815ed62562` | LP1 | 0/pass | 0:01.55 | 3120884 | 0 |
| `AspisMersenneFold` | `8d1dc302b1788875a80c19b33e16e983bcc0c3ee31f5c282846486742d9c879a` | LP1 | 0/pass | 0:01.56 | 3117180 | 0 |
| `AspisReduceRefine` | `5a025666d98b82b51f1ad33300d6d73e71f23e360ee3ac3ba7962e671655ba8c` | LP1 | 0/pass | 0:01.47 | 3113508 | 0 |
| `AspisM31MulRefine` | `e3ff12be345749c407108e06b5a69ac5a430a30194e487dc64fab3e056059cb8` | LP1 | 0/pass | 0:01.37 | 3110996 | 0 |
| `AspisTowerAddRefine` | `c8578a49e740fcaea8ce790ef81c9464de6046360d94d14cb4971c3fa8fa2ca0` | LP1 | 0/pass | 0:01.45 | 3111028 | 0 |
| `AspisCM31MulRefine` | `a145460d89805ef272f647c862f6ae3b036af88d678dc83eeabfeeec35e9433a` | LP1 | 0/pass | 0:01.88 | 3128272 | 0 |
| `AspisInverseZeroFinding` | `83a1fc0d47b8db61ac4b16c22b7efd58d741bd9d0f8ff80b5579cd0c09b32b18` | LP1 | 0/pass | 0:01.43 | 3112532 | 0 |
| `AspisM31InverseRefine` | `bc91f4c9db63d8ad92f268cd4b952169e1e976292c845d961fa1c53ca6c64ac8` | LP1 | 0/pass | 0:01.70 | 3131428 | 0 |
| `AspisCM31InverseRefine` | `9073dca92ac54a82330a0a9ad923f94ff54603e3a0fe5510b6a139cca77bf7a1` | LP1 | 0/pass | 0:01.64 | 3116692 | 0 |
| `AspisQM31MulRefine` | `8b510d661e26712b57e15e4681dd227d782bf07b353e6dd0eedb9e574de43a2f` | LP1 | 0/pass | 0:05.57 | 3205780 | 0 |
| `AspisQM31SquareRefine` | `6274900da1eb9f6f139018d3b0606cf7377cabd80aa95c68d81016de70dcb1e6` | LP1 | 0/pass | 0:04.15 | 3173556 | 0 |
| `AspisQM31InverseRefine` | `4dfa1899be7952cb264f3b4958f67256a53fea02dcafb1f6ecf57f3a758d2152` | LP1 | 0/pass | 0:02.42 | 3123796 | 0 |
| `AspisRelationFieldRefine` | `a06f6ba92c1e2b41458397d747d913abb03eb78c61ad5cfc6ee5cc85d51c83a8` | LP1 | 0/pass | 0:03.16 | 3137240 | 0 |
| `AspisPreparedPowers` | `19bcc3da6d18f6658727dbfdc8794f47d16ec84265debbf694d17bc5162a2cfe` | LP1 | 0/pass | 0:01.93 | 3111124 | 0 |
| `AspisPreparedSum` | `2955fb0b018f1bb9d1bae0bc477159327cfa38c03dede64d97a16b4911777924` | LP1 | 0/pass | 0:03.51 | 3137296 | 0 |
| `AspisCodecLengthFinding` | `3d2cc5c7d68ee2a32391b9f0ff5b540eff88d57238799c6e92df44e2444c53df` | LP1 | 0/pass | 0:02.25 | 3952672 | 0 |
| `AspisCodecWord` | `fc4c99507045d19959c6fc60940129a06651483380848b957cd1d9de73d9cce9` | LP1 | 0/pass | 0:02.22 | 3952912 | 0 |
| `AspisCodecDomains` | `136febbc3bcd37ed8357731bb247832a02f72dd079152cd2c6ca52dc65f0aa02` | LP1 | 0/pass | 0:01.88 | 3952532 | 0 |
| `AspisCodecPair` | `7df831eec091cc75a3630e10938cbeec2d409a83df87b4e94a19f70f5b7412c5` | LP1 | 0/pass | 0:02.34 | 3961156 | 0 |
| `AspisCodecQM31` | `b84adc04f3845bb52a011a5531ca67ea2698dc748b32950c0e0ac936d5b838d8` | LP1 | 0/pass | 0:03.72 | 3983560 | 0 |
| `AspisCodecWideWords` | `2e070f597808dec8a1e5b3d32af7fd9ad0480d582b343976e23ae5746216bb95` | LP1 | 0/pass | 0:02.42 | 3963340 | 0 |
| `AspisCodecWide` | `bc9308c7971667a0ac17d2b2b0e1a48e37d95618d02f6e71d947bc614d94e5c0` | LP1 | 0/pass | 0:03.97 | 3998928 | 0 |
| `AspisRelationBytes` | `0d3f2916b09449865abf6f78761d0fc73665dd4da025d19e1e42853adbb4f37d` | LP1 | 0/pass | 0:02.17 | 3972340 | 0 |
| `AspisPairingRawRefine` | `8ff785f630a231fe4a57ada9d4a81b44396f9fdb44b029f471618d1685f46504` | LP1 | 0/pass | 0:05.53 | 3209124 | 0 |
| `AspisCanonicalDotRefine` | `668e42dbfb5788290cbee4d09db19b1c63c94689113011eb7367dca4d069292e` | LP1 | 0/pass | 0:02.18 | 3139768 | 0 |
| `AspisPairingChecksRefine` | `a8e2b9fe9c08a4c5ba1d790141841323b5f4edb433530cf4872474d11bcb0711` | LP1 | 0/pass | 0:02.55 | 3131620 | 0 |
| `AspisDotSequenceRefine` | `a992a1d2fbdcbb5899dcee3e93f671eaead34e276f8a4a3254845e2e953d7287` | LP1 | 0/pass | 0:01.62 | 3134404 | 0 |
| `AspisKDotRefine` | `f49d5a0390725f669316a548e9220aaa48bb1469d70c1d1e1a5a52124e0469e4` | LP1 | 0/pass | 0:01.64 | 3140508 | 0 |
| `AspisEDotBoundaryRefine` | `fc304f69ec008def86018e2c9de9266ae920847ea6b612e6831062c60a6ecdbb` | LP1 | 0/pass | 0:01.80 | 3125008 | 0 |
| `AspisAccumulatorErrors` | `00866c0dc90195a696f48529de8a6ceeefed0c4ce80b6decf96be8b8ce4f2a30` | LP1 | 0/pass | 0:01.62 | 3140784 | 0 |
| `AspisEDotRefine` | `2113a19ad1855f35dca0212b6728092a3597c7243e9fcd09cf4d7dd90f86e626` | LP1 | 0/pass | 0:02.00 | 3145208 | 0 |
| `AspisFastMulBoundFinding` | `71bc4eee67cfbe9022c8104ccc4d927269161a07abcf667ff623623f75ee57ee` | LP1 | 0/pass | 0:01.45 | 3107484 | 0 |
| `AspisFastPairingRefine` | `902c480562d92ea5a03365f08f8c7d5bb0df8d337f2e8d6cdbcce2f676f9abd7` | LP1 | 0/pass | 0:01.64 | 3135608 | 0 |
| `AspisPreparedDot` | `7f831a55bd15ae12797537530005290adaead14fc53478493ef64a3ec07358ab` | LP1 | 0/pass | 0:04.26 | 3992568 | 0 |
| `AspisPreparedClaim` | `a83b72065f8609954195e0d4c5fa571f03353c53b5d05277534883caa8e25570` | LP1 | 0/pass | 0:03.51 | 3992132 | 0 |
| `AspisDig` | `1a8f94f563a791b2958646c341db7bcfc77700131b17d0bae8d6f464cc411aab` | LP1 | 0/pass | 0:02.14 | 2737376 | 0 |
| `AspisPreparedValues` | `1f9a2d24e7fc322b52963daed4a0173eea88b361994af9707d97940db57571ef` | LP1 | 0/pass | 0:04.11 | 4005464 | 0 |
| `AspisDigSamplerDecode` | `436cb24158ade14900888c71c97dd8a275c474be50ce12e003186e338f9d865c` | LP1 | 0/pass | 0:02.88 | 3124836 | 0 |
| `AspisDigDivision` | `5aa5e7dd165486f5bd3b4cf778ef1ed1321d4eff021a87ee5070c0f954e66ea9` | LP1 | 0/pass | 0:02.20 | 3133876 | 0 |
| `AspisDigDivisionSource` | `ea5da10a91b5f1bf21f423aea6ec725dc9a1254f1601e37989e2780f405fac85` | LP1 | 0/pass | 0:01.77 | 3124588 | 0 |
| `AspisDigSamplerBounds` | `61757d376c0b054d5015fd7bc3eaadf4daf52de5c96e7b3be377d6344aec1d74` | LP1 | 0/pass | 0:01.47 | 3114628 | 0 |
| `AspisDigDivisionLoop` | `b7b3e6f3c42b7b7d0119054a5b55fd124baf1938961b850b7192e096222aaeec` | LP1 | 0/pass | 0:01.63 | 3126032 | 0 |
| `AspisDigDivisionRank` | `57ca25a66eb118548bb1a05d170fabc6043ddb6880054f83b4f455405a092dc0` | LP1 | 0/pass | 0:03.90 | 3143776 | 0 |
| `AspisDigWords` | `61d53bc64251f285cab4c9d585fd1e0f87bfbf3fad57ce9d32136e37c27edbb3` | LP1 | 0/pass | 0:01.85 | 3135220 | 0 |
| `AspisDigDigitLoops` | `806124d1721b70d97d8b7da743fb2b6309a5f8b3c15e636668e2459166727836` | LP1 | 0/pass | 0:02.04 | 3132340 | 0 |
| `AspisDigWordRank` | `fbc4c9f7837eca6db16a64a80092cb1c1ec972d4d8a764f6d5a53b7b134f8988` | LP1 | 0/pass | 0:02.74 | 3155676 | 0 |
| `AspisDigSamplerValues` | `5af68982a148adb6bf824da54fd47d00cb88d5e50c0bda6aa7b99ab3923efdb7` | — | —/blocked | — | — | — |
| `AspisDigGammaArithmetic` | `3407bf5ccc02b84e564fb27c41351f57c80ce8b9cc28ab3f1def452ea03fb513` | LP1 | 0/pass | 0:01.84 | 3127004 | 0 |
| `AspisDigCarry` | `e62e1716d5e16c184c3b220f2d989dbd4eb3d9493c07e475bffaa44720b90264` | — | —/blocked | — | — | — |
| `AspisDigCarryRank` | `2524ecbbbad00f299c25fe097be0257c6612f2aecf9763445a6388e80ae9345e` | — | —/blocked | — | — | — |
| `AspisDigGamma` | `710cb125e87ba127ff345af11b437911264807938de647cba63aee0142cf1dff` | — | —/blocked | — | — | — |
| `AspisDigBridge` | `31403664fdd471bfdc3aa7160783df2b29f02a634be53bc3ae38dd98334bf5f2` | LP1 | 0/pass | 0:01.50 | 2750988 | 0 |
| `AspisDigTranscript` | `8dd4cc13909b5e6aa06ec044bb06d6a49f67d1468545c4b3cf43569859ec669e` | — | —/blocked | — | — | — |
| `AspisDigFrames` | `1db08d76f5f55cb2cc06c68cfa80f24197462b0d4e33a85206acfbb7f0667a40` | — | —/blocked | — | — | — |
| `AspisDigSamplingSource` | `6c6c20eb92de6ca044ab36b90e41403ed331c4f040446dab8d67d90ee2890696` | — | —/blocked | — | — | — |
| `AspisDigScalarValues` | `0fd1f6f8518b027a15c9ac925cd89e5a4a03690affb35bd884e5229392cb910d` | — | —/blocked | — | — | — |
| `AspisDigScalarModel` | `50f8e06795340d8a3722bfc5ce07c691b9cfcabe120b823556bd29c24a043bc8` | — | —/blocked | — | — | — |
| `AspisSamplerCanonical` | `7ca3902fc30be638ae8f912c016a611daa4840e9965a1bd44b61863660cbba52` | — | —/blocked | — | — | — |
| `contracts.CoreArraySliceOps_sliceArrayEq` | `5bfdb2099f893a989372e82aa5a3e44f8a0db54f8a07c7e851b42db91a9674af` | LP1 | 1/failed | 0:01.31 | 2717048 | 0 |
| `contracts.CoreArraySliceOps_sliceArrayNe` | `f7b98a9ff2e9d8b9fafe36314f9542053a78365b53cf2f6daf99fb0ba85b5916` | LP1 | 0/pass | 0:01.63 | 2725360 | 0 |
| `AspisParserBytes` | `0b701f6fb940462df0559f883e6bb0782b2cfc768cfb942d880ec24a915c66a9` | — | —/blocked | — | — | — |
| `AspisParserScalar` | `cb56fba3d97589e8b8ae42b5817dd062b86acbb695b15b50285a405217330aff` | LP1 | 0/pass | 0:01.31 | 2727412 | 0 |
| `AspisParserHeader` | `b049175ebcbed300df99e6179ba08a45d99d938fe14537f2c409f35f538d83f5` | — | —/blocked | — | — | — |
| `AspisAdapterScan` | `4487dea247a2e344ea844b1550bb8d830055e59e4d59958d328d63190a39b306` | — | —/blocked | — | — | — |
| `AspisAdapterEmit` | `704e11bd6bd76f712a375b66ded92e358821936e9b6a4601b1426874acff6911` | — | —/blocked | — | — | — |
| `AspisAdapterStatement` | `f3eb860a1673076a66204255ff430e99e078dec79f1d24f39c55bc213364c101` | — | —/blocked | — | — | — |
| `AspisAdapterValidate` | `44f5ae4c32ab287c88d420c3c569e1757dfb3b3efa3212e815824372d4fa006a` | — | —/blocked | — | — | — |
| `AspisAdapterSuccess` | `b264e36ffb886678e3493c0ba28a6cd5a473ae06a8a2186e583d86bc9ffba65c` | — | —/blocked | — | — | — |
| `AspisAdapterDecodeAccounts` | `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d` | — | —/blocked | — | — | — |
| `AspisAdapterAuthentication` | `073147de91ef7b5b425c74f4d9aa28c7efe52b474fd0b9157f3f047781eecd8c` | — | —/blocked | — | — | — |
| `AspisAdapterEntry` | `5d339a13b64635e9e07790b29c3105268b96656912a5792cfd7aced77e198d27` | — | —/blocked | — | — | — |
| `AspisAdapterDeployment` | `9c8aa90117d38aa0423bf977dd2cf3678b0752ad74d7a5255ef5c638e358b211` | — | —/blocked | — | — | — |
| `AspisAdapterAuthenticationSource` | `621ff4e24aa7871cacc65a9492c25e42389634f0923c8520f09e6c3fc9f53639` | — | —/blocked | — | — | — |
| `AspisAdapterDeploymentEntry` | `aea99ab3453857fdbcba458d06e1be843220543dd829a3039532070ab34b9edf` | — | —/blocked | — | — | — |
| `AspisAdapterE1d` | `6f900179eb5fc7f71d5e5499cab511f8cb9ebd9441bd39a8719893fc9fff878f` | — | —/blocked | — | — | — |
| `contracts.S2TrustedSdkBorrow_tryBorrowData` | `b564c1edbaab4d1bc50651cc4eacf0e37ee2d3025a23b7923b5f890e96bd212c` | LP1 | 0/pass | 0:01.29 | 2724224 | 0 |
| `contracts.S2TrustedSdkBorrow_refDeref` | `d7ed2f944195cd850a69d7d56448d41609974bb9799463b16f35b4070c872968` | LP1 | 0/pass | 0:01.24 | 2723948 | 0 |
| `contracts.SdkTypeModels_pubkeyEq` | `03cf4caea6630829639454e30cc14830dfa84ce2929665c97ab20e6257ecc72f` | LP1 | 0/pass | 0:01.25 | 2724520 | 0 |
| `AspisAdapterSnapshot` | `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d` | — | —/blocked | — | — | — |
| `AspisAdapterRegistry` | `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836` | — | —/blocked | — | — | — |
| `AspisAdapterPoolIdentity` | `d6da71f838b46af09e096a661ec0f704aa0b5018aa69dca808ed0ffaa0874590` | — | —/blocked | — | — | — |
| `AspisAdapterRuntimeE1d` | `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6` | — | —/blocked | — | — | — |
| `contracts.S2TrustedSdkBorrow_entryDomain` | `77efbf80a7efe9aba40c1e5076b0802db8744e3fb020423ca5c0c6ecd0b5f66f` | LP1 | 0/pass | 0:01.68 | 2724288 | 0 |
| `AspisAdapterRuntimeE1dS2Entry` | `7dc4fba38f7ed7ab4b05583d6d7f1e9261e21fd8b65ceaacf1d0d0fd6487da1f` | — | —/blocked | — | — | — |
| `AspisP1AccRound7VerifierAudit` | `37a67b1f22e1eed086d89b0b3a5ddc833c0bea512b8c36f343b724559404f698` | — | —/blocked | — | — | — |
| `AspisCodecIndex` | `117a5e8f4ff81caa94084f31ef37a4d2fa8fdb8316cc30001f24490dbd39a80d` | LP1 | 0/pass | 0:01.34 | 2716320 | 0 |
| `AspisCodecEncodeStep` | `90696a4bc5532e52857c3158eb8a20e674597f1a0ff6c827cdb27c2d1c94919e` | LP1 | 0/pass | 0:02.46 | 3953184 | 0 |
| `AspisCodecEncode` | `f8e658bd30e556d0704fae5c45eeb4dec8c5c6166533ceac918ce418579237f7` | LP1 | 0/pass | 0:02.77 | 3967872 | 0 |
| `AspisCodecRoundtrip` | `8c5d8cdc13febd8939432b2e723926be20e28618ffb1c5e1cbaa2d9714739464` | LP1 | 0/pass | 0:03.03 | 3957108 | 0 |
| `AspisCodecWideBytes` | `a3e5ae45516cc7af55686324f94757d88c59f72c76e233530d1a46d05ace18d9` | — | —/blocked | — | — | — |
| `AspisCodecClaims` | `10b1fc2b84223a7c6468347baaf70ed20d04aa1ea59350baa609f1cb7f6d52de` | — | —/blocked | — | — | — |
| `AspisCodecDecodePair` | `8195fb604380ad5e71afbdc1c28c3c46ff7a136ec11035254a0c673a5704b66a` | — | —/blocked | — | — | — |
| `AspisCodecComplete` | `37e4f95a9d9c72d597f56ad510d0375d9ff9e8731e9e61784eaceb5571683372` | — | —/blocked | — | — | — |
| `AspisParserRanges` | `a19918935fcb78a821186fe6994ad5b00dcd0424a696f97099f70627e9f7c166` | — | —/blocked | — | — | — |
| `AspisParserChunkLoops` | `f3f5412574de0603e11298c23721313194efddb9d5c6692dc9a3c2e2b2a650f1` | — | —/blocked | — | — | — |
| `AspisParserRangeLoops` | `fcca61e6d5c0b588cc5fa6d4a9200b62f18ef331f90c88d7fd978e7062679988` | — | —/blocked | — | — | — |
| `AspisParserControl` | `1fce09de924b502337dbc88948ddd4e274e5642748469730a62328af1dcb54ec` | — | —/blocked | — | — | — |
| `AspisParserChunks` | `d2453405bb05b19b5ba3a53eb7c3897a3bd3d182c8f716156a791f94f6f06097` | — | —/blocked | — | — | — |
| `AspisParserCodecJoins` | `fa389e1729c35dc79a44a00fa1caa283e67e73ae8175f47da56262b9fe20984b` | — | —/blocked | — | — | — |
| `AspisParserSlices` | `f7e972e84bf5768270c905695f8e6e323ce24e887afe2c00873e8cdacda2d80d` | — | —/blocked | — | — | — |
| `AspisParserBase` | `731e6fdb3821f8f668664452857698643d8c77edb804a5b5fcf0bf6d9efc727a` | — | —/blocked | — | — | — |
| `AspisParserSlots` | `011516a0acc48ffd528c32619a582d50db3d22d7702146eb8da1da67f413460c` | — | —/blocked | — | — | — |
| `AspisParserOpenings` | `978e7ceca7d08e4d3475da7d77c03c176a4f3115a15154856f2d5dec341e28ba` | — | —/blocked | — | — | — |
| `AspisParserLayout` | `969d6509dc7f8e7156df4f10d17b4648456245b1dc264f450ecf5e8c78908d6b` | LP1 | 0/pass | 0:01.62 | 2731188 | 0 |
| `AspisParserScan` | `59580198bcbe7617eedc2fdb2ca276378a272eed51f7bf41541e3b715d53d379` | — | —/blocked | — | — | — |
| `AspisParserAdmission` | `fd67ccbc3f6ec6a7658d8b5234d057d049578c00903858475dfa37d46e886db3` | — | —/blocked | — | — | — |
| `AspisCodecParserFacts` | `c0045e3942a0fcf42fdd6035a89134f85d1f45d60d3f1a0d0e485b22c2852619` | — | —/blocked | — | — | — |
| `AspisCodecParserComposition` | `b9f462c3e294d4c8994d0480a40401ae329effa021a297652e51f057d946db3a` | — | —/blocked | — | — | — |
| `AspisParserSummed` | `a7fc8dc84253734abe2c4b2e0f02e86528597817c14f6adc2a09fbba580351de` | — | —/blocked | — | — | — |
| `AspisParserExpandValues` | `5d0723abfe041de603204b4bec38cd24aae1bbd44beb74d5c6110b53cac84780` | — | —/blocked | — | — | — |
| `AspisParserCanonicalJoin` | `48c4a6be5adda416246b2746e1668ccc29b8573050f3a63f325735c657ca97ae` | — | —/blocked | — | — | — |
| `AspisParserFieldValidation` | `4ca9b14ae3042b9491cec94f6f8339d19fd41700ce643dbe68b4254f156ad5cd` | — | —/blocked | — | — | — |
| `AspisParserPaddedCanonical` | `36583cab2842a67c335774d94045e3c2379524f63cd97cf891b18ac43622e42c` | — | —/blocked | — | — | — |
| `AspisParserExpandedValidation` | `0cda17c21065621262dd5fe3d22a618fd919597d5a2f62055eee5070e36e37c1` | — | —/blocked | — | — | — |
| `AspisParserSemanticWrites` | `2b0ac3e8fd9e29a97b43c4c20669bb0bb9d5457d831c4d7150185362bf52bd19` | — | —/blocked | — | — | — |
| `AspisParserSemanticStep` | `36c9b48d7693f82ee16298327eabeb68083aab16b5415a12ac1b95e274cd5bf2` | — | —/blocked | — | — | — |
| `AspisParserRowShapes` | `f571421f15d06b6de074b88296296748f6ed7043eb4a3c9bdb13647acec6ac63` | — | —/blocked | — | — | — |
| `AspisParserSemanticRow` | `4d2f270a79d92974d3bb746db13eb509a7bab153b3f1377b34ef1309a559b864` | — | —/blocked | — | — | — |
| `AspisParserSemanticDomains` | `c5775b1848d5309e10967c762e55c225f590c8df76a22972448178f36ffa520f` | — | —/blocked | — | — | — |
| `AspisParserSemanticRoot` | `fa3f33ae4ccc6db552d4babce557334baa3f5f1413c2070268db73e6addfc363` | — | —/blocked | — | — | — |
| `AspisParserSemanticInvariant` | `957badbe652a93ea16e6143dfc04998f1f41e3cab6863d7cfee03a5a68e0ce9c` | — | —/blocked | — | — | — |
| `AspisParserSemanticLoop` | `35f826b5be0aff412e0bdbe374fc2d3fd13f744bc9c32ca9d15e93dce4078ba0` | — | —/blocked | — | — | — |
| `AspisParserSemanticFrames` | `ecfabb0345fb5fd70072b5e313da2d3a708736e63bd5857aeea5110cca42e132` | — | —/blocked | — | — | — |
| `AspisParserModelRows` | `9431f49857446c8d7665e50fc8547b855be137570fc1de9ef14f1434e4d5a763` | — | —/blocked | — | — | — |
| `AspisParserSemanticCollection` | `7bad83d3fb5e658c9fb2f789b26aaf151d9b0adf6e032db2734a96cf2c7a443f` | — | —/blocked | — | — | — |
| `AspisParserRecordAt` | `f0606dc2995eca04f69c4604c052d9e9bee70791c5b1b8b83b46ceea50327323` | — | —/blocked | — | — | — |
| `AspisParserRecordFraming` | `46d88294f46af2c3451dbf01c6a2a4ac0f95396df151a8758279e31d6fbb8126` | — | —/blocked | — | — | — |
| `AspisParserRecordBridge` | `5f454f1d417d55055353230dca955ddd46f4792b6012e7c61110b3e5090c09b8` | — | —/blocked | — | — | — |
| `AspisParserPrefixChain` | `6f3e3737e155ed293e2b4c267242c1f02f6f07bd0e809f7518b243850b25d1a5` | — | —/blocked | — | — | — |
| `AspisParserPrefixChecks` | `0aa017dee96d334d956a111df8b6540c9c81ba07de251887738909b70876ac39` | — | —/blocked | — | — | — |
| `AspisParserSemanticJoin` | `d50220ab629053cc11292eeb2a919f087c2ac38b036d6a1bb50131e112798805` | — | —/blocked | — | — | — |
| `AspisParserPrefixResult` | `18860e291b73d84c1a1d988572c52cbeeacdc2885a9be187d5a82ea977396e2b` | — | —/blocked | — | — | — |
| `AspisParserModelSlice` | `2f7667280f05ccd579470364981e981df5e5910d1700ff3e7c0d71d13d1fda36` | — | —/blocked | — | — | — |
| `AspisParserSemanticRefine` | `8b1309af6a1acd6dd3da05ccf2ec3914e5c777bdeccf8aa3ba3f666888cdcb96` | — | —/blocked | — | — | — |
| `AspisParserWideView` | `adc1214e2d60754ec40e345392b46e08d116a32b8f5582098dbd6eb2b63348a9` | — | —/blocked | — | — | — |
| `AspisParserPackedPath` | `954977c7b9324a1bec8a6e880eb546d08c1cb3085e44bd0c7d88836dc9449803` | — | —/blocked | — | — | — |
| `AspisParserAllocation` | `141b00a9b111248114f4cd44996dd83e9ed8499fcc2cb198cc74061c2f3e5705` | — | —/blocked | — | — | — |
| `AspisParserPackedResults` | `e4ff6b2de5e6e2a5938d1cf92d160914885c4ebeddbeb031239f8305ed04b456` | — | —/blocked | — | — | — |
| `AspisParserBufferJoin` | `7c2745250d12dae3d7851424502a58316363323c8592aa3d3a01018700045ee3` | — | —/blocked | — | — | — |
| `AspisParserBufferedPath` | `26877a6f221a6fb90076001f8b493276d8f5c5f5ffaea8b5fb7bb3eee5fd9b35` | — | —/blocked | — | — | — |
| `AspisParserPrepareFactor` | `850f1b3c19bc23636119962b756be65ec9aa4277cb656c4e3dfcc475841c4671` | — | —/blocked | — | — | — |
| `AspisParserPrepareHandoff` | `1bde8287f37f86ed054271a8dfe7e1e5e8accdbee73d49ab4242c27a0bd0b793` | — | —/blocked | — | — | — |
| `AspisParserPrepareStages` | `1397e7324c61b21e2b7cb2176e21d066702f8772ad23af2694d10b8859a8b389` | — | —/blocked | — | — | — |
| `AspisParserRound9Audit` | `815c1d5f33c345ac7682b6fb29954766e02db0fa814918e59bb66a3890cb8d67` | — | —/blocked | — | — | — |
| `AspisParserAllocatedCut` | `b98b54c249b62023c7794dcfa67b097f3dfd55c2cd1e25dd9727b4c97aff464e` | — | —/blocked | — | — | — |
| `AspisParserPrepareComposition` | `0f6a80d8f0dac4c0fa02cad38033737cec842825c1e9210c7fade29d2a5ded7f` | — | —/blocked | — | — | — |
| `AspisAcceptanceStages` | `df55f6ebe2abed824af39887f15ecc41276bfe4203f427be3d40cd40ead0f943` | — | —/blocked | — | — | — |
| `AspisAcceptanceParserCut` | `edfa5a5466be0cee037f45d0613cd7befb5427c726ba125e004835dc40d2b9a2` | — | —/blocked | — | — | — |
| `AspisAcceptanceFinalStages` | `590558aa0222e0115f94de84eb1e380378aef930d597c70c4df666efaf87d7c5` | — | —/blocked | — | — | — |
| `AspisAcceptanceNativeCuts` | `cd7f9b1e7d2d047cdaf83c7735beacfe6c0cef26037650c9ba6230b081ba19d8` | — | —/blocked | — | — | — |
| `AspisAcceptanceSemanticCut` | `81a0471ded1d26a76ba3798e450e4880f8c39162ae0ec93eca050f8e6273526c` | — | —/blocked | — | — | — |
| `AspisDigFinalRows` | `dff91e5c3ab7f43917c1355f3f692382110bb0d63d2102ae53ca598468c7f2bc` | — | —/blocked | — | — | — |
| `AspisDigOperations` | `2e2669919d994fadbedaa2406894766306dbd4b60fad8444cc2654c6c49d7ce8` | — | —/blocked | — | — | — |
| `AspisDigMsgs` | `9d0a073a682a1e9e5b0b0bfd2a43de3b8d968f1dbb92092c2d10bc9f1629b21e` | — | —/blocked | — | — | — |
| `AspisDigMsgsAlignment` | `29d2fd1d711b802767a34e56618f0a4528f30a4e4e3b09b176759d3a6c616b94` | — | —/blocked | — | — | — |
| `AspisDigMsgsSuppliers` | `0aa104f4bfd7b2e2b624aee631c7b263c0c8fb5d59b48bfd5fff40b17d4330eb` | — | —/blocked | — | — | — |
| `AspisDigMsgsClaims` | `e7ad24a2310a5c0d069b51f7f405b247223cc895c04f374d2e2b192a194da723` | — | —/blocked | — | — | — |
| `AspisDigMsgsParser` | `55794492eb4f601e185214cef16476d3f175995bee46cef13e4a873294fc311a` | — | —/blocked | — | — | — |
| `AspisJoinParserBounds` | `519fc3330a6759c0cc02512bb6ebe9b0783d9565315a71844b3374f6f0a21cd7` | — | —/blocked | — | — | — |
| `AspisRelationPolynomial` | `3b2f09c8b7f7c69be34a7306e4a6aea49260194a2fad9772f330ec567298c4a1` | — | —/blocked | — | — | — |
| `AspisRelationEquality` | `df85d0d6beb91caf427a456354fe2c1f6eb7ab20eabcf2f1c3ad88b1a6e95971` | LP1 | 0/pass | 0:01.81 | 3116784 | 0 |
| `AspisRelationRound` | `f9ce96dca79db26f92781b399061d4ea4bfe5f04cdc5c6212a9214bb6d74d1b2` | — | —/blocked | — | — | — |
| `AspisPolynomialInstances` | `031952b903277cdfc3eabb9886c2425603390b9c7a0dc9b74d43d1c1b8aa13b2` | — | —/blocked | — | — | — |
| `AspisPreparedModelData` | `8bda1164cf1d38d7040b3f87c3e96a7ee9a0330905de42e3ab6575087b6e162c` | — | —/blocked | — | — | — |
| `AspisPreparedModelBridge` | `d49b29fab2ef18d283281725ee55f672e658b207518869c340902217640592ec` | — | —/blocked | — | — | — |
| `AspisDigMsgsRelation` | `40c6ba9e6beb24b0be046ba609d3d3bd567920d4e33e754dbef20710d777d567` | — | —/blocked | — | — | — |
| `AspisSemanticPublic` | `e51440be25a602f3b3c609e88101c8ce52a71c9704fdd874362c5b4afcdac12d` | — | —/blocked | — | — | — |
| `AspisJoinInterface` | `31414d0e5129af5c32ea56709279cca99838d317510825c76fd11fb6ba62260a` | — | —/blocked | — | — | — |
| `AspisAcceptanceJoin` | `de124257c4b454a7b98f611e042632e29486cf7a34bd8378f04423b68c902e64` | — | —/blocked | — | — | — |
| `contracts.RuntimeSha256Value_digest` | `965b8c1766cf6c6110295c576914af9cecf801406fa6e561b6cd168d21b60db8` | LP1 | 0/pass | 0:02.02 | 2726100 | 0 |
| `AspisDigRuntime` | `c0fde4621b6eed8c973748303937b67ccaef7e960cfcaebb8e1ab87308b56041` | — | —/blocked | — | — | — |
| `AspisStage2Entry` | `9cb73507378647beafa1b96edf95a13ac5c578965998e4b19c45213aaf89b180` | — | —/blocked | — | — | — |
| `AspisStage2ObservationLaw` | `09073ce9e10e72fb0652e90ac6a639514a9ace1fa7a16ff21f81e4378712b37e` | — | —/blocked | — | — | — |
| `AspisDigOracleDomain` | `88323c08daca10f1d8142d48e06b1a3ce76ff2291beaf01f0ba672881c3b663f` | — | —/blocked | — | — | — |
| `AspisDigSchedule` | `1c6a09239f3df44dcebb71377292cde2b17a877e8ae7a812fb440839324d996d` | — | —/blocked | — | — | — |
| `AspisDigScheduleRun` | `5894be1084ba94375d270bb7cded12674f8fbb0e4a5f1c8b2716a2f51fab2fd7` | — | —/blocked | — | — | — |
| `AspisDigLengthDomain` | `bc1396385a7beb27c0bd71200efd46f12d26409cd82cd067ed17914d00cbaf97` | — | —/blocked | — | — | — |
| `AspisDigExtension` | `20c8bb39a4c0d1fc5f4a41b1815610377befb5b906f8a69d8a93f236acd714b1` | — | —/blocked | — | — | — |
| `AspisDigTransport` | `c3cf3ab4397e39a071b3c0ae092e3dce6127765ee4ab8a3a4fc5c3c1e96378d3` | — | —/blocked | — | — | — |
| `AspisR33Correspondence` | `7dab8c86680d708782e23c98abee60178abc3d94bd0650e37a467b2267874bfd` | — | —/blocked | — | — | — |
| `AspisJoinModelBridge` | `7b97b7b3ed84b8860fbf2e5fa1fa679fe0724241a1ff7df5bf28213d73639cbf` | — | —/blocked | — | — | — |
| `AspisStage2Observed` | `8a4796487ca3c585e63891bc952a1a2a52e863b635d3edfc8aaea9a496dc3884` | — | —/blocked | — | — | — |
| `AspisStage2Transport` | `c6fc7dc4e87cbda3326039ff9a65a783b62ba325fdf44f4403ce339a9a36fa64` | — | —/blocked | — | — | — |
| `AspisJoinRound13Audit` | `a7876965acad7d8bd14e1e31d0cb1a1a7f724729612b887ba3b751745b7f1c91` | — | —/blocked | — | — | — |
| `AspisJoinRound14Audit` | `4b74899f1bf3ad7c513e15c1f0e364101deb84e2bd4764badfa10efca923603d` | — | —/blocked | — | — | — |
| `AspisGeometryScalar` | `ae67e27149d97cd8f647bb6fed17e5d0a3aa7a12b6e1e7f668587e0907bb4e8c` | LP1 | 0/pass | 0:01.75 | 3120900 | 0 |
| `AspisGeometryNoWrap` | `6fe080669985cace72d1adef0cb707e98bb1a5d37d2a5ca6e6b6dc428f458b68` | LP1 | 0/pass | 0:02.75 | 3113300 | 0 |
| `AspisFinalRange` | `406791035c99905b2fe675e474fbe6ac16e4597d7136e69d00050e21e5aad2ad` | LP1 | 0/pass | 0:01.50 | 3108496 | 0 |
| `AspisFinalEqualityStep` | `a2275ac08ae65ebbdb52cfbd55d9cba42526dcdec0977d44633f30fc0a936d09` | LP1 | 0/pass | 0:01.88 | 3128220 | 0 |
| `AspisFinalEqualityAlgebra` | `fa955d1efc34846172019cf62560b7700af38b55f86b9b6c9cdbf32ac7add964` | LP1 | 0/pass | 0:01.46 | 2193620 | 0 |
| `AspisFinalEqualityLoop` | `6a36cdd7b2412865815f72a84700065fad40844c897c487ffa61862f030f6788` | LP1 | 0/pass | 0:01.94 | 3139580 | 0 |
| `AspisFinalEqualityStage` | `9f015b802ce2e803b76ccceabc992bbd7bf70309e1164b3530466dfab872b2c2` | LP1 | 0/pass | 0:02.12 | 3134596 | 0 |
| `AspisFinalEqualityOuter` | `51f6420188aa7071462a3b9bb5e02362685621a503f961304fc57a479f630b8a` | LP1 | 0/pass | 0:02.16 | 3134756 | 0 |
| `AspisFinalEqualityDigits` | `db2c5ea8cb9685f7fb55a04785354d15f166b2c14be3b570f70d6712faa180d7` | LP1 | 0/pass | 0:04.31 | 3134432 | 0 |
| `AspisFinalEquality` | `729ff87fb38da562428addbce2bb22ef1c2fd4f5af3813ce2b7a718dec2ee76d` | LP1 | 0/pass | 0:01.62 | 3129324 | 0 |
| `AspisWeightsDigitDot` | `9b67748418ee8ce786a1b72b9bce206d0e364a8b871266f32fdbf163eb6ae069` | LP1 | 0/pass | 0:02.05 | 3155744 | 0 |
| `AspisWeightsRowProduct` | `e44f3761fa47150ab9d77dc885e1e9caec0011a7f823ff95c72d2ede40c2d5fb` | LP1 | 0/pass | 0:04.39 | 3146716 | 0 |
| `AspisPreparedMulRefine` | `6e560ca608ebeb4c95e3efbd044972bdb856e8d8614196c598ab7f14a882b732` | LP1 | 0/pass | 0:01.71 | 3119088 | 0 |
| `AspisPreparedInvariantRefine` | `e0680576c5ba8092b575839a4f0845e3c04c447159070eb9a4a6d823893fba06` | LP1 | 0/pass | 0:01.58 | 3112744 | 0 |
| `AspisChannelReconstructRefine` | `6c74d1dd8709c351a30dc0db08d5cc86bb41f8aaef2c725f1dfa47afa1442d6b` | LP1 | 0/pass | 0:02.85 | 3118876 | 0 |
| `AspisChannelExecute` | `4b1eb75d51df11e5257acb964f1847c04ba947fe746d47742848cd2316e8a55c` | LP1 | 0/pass | 0:13.38 | 3133756 | 0 |
| `AspisChannelAccumulateRefine` | `809e301dd900faa7c3c58588e9f306b5a0beec4713cb3810a7fc6a7a25ed4cb9` | LP1 | 0/pass | 0:03.17 | 3138872 | 0 |
| `AspisSmallDotRefine` | `e11bac34f2719ed5c6cc62e76400535ecc8afcae86579e697a37d54a4d444a13` | LP1 | 0/pass | 0:07.66 | 3161984 | 0 |
| `AspisWideArithmeticRefine` | `00c254a2cad20e6410aa8d0fa46b00136ec16338e4319865cf28e8fb32fadc0b` | LP1 | 0/pass | 0:03.61 | 3138124 | 0 |
| `AspisWeightsScalarUnroll` | `328e37597e84756c029fcb95a5dc809ce359de955faead466a8446a970c7fda7` | LP1 | 0/pass | 0:02.35 | 3130388 | 0 |
| `AspisWeightsTensorFactors` | `edc0f3225abaf8ecda7966297ab463f6fe63eb2f0a7a5c73b28c4a5619842140` | LP1 | 0/pass | 0:01.93 | 3477004 | 0 |
| `AspisWeightsFiveFactorBridge` | `f7eca7ebca29a1fecf851bd86341564b1789aa4866d320781f41b8e73549bbb0` | LP1 | 0/pass | 0:01.77 | 3462352 | 0 |
| `AspisWeightsScalarRefine` | `4e116f6d0ad76a5882a4778598ba1ab50aef1b3d3d68dd49055171046b054612` | LP1 | 0/pass | 0:03.24 | 3985736 | 0 |
| `AspisWeightsPermDot` | `a6b54f26bd5f11ceb572f64a3eddec0a2bed491c6c29906b7e357853e29f3fc2` | LP1 | 0/pass | 0:03.23 | 3151080 | 0 |
| `AspisWeightsScalarArray` | `340e41cea9b4e24c884c6998b7517228b817e240d4d8d5151403ba8187010146` | LP1 | 0/pass | 0:04.45 | 3995144 | 0 |
| `AspisWeightsProductRows` | `213a5666a969e6a8d44875a10781450d72cbde890e8e098681126cfbfa4e252c` | LP1 | 0/pass | 0:02.89 | 4010536 | 0 |
| `AspisWeightsPointShape` | `0479774c2785c0245b527f16fa629caf34f2e9047f6a05e31b6304653f23b433` | — | —/blocked | — | — | — |
| `AspisWeightsSuccessor` | `527ddebdd4ccbbc627712d0ef119fd8d52ea9391e96cf22029b52cea39b71403` | — | —/blocked | — | — | — |
| `AspisWeightsStatementPoints` | `5c43de05e461751be1224515693669a19341aad38a5254d4608c2e607abfe3f8` | — | —/blocked | — | — | — |
| `AspisWeightsFactorState` | `bc93fca2ca7bf4531b60d5b90ac4ce107965896fa77cf2a4fc0e72a89c935d62` | — | —/blocked | — | — | — |
| `AspisWeightsPointConstructor` | `0e695ac7a2c8601bd20bae97f55455a6535d5c3a09760ccdcf8b9f296dfd9e5c` | — | —/blocked | — | — | — |
| `AspisWeightsPointRows` | `be5cdc56e111c74387946011f3c069a02df025428b3ce888b1984bb88fdcaa4d` | — | —/blocked | — | — | — |
| `AspisWeightsCircleShape` | `262857da3718537294f51a841b84a0570377aa71956012d9c9e219ca1e918b79` | LP1 | 0/pass | 0:01.58 | 3469352 | 0 |
| `AspisWeightsLineConstructor` | `5fcacf46e8f2683eca23bc4a195b5904bd6e7cbad3fa2ba2e2736f509e07baea` | — | —/blocked | — | — | — |
| `AspisWeightsCircleConstructor` | `62771310cf33c6bee0e94e0951f47f74e79279fdc2d0ee93c60a41dc8a2f4c69` | — | —/blocked | — | — | — |
| `AspisWeightsCircleRows` | `2738264e283a24fecfcc223f744bed40d5936471ef00116aadfa5e1eac4663af` | — | —/blocked | — | — | — |
| `AspisWeightsNew` | `fae9f0a0aaffcb204099d13c85c8944d0943e6bf74766ac57480868b29658940` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTableBase` | `983a14668cf636c5b7ee1a6cd2a6b4cc3bdd69ebc62272d5ef44fcc6104cc5a8` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable0` | `f19f0ea14fe9d787ec35ac144c2b71c1613f1299ec462f89a8ef8d65eb77020a` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable1` | `949d6f18a2e975dd8bbe23804a20fef2687d4a6b52b2d75d830489ce2f406498` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable2` | `4f17ae30fb1a23412a8d26d6e9f51ffb3413285cf29109743ddba3ffad950e95` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable3` | `ae736b9272cae2552c619ce306b571b7c43be69a1a365b7f71e60e1c3e3fc922` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable4` | `c5c37e61162adbe5ffee0dbebd8fcee8cdc95abf0ac0891f0fd618d50dfa5a25` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable5` | `22c85e2f0aa59baa5ce42d4b55f61fd8119fae87eb65dfb29eaea10f350e4a42` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable6` | `b1f9b1d603df26ccf0ed7c10953cc6e97371be04f68a1233cef49167ad927fa3` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveTable7` | `64784c4c803b5f87c528994f1e6d44c1a444e859b0f631360da55dbde9a47336` | — | —/blocked | — | — | — |
| `AspisWeightsTensorBridge` | `5298dbc45719088b907993e6be5f2a48d27d149184a85535229f308cfbcd6295` | LP1 | 0/pass | 0:01.85 | 3463164 | 0 |
| `AspisWeightsSelectedBridge` | `0e3f886b53ec8f36689b7433c191f50dc4a9e0440371ba273505c8f85fe5c48c` | — | —/blocked | — | — | — |
| `AspisWeightsPointMle` | `435180cda6e016134d8c709a80950df37fc2ecf777d08899d2d2fe5e53b04b11` | — | —/blocked | — | — | — |
| `AspisWeightsCircleMle` | `6342979c9ef8b9adef391674bde44dceaac5ae9dcb977c54f766db852931bb53` | LP1 | 0/pass | 0:01.46 | 3458656 | 0 |
| `AspisWeightsRowComponents` | `ab6bb65f8b48bea2fcf53c88ffbd4ed64e6a14ac2cb187b7c67925e8f92aa17d` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveGroups` | `02ca769f95e8c6682d3add94f8f5006cafda9636fd111f4644a746dfd5f61955` | — | —/blocked | — | — | — |
| `AspisWeightsGroupRefine` | `b39bdd08d49d50c47c50b35e0ed0448be253e3eb61baf42de3b628785339de02` | — | —/blocked | — | — | — |
| `AspisWeightsMaskSource` | `8d598de094f7136a9e2bd6437ef1b022a075a98a76ad1648afd715bc8832bf9e` | — | —/blocked | — | — | — |
| `AspisWeightsMaskAccumulate` | `ded653d56c7da87641f86b69d38d7c0641c9388ee96ebdcd473afa0a26d1ca4b` | — | —/blocked | — | — | — |
| `AspisWeightsMaskColumns` | `563da8060ef498c91ce5469d62d21999c741e1a2cfdf442e3fb2437b7e81ad2a` | — | —/blocked | — | — | — |
| `AspisWeightsQuarterScale` | `45a90a1b431a4ad307bf351028b414165ea226c74b00ba31411caea97508faac` | LP1 | 0/pass | 0:02.30 | 3986412 | 0 |
| `AspisWeightsInactiveRefine` | `2320be83d17ab0930abfd1ef88c490950e285a05bad50bc8c86c0ff8c82d9536` | — | —/blocked | — | — | — |
| `AspisWeightsInactiveCompose` | `fecc5d88ac828b434a5882bbab6212c1dfb3980de0afb3a2bd581a5523b4bf66` | — | —/blocked | — | — | — |
| `AspisWeightsLibraFactor` | `2b8eedb3a18a3f0d4356d48c96a5a7335a39cb9625d5e744ebbe034cc6f5a5e5` | — | —/blocked | — | — | — |
| `AspisWeightsLibraSide` | `e467f769daa6a5e7ce1b40f9feae2c74f423b41f24be72d335058172eb062be6` | — | —/blocked | — | — | — |
| `AspisWeightsLibraLoop` | `b3f0b4968b6be80abffd69940ba0a9e611938d6dda3d428fcdabc8b67b1fd4e9` | — | —/blocked | — | — | — |
| `AspisWeightsLibraUpdate` | `db6b0e59e06c5c82413093e5a4d79beb1ee8bdf651be0537c598b43eae4d3615` | — | —/blocked | — | — | — |
| `AspisWeightsFactoredLibra` | `0ff7c22f616a1c48429ae6795823588a4a5b32ae87393b75a4f79dc68d914164` | — | —/blocked | — | — | — |
| `AspisWeightsLibraAt` | `8864fe5e25f9ff103d3ba6fe0c05edc5ea8f53a78f2645065e64ac7048338db0` | LP1 | 0/pass | 0:03.18 | 3157004 | 0 |
| `AspisWeightsKappaSum` | `41f5a3e3cb91ef6a62150b181d07e8f54643545f6bb28dc8e3c73368b59aae23` | LP1 | 0/pass | 0:03.49 | 3135944 | 0 |
| `AspisWeightsMle` | `c4e81d53a131bb3ebfd1ff6087a7241fc211adccd864560a163cc96860b0ade5` | — | —/blocked | — | — | — |
| `AspisWeightsFactorEmbedding` | `55ade87817a36798bbd19c842993168f12a96359bfaf887ba27af659d1b7865a` | — | —/blocked | — | — | — |
| `AspisWeightsRelWMle` | `8264071c192c51b5df7e82a9d5a36d6848179cba3b723735be113b7d86807cae` | — | —/blocked | — | — | — |
| `AspisWeightsEmbeddedMle` | `ed80e5d1bf716aff2a99cb48544290f69fc9e0521e1aede093d6ed3e92dcd696` | — | —/blocked | — | — | — |
| `AspisWeightsLiteralBridge` | `d8304f25e2a653f24ec4a98c715d985d9f3feb5535d5bd1445b1309f28edf959` | — | —/blocked | — | — | — |
| `AspisWeightsOptimizedMle` | `32f4257f77596288f59407b4ba3c2207943918477c4d37713a7cd91acfa48a01` | — | —/blocked | — | — | — |
| `AspisWeightsRowJoin` | `14d877ca92c07110c0576af29e3aa6e4c4c1a781b85273228ea8605c37f72010` | — | —/blocked | — | — | — |
| `AspisWeightsSelectedJoin` | `8b484d9f8f80e15d1eb1427495a539aa167a9e626509f3d0d8042f6a12a0449e` | — | —/blocked | — | — | — |
| `AspisWeightsConstructedMle` | `944082adebefd8fa028c1081cc0d4d3e707879c5ec8a184c50e9ae3f6ff9cc58` | — | —/blocked | — | — | — |
| `AspisWeightsEndpointInputs` | `67c3bf712c7779b24889f51ba551fe691e50486d3e27633da155485509f88712` | — | —/blocked | — | — | — |
| `AspisWeightsEqualityTableInputs` | `b3ecd60ef0d4207e9406c8d6b816360a94cd43f5e3d92dc124e078b611a9c48e` | — | —/blocked | — | — | — |
| `AspisGeomEqualityTablesProved` | `4e08f470b4ac52b276e99f925bc04bc4f5efd2cc0405921a246c935eb1783be3` | — | —/blocked | — | — | — |
| `AspisJoinRound12Audit` | `834557c3c48f02aef6e62322342ee6a6ff8e67b747ad0b2e3c78460f65d0e14d` | — | —/blocked | — | — | — |
| `AspisRefineEnvV` | `713aa59f872def8dd1353db158570c1d5f538f9b56a7f7002e611f4f28c1ca0e` | — | —/blocked | — | — | — |
| `AspisSemanticPublicFields` | `bf4706501d4d8eb9a1bdfd238864894fa8ccaa12a4de22e60d94b2aa40ac9d45` | LP1 | 0/pass | 0:01.85 | 3129208 | 0 |
| `AspisSemanticPublicBytes` | `63d4f19201135a1cc9e1e9e7a85d2cdc9c08b8c74c7a9cf28e6f52e189ba6976` | LP1 | 0/pass | 0:01.88 | 3124172 | 0 |
| `AspisSemanticSelectors` | `89819e24b10fd0050d05379dbeb50fc5f59cd26c0ff0ef70af9d260e328be57e` | LP1 | 0/pass | 0:02.16 | 3958812 | 0 |
| `AspisSemanticFrontierBytes` | `4cb8a5e34cebab63ffd47732db028b895eae3f98a14257467e82179af22e2e26` | LP1 | 0/pass | 0:15.06 | 4021856 | 0 |
| `AspisSemanticPoseidonArithmetic` | `e809e52f8ef971fe8b62fa15be8aa8917b1056e2fd088b3bf574916897a9b950` | LP1 | 0/pass | 0:01.88 | 3956504 | 0 |
| `AspisSemanticSevenFold` | `1b66f5201f16128905cb0b39200656038e29351e3042146b354ceb1c0594459a` | LP1 | 0/pass | 0:01.62 | 3942856 | 0 |
| `AspisAcceptanceRound11Audit` | `cf4ea72b4d2e78f829d6ae8fba6ba9f123d6734e1d5eb5ec9743e98ef806a85e` | — | —/blocked | — | — | — |
| `AspisCollisionLeaves` | `15b73e47e620b887ca1168657abd97f3ce008b0b6bfd1788b577e7268dc6933a` | — | —/blocked | — | — | — |
| `AspisCollisionConsistency` | `44abe12e9b67ebbab68598c6b74ffd1191fe420acee9236f3d248ecd774c8657` | — | —/blocked | — | — | — |
| `AspisJoinInterfaceOC` | `a842d86675e499f9727e29d662a645ad4fbd26e6e1a0eb79edd4645866ee38e9` | — | —/blocked | — | — | — |
| `AspisAcceptanceJoinOC` | `fb9a48c68b02d1684e15abfdb0cf42b16ce47053a7d6953f3bf8d4768232ad97` | — | —/blocked | — | — | — |
| `AspisAcceptanceJoinOCA` | `9ee35911f68c3dcb9019fb2cb417be5aeed79cba78d2ead98a57f87e157dcab8` | — | —/blocked | — | — | — |
| `AspisCollisionModelLog` | `2547d18e9ee3fcf532dedecb35a909f79036777fefa0b6ffd078c01003555857` | — | —/blocked | — | — | — |
| `AspisJoinCollisionImage` | `f8cfe49f917d95dd63704e8eb99c02c3d8ac4f3abd5fa2b24caab48bfc97930d` | — | —/blocked | — | — | — |
| `AspisCollisionFailureBound` | `4137054fc99e678cc4cd50bf07cc8fddd3e6287cc734079e75853950ed17b564` | — | —/blocked | — | — | — |
| `AspisCollisionTransport` | `aacf3ccde6e1d8b9292c13fc751ec5187774f4ea8a89cf51245c45526b392a45` | — | —/blocked | — | — | — |
| `AspisStage2TransportOC` | `eae9b3390ead1714a0d432c133d719499c0b355a867b642cecd753f4d3102f3d` | — | —/blocked | — | — | — |
| `AspisStage2TransportOCA` | `11773b575f4a8612a721c92fa18c551c35bca9c4478be687110388d761c857be` | — | —/blocked | — | — | — |
| `AspisJoinRound17Audit` | `3c535ff6821c2e163efadb1bccb1f61785c0413ac745b7d283189d15a81ddffe` | — | —/blocked | — | — | — |
| `AspisPoolSourceSteps` | `809e1cb8e9393206ff867ca5fc1192beca81e85419e3b1f4f5ea6e1b8e5b11ad` | LP1 | 0/pass | 0:01.18 | 2720184 | 0 |
| `AspisRefineEnvPool` | `161c2c6df2b24de262151aa5014e903b2cc177be311a174f1d0f76050712a457` | LP1 | 0/pass | 0:01.16 | 2717264 | 0 |
| `AspisPoolRequestDomain` | `f4b8c51c98e45cd8355ac723b2ff1c32c718db15234ffcbee5783bbbadead003` | LP1 | 0/pass | 0:01.37 | 2735204 | 0 |
| `contracts.CoreArraySliceOps_poolSliceArrayNe` | `848aa6e23878e845b0908dda7a2048baf3f788296cf470f2d8871a64802bf959` | LP1 | 0/pass | 0:01.16 | 2717536 | 0 |
| `AspisPoolRequestCodec` | `33bc94344a6307621f659b5806c99a846b3545372d19b696698725d78def4492` | LP1 | 0/pass | 0:01.38 | 2737876 | 0 |
| `AspisPoolRequestWire` | `6ae174e71182e65ad79a9cd22f235f4832607ed78790fb5f022fcbd893d6bbe5` | LP1 | 0/pass | 0:05.61 | 2866688 | 0 |
| `AspisP1AccRound5PoolAudit` | `8aa680bf98417087e4b92f592c988b2edf3ba270d9a3e1f9b0dc53da95489bb0` | LP1 | 0/pass | 0:01.16 | 2716512 | 0 |
| `AspisMerkleLeaves` | `8e9c27da4b0994ce43ab72d705070a02bfc4b3b9fcbb4ec65c6a8203f47e3411` | — | —/blocked | — | — | — |
| `AspisMerkleKeys` | `b0f9899f4b276f83e6727cb9d207f9d2178304912775cd1feb7da2ebf6b64ed1` | — | —/blocked | — | — | — |
| `AspisMerkleSort` | `d00e5d3254281a76d1797c703544de4ee8dbbf2aa68b916cee37b80274b80250` | — | —/blocked | — | — | — |
| `AspisMerkleSortInvariant` | `9254be782a47c31de6a3d736c969a39803e38ffc2dce3f06b71520d75a026dbb` | — | —/blocked | — | — | — |
| `AspisMerkleSortLoop` | `f930020cbe62d55a1867ffd692cf0877d4f6e5753dfbff79195d35abddd90b5f` | — | —/blocked | — | — | — |
| `AspisMerkleKeyGeneration` | `788cc0f1b4f6f10fc62a03c0120920a8c12c7cd8eee39c21710685b15f2afab8` | — | —/blocked | — | — | — |
| `AspisMerkleSortedModel` | `d97bfc7e384ef22b0fd9f883d4c95988d5b43a58c27843fb2a66b0cfd89e73f5` | — | —/blocked | — | — | — |
| `AspisMerkleSortAudit` | `bc821264903a0ce062e97fea461837e103aab7fe09739261aa4050991f205e61` | — | —/blocked | — | — | — |
| `AspisParserRound10Audit` | `109ed367e2cfaf9124001c8afc1c12bb2c76113c36d1cf4ba77ddafa802c5fc3` | — | —/blocked | — | — | — |
| `contracts.SdkTypeModels_poolPubkeyEq` | `92e569dcede36851cd15735448ef345f8a9a6ed9a16dd749b1fd3c97b0ffd572` | LP1 | 0/pass | 0:01.10 | 2717772 | 0 |
| `AspisSemanticMaskExponents` | `334922a79eb81874f55395695bcded208e9d67afcbdbf85d9de802accb7e8687` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonBounds` | `f12c3447a4b02ad6c3330ea0f16f22705628371bc341449582099059b13b3a06` | — | —/blocked | — | — | — |
| `AspisSemanticHorner` | `bea510e8933eed4cdd0c0bda7a7bdc9561576cf558a9b7345e918b56fc853380` | LP1 | 0/pass | 0:02.12 | 3967112 | 0 |
| `AspisSemanticPoseidonSums` | `1dd363a225456c04a86d8b5fb7f4edbccce8f8d976ecf99aaf45881f0490fbcb` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonZero` | `cb2b6817f520a17807d7776d46aa2447069e9fd9b91061c41b9d2b94ffd272c3` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonClosures` | `5f7aa2a05e03ecf1ae09528c6affbbef30b7d64da8e35b7de9a8c5ff9146ab33` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonCoordinates` | `8ac1013cdf5fc234b2381a1be343c2b4add09fe0aa90271df411170f161a5efe` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonMat4` | `9fae80500e98495dd0fdc2d692aaf025d0513f1b9b3170179cd239b7c6a31633` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonMat4Row` | `2f267e90f3c695ad630bb162794100e9b66a015d4452753545ad5848914bebab` | — | —/blocked | — | — | — |
| `contracts.CoreArraySliceOps_arrayMap` | `d54a9b79c05d86481e03831c7e404cbe22f9d4faac70b1f67ef81610e2e5926e` | LP1 | 0/pass | 0:01.11 | 2731744 | 0 |
| `AspisSemanticPoseidonGroups` | `76e363100b859ba1fe29e5570f877cd9d6a148812ebcfa23bfe00181ae39796c` | — | —/blocked | — | — | — |
| `AspisPackKernelRefine` | `d5b8f94ce926059af9714ff83a4875157aa78d9987b313568db19daf436f607b` | LP1 | 0/pass | 0:04.56 | 3195452 | 0 |
| `AspisPackRefine` | `2fb136d016333b5a7a5abaa8bafdb90887bc4a1766e616ef58512c53abc5f53d` | LP1 | 0/pass | 0:01.94 | 3141488 | 0 |
| `AspisSemanticPoseidonGroupSlice` | `dfb6661a83fdc7d79b4eac5774105ba9c3b2c68e727397bf388f14598374b220` | — | —/blocked | — | — | — |
| `AspisSemanticPreweightedCells` | `bea0a69b05a3986093eb01d03098a8267b5ffdfd7a876874ca4af8eace255969` | — | —/blocked | — | — | — |
| `AspisSemanticPreweightedPack` | `45e2ce21a1b9642eb9b53fd416443416c9ff6a3d2e65cbdc83b2b831a1ca7aa8` | — | —/blocked | — | — | — |
| `AspisSemanticPreweightedUpdate` | `e76c0146dabb2eb17b9d5ffe7b678073e6583348ff1254db1dea9c4bf92231c2` | — | —/blocked | — | — | — |
| `AspisSemanticPreweightedLoop` | `0db4259aa9a71d2b7fc1274c10208bd1aa42c85fd78f06bf48c55a5fce45a5a2` | — | —/blocked | — | — | — |
| `AspisSemanticPreweighted` | `2f62872c19e908e00eefa08ade1e63483c151022eff0018177e182a1a40dcffd` | — | —/blocked | — | — | — |
| `AspisSemanticPackedWindow` | `34384763784118ad4680c069614c110392656df2be12e0cec738338770a901e2` | — | —/blocked | — | — | — |
| `AspisSemanticArrayValues` | `77cdd07f95b5f0559af67527fc949f62c8ac6b280ccb2e4be950fc0a1d9423d9` | — | —/blocked | — | — | — |
| `AspisMerkleOpening` | `f8f0dd8360a0c1db586679c00ec8412458bbd39f03a15035d67bb7011d57c01e` | — | —/blocked | — | — | — |
| `AspisMerkleBuffers` | `8b3a1a088c633ef40628d916a2f9a80b50fb52396bad29f0e8f4094d435f67d9` | — | —/blocked | — | — | — |
| `AspisMerkleLeafAccumulator` | `a5eb3998217d8ed8698295993d54bc25773fd87b9336f4d09319b271d3b471a9` | — | —/blocked | — | — | — |
| `AspisMerkleArrayEquality` | `9acb545b6b1cd48ded5aa0efa33f0c2658dea2830adea4b81d761f0dd8cd522f` | — | —/blocked | — | — | — |
| `AspisMerkleLeafInsert` | `8cfa04729d200c534b6b3c2975ab3abe763b37f7c78640af2eeb745c1c9d1a0c` | — | —/blocked | — | — | — |
| `AspisMerkleLeafPrefix` | `66265e79e427988e120b1b5a9060063f34178b70304f34024bbc4cd5ce4987c0` | — | —/blocked | — | — | — |
| `AspisMerkleLeafBody` | `03238019614643faa7a084dc1eb008f35dea6372f3f3f40d690724428ca30c9c` | — | —/blocked | — | — | — |
| `AspisMerkleLeafBodyModel` | `547cb9a345bde79d131108f54545ed740c735694f7db5277c474a2c1ef06f613` | — | —/blocked | — | — | — |
| `AspisMerkleResult` | `a034a1ab20dd92ef88222c26e6b3bbc326e10796de6fb45ad83ff2f7b20b7be4` | — | —/blocked | — | — | — |
| `AspisMerkleLeafScan` | `7dda99408a7e4fc544ff25e9ff8b145ce6063505c3025e2810e58f22364f6b9c` | — | —/blocked | — | — | — |
| `AspisMerkleLeafLoopModel` | `5ba479ba852d94ea5a6850e73b1cb73ee0afaab5bdee4aa0e6c76207e402b3a4` | — | —/blocked | — | — | — |
| `AspisMerkleLeafBoundary` | `7d570b13586450a46e2cd127e4ae4c92333b712bc0c8a62ac7214947d680c63c` | — | —/blocked | — | — | — |
| `AspisMerkleLeafAudit` | `3dac8d997d06cc0a6cd874cdeab41da8c4b8006c2f4d47bff3b01f9f7780844a` | — | —/blocked | — | — | — |
| `contracts.CoreOptionResultCombinators_unwrapOrElse` | `65aa588d65f8175a07e3977d6422866ed7c699bdd4470812b90b61cfe2a9ef3d` | LP1 | 0/pass | 0:01.12 | 2726352 | 0 |
| `contracts.SdkTypeModels_poolPubkeyBytes` | `a98ade98a3ab52373cf14753a8f7731dd7e43d3d0930c41419398aa91c632dbe` | LP1 | 0/pass | 0:01.08 | 2717244 | 0 |
| `AspisSemanticBaseMultiply` | `39de35cce9670746bd4b164f706f7f9f059c8dd3dab2372c6cbca5f1ef15ec2b` | LP1 | 0/pass | 0:01.30 | 3109196 | 0 |
| `AspisM31DotStepRefine` | `5bb2718b5f91e4659b3da37a92e4ce6f30c0eaf84f109e2f6856c1be398057cc` | LP1 | 0/pass | 0:01.67 | 3138104 | 0 |
| `AspisM31SmallDotRefine` | `f37be1b2237bcfee7ef1fde88092dde71944d28fa5ca92c66dfe23c1258e31ac` | LP1 | 0/pass | 0:03.53 | 3172024 | 0 |
| `AspisDotDomainRefine` | `c7182666b3089fc6d89affe2289c2d6e1749147f803d12083ef67d4d414f335a` | LP1 | 0/pass | 0:01.29 | 3115652 | 0 |
| `contracts.S2TrustedSdkBorrow_poolAccountInfoClone` | `2b37aece53d3e2ebf559929eaa3c9db8b43bfb9ce5a48b3f9ac3adae76d2ea93` | LP1 | 0/pass | 0:01.12 | 2717532 | 0 |
| `AspisDigFieldNeeds` | `c2806e2eaf8e90eeefc703c6d5ee25314d3a4f96a78ae1ae0a05c2b62c4a4c82` | LP1 | 0/pass | 0:01.25 | 3103188 | 0 |
| `AspisDigAdequacy` | `940b24df1103e59417cd2a2efb394c3aad456182852011d3327de83ab9203726` | LP1 | 0/pass | 0:01.27 | 2741064 | 0 |
| `AspisDigQueriesSource` | `6f6c09706a8bd80f81858cbd340f4ebded38ce296af9f589f347918771f3e240` | — | —/blocked | — | — | — |
| `AspisDigSemantic` | `0af7ce9b6928b5390cdf490a5755ac7f2a6a5d9eb4e6d66c1dde972049b781cb` | — | —/blocked | — | — | — |
| `AspisDigRound2` | `3a46b4288b09f5e6d33de524d381cdbdbc2dbcdb167afc1789a6475be88dffdb` | — | —/blocked | — | — | — |
| `AspisDigRound3` | `45fb22d269c5508aea93e72f60aa7d899ee36cfa6760174c573fd71423989960` | — | —/blocked | — | — | — |
| `AspisDigFieldFacts` | `421eed2263cd9f6ae347d7998398e5c9d2e5d721277263c7393e05d979dceec3` | LP1 | 0/pass | 0:01.26 | 3107840 | 0 |
| `AspisDigQueryScan` | `b65912f1eec51b954d89b7ccefe95af38c761811fa15d26904485ddbe3720148` | LP1 | 0/pass | 0:01.62 | 3136600 | 0 |
| `AspisDigQueryLoop` | `45858949e05e438b064d04376e2d27a67bab5cd057c005f91006a471ca79310b` | LP1 | 0/pass | 0:01.49 | 3128052 | 0 |
| `AspisDigRound4` | `eb1777d59c67a9277ec3ac233ba73691363688cce748213ee99cdc7f083d0ce0` | — | —/blocked | — | — | — |
| `AspisWeightsEndpoint` | `3155f93bbae9a5ac2f0be816c72204b6da4ab0f4234a068e85936ac11d23e3f2` | — | —/blocked | — | — | — |
| `AspisWeightsContextReaders` | `d14daae6c7d55e1f681c8ec5276a55f33fb5d30d3b08a07405025fadbd5c9da3` | — | —/blocked | — | — | — |
| `AspisPreparedSamplerFacts` | `b4a44b341cec17c8795d8774c956279d3a892402cdcb027e32137398b8897ba7` | — | —/blocked | — | — | — |
| `AspisWeightsPreparedInputs` | `c2ed7bb52fd8528671b43dc8c3a68e17341f54ad4cfc63171fd9de8282b77219` | — | —/blocked | — | — | — |
| `AspisWeightsContextNative` | `a478aa8b05e4f97efd7e5e21f3cdb4953e9b5bb564f2bac2064e3b9291f731f4` | — | —/blocked | — | — | — |
| `AspisWeightsRound5Audit` | `4f28d21287d44d5125d39bc3d05b2b5ebacf7b42b160a58af0e4eb17d13bb5c3` | — | —/blocked | — | — | — |
| `contracts.TrustedStd_rangeClone` | `30b1a5ebfe7021409039eeef0b847aaef6f859ad802103cfa823b5007376c103` | LP1 | 0/pass | 0:01.11 | 2725712 | 0 |
| `AspisDigCausalState` | `8782075cfe0ae0b8a430e92242bd9c4d3541ede8425ed243aa07ff676c7024ad` | — | —/blocked | — | — | — |
| `AspisDigQueryPointwise` | `2690b9147bb905a4870f5a45984d70ef3a574574da114189adb55bd9e60966a5` | — | —/blocked | — | — | — |
| `AspisDigCausalEntries` | `ba6f085c9678065771713c22100034e2285d5207ee450e5be992394dcaab531b` | — | —/blocked | — | — | — |
| `AspisDigTailEntries` | `b2e804093e718469b7dbd3dde09efb7606a18a581cd842b330b0c3ae00e752eb` | — | —/blocked | — | — | — |
| `AspisDigQueryCandidates` | `e0f3266f3441e022557baf5b07f8e58937ff99d7f4f16cf16be719fbd2ba6d3f` | LP1 | 0/pass | 0:01.50 | 3122720 | 0 |
| `AspisDigQueryPairs` | `46860f431773f86d729c3619b4b97034f831693463aa5fd938fe5cc94079b0e6` | — | —/blocked | — | — | — |
| `AspisDigQueriesModel` | `cef52a3c189513f16a4864eef44248687088ddd3c3b59a0706f73196c1d991c9` | — | —/blocked | — | — | — |
| `AspisDigPreparedReaders` | `2ffa02118639e77053446e77a2af5ad4da1a77cd5d5fb8afd7ec267fad669cde` | — | —/blocked | — | — | — |
| `AspisDigSemanticState` | `e529c83464ce355b6dde4caeed8777d3c2364beada13d0194e747e65b1ee6f06` | — | —/blocked | — | — | — |
| `AspisDigSemanticRecordState` | `142e999ea905242b903eae4f592fd0599ccb644a5f6e855aea6b11566e597476` | — | —/blocked | — | — | — |
| `AspisDigSemanticPrefixState` | `b0a11d8b60622dbc051f39742301748faadf27adb688225c7a027c48d059ba34` | — | —/blocked | — | — | — |
| `AspisDigSemanticRoundState` | `aebad78acaa0da7f4127a61cbac38b22ced33796f9cb4468637192708387e066` | — | —/blocked | — | — | — |
| `AspisDigSemanticRoundsState` | `b898bc20154f9c5cc67727fa8d5ce8053db410e72156514d0036ed7f042ee801` | — | —/blocked | — | — | — |
| `AspisDigSemanticFinishState` | `1b4a1da912cdb7e43864b62a65705709fdc59d31e8937d107bedfc151c80bda7` | — | —/blocked | — | — | — |
| `AspisDigPublicInit` | `4f8b8cfb276f9b4a24a7ba834a7444b03c79e66e615dc357fe29cf435f252cb0` | — | —/blocked | — | — | — |
| `AspisDigPublicState` | `ebfff8b2d30330923df0f2c9954ca0e89c483e8b45d24b4572f6fe6001879c47` | — | —/blocked | — | — | — |
| `AspisDigSemanticVerifiedState` | `9ecc7f500014e1219f174153afd2415d608cd963cee9f8aa3d8c01b99b71c178` | — | —/blocked | — | — | — |
| `AspisDigCausalRecords` | `2b2863c0315ab36f80618c43933f8c8558848b53fccad920d3491e8ba1727910` | — | —/blocked | — | — | — |
| `AspisDigCausalSemanticState` | `1ee532a0acc995d9eb32f8e855fac1af47df7071fdaeeb60f53bffe0f4a875da` | — | —/blocked | — | — | — |
| `AspisDigPackedSemanticState` | `ab5c240e17c4afd8d374fb715358d8c5e289f3344bef1ff29441c78ed143a845` | — | —/blocked | — | — | — |
| `AspisDigPackedSuppliers` | `f7c388babbf560b35019e49b623795b876a23cc5457e8a5618d7045b08183ef4` | — | —/blocked | — | — | — |
| `AspisDigOpeningStateOps` | `f48e330c38fd299fdfc3a1c066ac273ec8d812505992a19323c4f512f85dfc83` | — | —/blocked | — | — | — |
| `AspisDigPreparedCausalState` | `e2410779d7ebac4c61850919fd0e0631224d89e6a1772e3f6c20dba0a442cac8` | — | —/blocked | — | — | — |
| `AspisDigStrictLowPayload` | `945bb03222b80363b7026198fe85e14a925a4b0ce760547601e857a69b196efa` | — | —/blocked | — | — | — |
| `AspisDigStrictSequences` | `c8994d429a950f09971fd7b4dc6e77848827dd1a386af977161ca05f2fb2c183` | — | —/blocked | — | — | — |
| `AspisDigStrictSemanticRecords` | `17b61266faf13906dcaca54de2c97f01b091901e9575de1cd071c5689328cf73` | — | —/blocked | — | — | — |
| `AspisDigStrictSemanticParse` | `e5b1e4fe577a77a4f271c303d582b71c20be01052e19aea4dae15b5f1d443903` | — | —/blocked | — | — | — |
| `AspisDigStrictOpeningParse` | `a0bc9e7552f0ee33aaf076d70b1abd274b305a6b7a91476b3c3cc65c92a36a82` | — | —/blocked | — | — | — |
| `AspisDigTypedEntries` | `c065925e64354f794a5dfec6c87f48fbaec6eb607c4eafeb75e26aac7ab4e283` | — | —/blocked | — | — | — |
| `AspisDigStrictReaderComponents` | `9dac92c055352cf8963059fbbc01f1bdf62b96d5e1ea9244c146cfba8043e338` | — | —/blocked | — | — | — |
| `AspisDigOpeningViewRead` | `4295fb3c1effaeeb94a5750a202574a22bc6bac9c5de39cfa17bb3e8594c0123` | — | —/blocked | — | — | — |
| `AspisDigStrictReaders` | `3051fa880171c7c006dee8294077bf81824a1353c019128f88f3dcd5dea8c138` | — | —/blocked | — | — | — |
| `AspisDigReaderGuard` | `880a85b5c1f95ac4ee5088c692f1564d86a362c7c530200f6a50da6fc6941a67` | — | —/blocked | — | — | — |
| `AspisDigInputWitness` | `265e73b8cf1d10740fb2ab47180fa6d7d667111e7100393178aba87d3840e65e` | — | —/blocked | — | — | — |
| `AspisDigPreparedModelTail` | `965ff8f83c041253f1362aa39377c1520b39a84e6669de4e3c03ae2bc7705d7f` | — | —/blocked | — | — | — |
| `AspisDigFactReaders` | `99cc136dae460d89b5c377e26f050e7a7a233f2909a78d07f27dbddf7812c48e` | — | —/blocked | — | — | — |
| `AspisDigContextQueries` | `11ca9410300902943ede77a0662f74f6b22c11a2c04a131a2ce596ff5732c8a7` | — | —/blocked | — | — | — |
| `AspisDigCircleMap` | `4cb9ccf9464ee30048b23de6d2e88653e34bbb01fced77384bf9e2212ee6f836` | — | —/blocked | — | — | — |
| `AspisDigCircleSampler` | `4251667e6abbc4d4691531bab00a0ae4f0a99c32497b8dfef685757bb44b24e6` | — | —/blocked | — | — | — |
| `AspisDigCircleSemantic` | `d1ba154aba23fbec44099a72d511521ff9a8daf779a25c996ea9d0e3e877abea` | — | —/blocked | — | — | — |
| `AspisDigSemanticSampleValues` | `1f4b3bd0de791f6eb7661405db4db51a69a13aacd0adfd2441aee9d5539c0aca` | — | —/blocked | — | — | — |
| `AspisDigSemanticRoundValues` | `9a37f31e946f01d38477124270209ea3a5bba1f7f45ad706e6ae93dc391dc0a9` | — | —/blocked | — | — | — |
| `AspisDigSemanticRoundsValues` | `cd9d4ea7ac23ab22327cd433541333ea1a6c0dd0fea7e95e191dc49c0ba0cced` | — | —/blocked | — | — | — |
| `AspisDigCircleValues` | `a01698dd47d156623cddcd194921a11369d7eb82b8a529b946c221aba6393104` | — | —/blocked | — | — | — |
| `AspisDigSemanticFinishValues` | `cb15cb2836121a8e63f9b14421f64fd2d4d813501057c2a5dadfc71587ea1ae8` | — | —/blocked | — | — | — |
| `AspisDigRecordValues` | `9350a214c26fd0d10b1cb0c7e0b213f9c1b373f542e71cf5d03bee8384b967d1` | — | —/blocked | — | — | — |
| `AspisDigVerifiedValues` | `b9d9df7d54590da02c97d1dce61d8c5bf870136856a403c664212a16811a6b2d` | — | —/blocked | — | — | — |
| `AspisDigCausalChallenges` | `ea735856a01c1b4a978db6ba2535a45094b52654f66afafbecd057e0e54d4599` | — | —/blocked | — | — | — |
| `AspisDigPackedValues` | `9ef5e4b23367f4cac1da42f96957bd17488d797f99d81ed11bd03347b1a5afa3` | — | —/blocked | — | — | — |
| `AspisDigOpeningSampleValues` | `37732e9581e850e06863646a47a377e06b68715f88044d99578d9303f509e502` | — | —/blocked | — | — | — |
| `AspisDigPreparedScalarValues` | `e4edeab941f1898610301575dec62c4a6a082f751467daf95e27eccc0df53214` | — | —/blocked | — | — | — |
| `AspisDigPreparedScalarFields` | `58c08c5ea8990c1f8b1dbaed4d7cbb3a3ca4627e30a4c2ea5d02c4700324cfaa` | — | —/blocked | — | — | — |
| `AspisWeightsHweights` | `2b1201e9688b17a363731457e660b7e857c8adab37cd9ca6eb5489750470d32c` | — | —/blocked | — | — | — |
| `AspisDigOpeningViewValues` | `acc77ae5d2d37e64a275ff6e6a7fc5cf340d4ced2afc8dba3c81a1abd3277ae6` | — | —/blocked | — | — | — |
| `AspisDigMatchingValues` | `4ac7022718abe9293f2964c55b1a5ece1c21a0bf7546c9be58b99c2911a30a30` | — | —/blocked | — | — | — |
| `AspisDigPreparedAlignment` | `7fc0969fcedc3ea901f5f5d7918f0af0a6be35815d26ee2deee63039126dfc28` | — | —/blocked | — | — | — |
| `AspisDigHweights` | `8061ac4156e04d2b074fec466737b5bce9cc243d17de2c1d75d0c0a9349abad4` | — | —/blocked | — | — | — |
| `AspisGeomHweightsProved` | `fc94eee41240eafb1c3d8e9354af2142113859b66989523f5e07151d0449e6fc` | — | —/blocked | — | — | — |
| `AspisMerklePreparedRoots` | `ff0ac14feb628ad389bc47b894d09a342ee9bd27aad1616a4f4a612ddc4055a9` | — | —/blocked | — | — | — |
| `AspisMerkleLeafFirstShort` | `6109bbd9dbf3651fe44b60a8f6b2fbd324992b0ad7730bef58cc555022f8ce47` | — | —/blocked | — | — | — |
| `AspisMerkleLeafDomain` | `5a65e0e405111512a9890526237574f0c082dfb46d1a58b05f46ae6e1b36806f` | — | —/blocked | — | — | — |
| `AspisMerkleTreeDomain` | `595622b9442cdf0e2d3ec6a658f8aeeab43cb4568047a3030166c57205d5afd6` | — | —/blocked | — | — | — |
| `AspisMerkleNodes` | `9ca250cd2e1b4266a5a16406db763f167d0c46d1b8dfa135803f3ce61be29f4d` | — | —/blocked | — | — | — |
| `AspisMerkleSiblingRead` | `f337218dfa508caf88213cdb0a02190a00621df4e1c1429e32548c8319da0ca9` | — | —/blocked | — | — | — |
| `AspisMerkleLevelBody` | `d652c988e2e203448fb71ccce9d2e3830543edc42944a92d11721b7480b70346` | — | —/blocked | — | — | — |
| `AspisMerkleSiblingDomain` | `74fbf5b869bd658d3300b3c9f77ff56a8d67356c68c1ee0007499c3ad0be3ffc` | — | —/blocked | — | — | — |
| `AspisMerkleLevelStep` | `c6cb51112601b8272d38babfbe9d2d4df1da5a661cb67485494948ac6eac62f1` | — | —/blocked | — | — | — |
| `AspisMerkleLevelSibling` | `c42f315e54e906de368e407a5d1d787ba470ef5e05f36a129449f1ac7fd92d0d` | — | —/blocked | — | — | — |
| `AspisMerkleLevelArithmetic` | `586d9a8c7d36e190da05a5b2240350f1de719d766698a361a504d170e6d7527e` | — | —/blocked | — | — | — |
| `AspisMerkleLevelBuffers` | `38072a2df050fce2fe7eaa6783855b5321c011fa6cb1cc658b64ebf651fea6d9` | — | —/blocked | — | — | — |
| `AspisMerkleLevelHead` | `fe1f76ed8176f5a9c0325d044af844658eb75f79675110ebd0df98bdda5d338c` | — | —/blocked | — | — | — |
| `AspisMerkleLevelHeadBuffers` | `441549bfc5e18419de136ee9e86d461b3821b484a3c6e8db20736ba7b63d0fec` | — | —/blocked | — | — | — |
| `AspisMerkleLevelTransition` | `d67f0f304e299768fde98091b6ebf81779f8339c3da48d1c4aeb81524cad15dd` | — | —/blocked | — | — | — |
| `AspisMerkleLevelLoop` | `ea9af7dc703387f1d8b4d33ff8848cdfc31c93bfdefb6dbc681dc27394e45da6` | — | —/blocked | — | — | — |
| `AspisMerkleLevelBoundary` | `119fdf6d3f9be85899a7997b1f10811abfa4ee9980145b75038d6a77e8178c3d` | — | —/blocked | — | — | — |
| `AspisMerkleCounting` | `9db1dd8bb56efd8c72742c49f03801d179c2ea4f98100753f8c8a58444f36d61` | — | —/blocked | — | — | — |
| `AspisMerkleLevelOrder` | `2865cae84c054e61799c29c964cf2be8eafea410b11028eaf321ab339f34e044` | — | —/blocked | — | — | — |
| `AspisMerklePairs` | `a52dc1eabbe25dd5adda5a5c74d351d420e5aeb86576bfa0b3d9e7521bf7bda6` | — | —/blocked | — | — | — |
| `AspisMerklePingPong` | `873d818b3488fe61c26fa797b4df5e72d5971a1d572c1e4de1eeb39fc6c913f7` | — | —/blocked | — | — | — |
| `AspisMerkleAllLevels` | `350fa9029bdb869808fd799f79e3bd08c0b83d52f206d9e3e223490c10c4e475` | — | —/blocked | — | — | — |
| `AspisMerkleRootFinish` | `e3477726ce6cea2f097f6a6ee1b894be588fd16795ece1fdb04656a167f6c762` | — | —/blocked | — | — | — |
| `AspisMerkleValidationLoop` | `5988aeda2132c1c5c3f86dd3ec6e429c6c360058ab27b809a32b1de968398e9a` | — | —/blocked | — | — | — |
| `AspisMerkleValidation` | `9a0664d8704f4519bfa267d4ba28fea59146afe5fc0fb71b8ffff9002af649c6` | — | —/blocked | — | — | — |
| `AspisMerkleCountedBoundary` | `7444bd44be4f777ae8f4a9f91ac47dec3687fc9ba855938cffb8009eb2ced2e6` | — | —/blocked | — | — | — |
| `AspisMerkleCountedRefine` | `c3168251c32d87830524b1c23e8d5929f4659375c04750ebbe3b62c1ebcd5e0a` | — | —/blocked | — | — | — |
| `contracts.CoreIteratorAny_chunksExactU8` | `0753df562aeb3c9fbf9fd1fa6fef8eb6059ec9f51d96004eda320f9c250cdf7e` | LP1 | 0/pass | 0:01.08 | 2724712 | 0 |
| `AspisMerklePaddingChunks` | `11caaf28449bc870e9ba1ae7d5b291557f42453ca07dbc5b61177526bce2e8da` | — | —/blocked | — | — | — |
| `AspisMerklePaddingWord` | `a24b959f91f90a0c101e69a35ae58240fa8ec04d08104ec7b68f5651a2096f51` | — | —/blocked | — | — | — |
| `AspisMerklePaddingZero` | `3706f91244d8b0d95e766e644c04492974a5247b03eafef71eac1643b3fee96d` | — | —/blocked | — | — | — |
| `AspisMerkleVerdict` | `8d27367a99cce2e28133330a102ed1fbe608f25dc9d323da2a6d600014ffaab3` | — | —/blocked | — | — | — |
| `AspisMerkleCountedVerdict` | `26523ef3148d950215287275d2123d98ce421f476f79d1e44326e2155e7401e7` | — | —/blocked | — | — | — |
| `AspisMerkleRangeRead` | `19c7c4150852708f2f0ac0199cca383700063d3ce0db871a9aecb61d5af52df7` | — | —/blocked | — | — | — |
| `AspisMerkleSlotOffsets` | `2759f9f738458c7e2b1257ba792261cc525b2346984983029c8762c1f0403cb4` | — | —/blocked | — | — | — |
| `AspisMerkleSlotLayout` | `b3d052ef975fc894ccfed12c3058e310147daec487f5f8fe73918467d3e42bd8` | — | —/blocked | — | — | — |
| `AspisMerkleAlignedVerdict` | `dbae21593abe7ea3f322e0c5d4f479763469b7309d50eeb67aacbf771829891f` | — | —/blocked | — | — | — |
| `AspisMerkleModelLevelPrefix` | `ea9dd24a20a20980e6dde593b0dcc4fb02057f1b9341333933b608f14f93f34b` | — | —/blocked | — | — | — |
| `AspisMerkleModelLevelsPrefix` | `e636acfdc0a309314d7d7b22afc07a24e1077b639fa4ec6930caf8b1b1bc22f4` | — | —/blocked | — | — | — |
| `AspisMerkleModelInPlacePrefix` | `d677e5ab2da911da92eeaf20d5fc6aba6af34787e3be79c1019f8c4aa6bbacd8` | — | —/blocked | — | — | — |
| `AspisMerkleModelTail` | `ee88a6e26bcd022483c5e56a38347edf1174c42241fbf2a798c7e57dde25e859` | — | —/blocked | — | — | — |
| `AspisMerkleTailRefine` | `185e495761e26900a7b4da5f2ac8dc8309157f4276820c6f2896db24c7a9f080` | — | —/blocked | — | — | — |
| `AspisMerkleLeafFinishRefine` | `ae2bd61d218a7dd05d63ef43d540bc9f53aa8a8182842afcda5ce1583a08c7bb` | — | —/blocked | — | — | — |
| `AspisMerkleTreeRefine` | `ee04141da3a6ca20be76db42248b8455477d81c9f82e8d404a5807d71afc63a2` | — | —/blocked | — | — | — |
| `AspisMerkleAllTrees` | `b56ddc98ef364742689511b3d68284b354cda0a9e839e5ee53d67e7751e93469` | — | —/blocked | — | — | — |
| `AspisMerkleEndpointDomain` | `4648812c54d39aff0c5f10996d794081d6f5b534335a40a7db7c12387cc8e7b1` | — | —/blocked | — | — | — |
| `AspisMerkleModelRoots` | `04a963a3e9a74471f4a6f7bcc5b85ca9de92a8e0fa323bfddf01f567f2753f01` | — | —/blocked | — | — | — |
| `AspisMerklePreparedQueries` | `eda5e5e5c4f6c212d7a3637652c0da6f0c9bae6e387dfcd37fd82227e6a408a4` | — | —/blocked | — | — | — |
| `AspisMerkleHmerkle` | `f04e668ed94255d68c81f60ffb57dd7e944f4a0590612914fe68cdad2477bad5` | — | —/blocked | — | — | — |
| `AspisDigHmerkle` | `2642c8f79bef2e8dd3dad689d8a83a38fc29eed7abbf2a367a96d2daa22ed16e` | — | —/blocked | — | — | — |
| `contracts.AccountWriteBoundary_poolWriteData` | `e750d6783c20b143ca81e545efc4da6f761800fbf0b4703a4a4a9c067b5191b8` | LP1 | 0/pass | 0:01.12 | 2718328 | 0 |
| `contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo` | `04f4b3e9034c5674e648f73ec551522a32a6d61fef0e6c1a583cad9789b61433` | LP1 | 0/pass | 0:01.09 | 2717000 | 0 |
| `contracts.RuntimeCpi_poolFrame` | `12246a1b36afaa00c3d70009fc0edbdc6d586ca806d6678052d585d9f3f0ebd8` | LP1 | 0/pass | 0:01.13 | 2719860 | 0 |
| `contracts.RuntimeCpi_poolInvokeSignedFrame` | `4c082acc7f68784cace56ec769525251647f0843026e4b9b6102f1b2a105114c` | LP1 | 0/pass | 0:01.08 | 2719780 | 0 |
| `contracts.SdkInstructionBuilders_poolAccountMeta` | `dcde19fcf937315dc3d27914a38fb166f64f6fb7752c8e122b51e3b0776a7433` | LP1 | 0/pass | 0:01.12 | 2718080 | 0 |
| `AspisWeightsModelFinding` | `c256f592e36a17b067b9a9a7652b5a2b6f3378421c9dff50e57c61a576d94425` | LP1 | 0/pass | 0:01.56 | 3458596 | 0 |
| `AspisWeightsModelAudit` | `0cd4c3c90106520309c743c92213dcd9ace55168a8291ef4e9d19a2c59ea8bf4` | — | —/blocked | — | — | — |
| `AspisRefineEnv` | `bbdd3debb02187132cf5f07c9e4d39b880a1c95d123cc25d9d5749116015bd78` | — | —/blocked | — | — | — |
| `BindImpactAudit` | `4cef9f907c46aeee64d89fbdc967105f1262d74d4f2fcb0e5cb27f644225ca74` | — | —/blocked | — | — | — |
| `AspisDigQueriesEval` | `c41547d1c8601368605ab09f68c8c85d95e3bdbb677d705417dfd1ca83765927` | — | —/blocked | — | — | — |
| `AspisDigRound5` | `a4f76fc76cdabbf8f709ba884ecefe849383c2e97ed4075f8ec4e57353e89a65` | — | —/blocked | — | — | — |
| `AspisDigRound6` | `245fede4738560b0ee6ea2fdc657037650a69311d35387866029d77429fdf1fd` | — | —/blocked | — | — | — |
| `AspisDigRound7` | `ffaf9a18ac2032eb955d63ffa979e02bab995a73c066d523f17775a4e1b7863c` | — | —/blocked | — | — | — |
| `AspisDigRound8` | `d9c9bf44f9010c05c5b91d38827e58b1286159e062e25d9fec4147c2174ea0e9` | — | —/blocked | — | — | — |
| `AspisWeightsRound2Audit` | `9c40e336d3aa6208b67a66a88244d33d533368b6afaf9943a29b996f9fd746ae` | — | —/blocked | — | — | — |
| `contracts.RuntimeCpi_poolInvokeUnsignedFrame` | `e03f10c25e613b48292f9985850464a45eb3e2b6c71fb7c8005abe1802d6699e` | LP1 | 0/pass | 0:01.17 | 2719288 | 0 |
| `AspisParserRecordShort` | `e0ef6f2a7109cb64af49b07b92dbceb114a2ad70e07ee59c34e1faa9c324f150` | — | —/blocked | — | — | — |
| `AspisParserRound8Audit` | `89302965aabeb8b2224ef5c45bc285d2db9c0739e9dedb5218ceedbe1732b9ec` | — | —/blocked | — | — | — |
| `AspisMerkleRound4Audit` | `28328ded37dcbf90d954cafe901d3638a5ebfbc12f0cb14b69996c5bdfa8ca21` | — | —/blocked | — | — | — |
| `AspisParserRound5Audit` | `56eaf12d4a745d2260cf324cfe492a6582e3b8e97cf7dff063a19ac6adef1d66` | — | —/blocked | — | — | — |
| `contracts.CoreOptionResultCombinators_poolIsOkAnd` | `2d96e017880bf6d33273ad4e992419d78c6920ca2528188e85c542bdf970ca87` | LP1 | 0/pass | 0:01.17 | 2718032 | 0 |
| `AspisFirstBatchPredicate` | `d0bd9c7eee10255f0cba082446f8e79c06db7260a4d6aa69ce080577c5290bdc` | LP1 | 0/pass | 0:01.31 | 3451252 | 0 |
| `AspisFirstBaseRead` | `a76f7b78b2c736727134a18bfcebf5c39f3c82738cfb952de091847df4298dbd` | LP1 | 0/pass | 0:01.93 | 3125100 | 0 |
| `AspisFirstSigned` | `a8713062759891ab3f22b23ae6abaf18f3aa5178372b6fec5839d073da279044` | LP1 | 0/pass | 0:01.61 | 3125160 | 0 |
| `AspisFirstLazyBounds` | `c63c6b2d8d66a980315344ca39ec26855435bd361f239f6ac415cb5f81dd9343` | LP1 | 0/pass | 0:01.78 | 3129304 | 0 |
| `AspisFirstSignedResidue` | `dfb7ddb36885b146051c69ab4d6195b2fc1b7c0eea51bf8175b112afcce4e919` | LP1 | 0/pass | 0:01.36 | 3122836 | 0 |
| `AspisFirstBaseFold` | `22ef75cdb8f22a20a2401d16424260ecaf6598781e6ad2762dfdb0549daa71a4` | LP1 | 0/pass | 0:07.50 | 3245172 | 0 |
| `AspisFirstBaseSigned` | `72ba567733de1463a1da7103fe9c443697872bb0a7ee072ca7234c1a3828dd36` | LP1 | 0/pass | 0:02.44 | 3173200 | 0 |
| `AspisFirstBaseWords` | `cd6e4cf7b727102ebba122b4e39b7515510fedd4446ce285c58d51179d993abb` | LP1 | 0/pass | 0:01.44 | 3120208 | 0 |
| `AspisFirstBaseProduct` | `4e094c3dce07cabd50511b85ad4baada324e1f784b839d145f6c025fb98dbc1a` | LP1 | 0/pass | 0:01.48 | 3115540 | 0 |
| `AspisFirstBaseIndex` | `a71afeadf6c08f03c156289432d2c87675f1ee07579a55cc3b700533b567d73f` | LP1 | 0/pass | 0:01.51 | 3124592 | 0 |
| `AspisFirstBaseUpdate` | `bd921fdc42499eaf05fcb7afac8ebc0ddd81a96c2166f106561ffdc0faead78b` | LP1 | 0/pass | 0:02.36 | 3148044 | 0 |
| `AspisFirstBaseRowLoop` | `8eccb87e67a029eddf27e39e8755d9e90b9d41a2d71417b24000fe28b8890235` | LP1 | 0/pass | 0:01.65 | 3135616 | 0 |
| `AspisFirstBaseRow` | `5c90d883f0f44e7f8d1922fbd100d90376875c4c8da0db7413668dbb6dfd89fa` | LP1 | 0/pass | 0:01.29 | 3115884 | 0 |
| `AspisFirstBaseKLoop` | `ece68dc13780713246426af02cae4221972856e8dfbfbd3aa77682b0e3c907d1` | LP1 | 0/pass | 0:01.55 | 3129392 | 0 |
| `AspisFirstBaseLaneStep` | `f35fb5b1b7193476d6a15e9aee3df4316bd980a8463070fa842d09a32cba652e` | LP1 | 0/pass | 0:01.36 | 3123052 | 0 |
| `AspisFirstBaseLaneLoop` | `7b268997d922cbc86552d384bacbbc4e00fc31647c0a470ec38d01801f0ad418` | LP1 | 0/pass | 0:01.46 | 3122596 | 0 |
| `AspisFirstCanonicalReduce` | `b5b966f179b58f6f476eed760963a0a3e1f11de507a5629a1dafd7f807b8688b` | LP1 | 0/pass | 0:01.35 | 3121112 | 0 |
| `AspisFirstCanonicalFinish` | `251c75da0ff517c1e2d1a6053349657c66f139a0e2ed5011c4472d49aa963585` | LP1 | 0/pass | 0:01.51 | 3120668 | 0 |
| `AspisFirstDotStep` | `f6a3b237774747751a76b0c0923e63e22ddcec985ba839c0d417bfbef5119966` | LP1 | 0/pass | 0:01.43 | 3122676 | 0 |
| `AspisFirstDotLoop` | `68e01985ef04d7a634544d94e376ccdc55c44faa3e82761d56b8f1d3f9781821` | LP1 | 0/pass | 0:01.51 | 3123412 | 0 |
| `AspisCanonicalQRawRefine` | `0218ba34f407107a80901c6c8c10eafb78a20f6c36c0a7c1aed61c0b3d93db22` | LP1 | 0/pass | 0:04.77 | 3208456 | 0 |
| `AspisFirstCanonicalPush` | `85ddf9d900a242bd3684d90158760209a5b2e8220d507ed67b29eb32bd959410` | LP1 | 0/pass | 0:02.10 | 3129284 | 0 |
| `AspisFirstBaseCoefficientsStep` | `b5f9c14eacd1c969db0da23aa63e3c17dec5df46d8d98accae95a76af78fb153` | LP1 | 0/pass | 0:02.16 | 3145068 | 0 |
| `AspisFirstBaseCoefficients` | `389aa5e488447ecfc3a53fc7510906cb8fdec111b50489832f70b8578389164c` | LP1 | 0/pass | 0:01.63 | 3128736 | 0 |
| `AspisFirstBaseQuery` | `3b20ac67dbe53481c0081c1b9ee9311e26ad930f6bc0082e8c7000cbcb685fd1` | LP1 | 0/pass | 0:01.24 | 3120512 | 0 |
| `AspisGeometryValue` | `e91a42c4edc7091efaef7d6d56fcf02a85b8bd0f0489d8ab9d3c1e80c973b0a4` | LP1 | 0/pass | 0:01.24 | 3115412 | 0 |
| `AspisGeometryCircle` | `56b6099a206723dcfb1e41e4cb939c1dc8639f4410e4300c2d5791dea919368c` | LP1 | 0/pass | 0:01.60 | 3874972 | 0 |
| `AspisGeometryPowers` | `cbba347d3b5e3411e95aa19de5498901bffd58dac32a552bff7f30a9e360e881` | LP1 | 0/pass | 0:01.91 | 3877856 | 0 |
| `AspisGeometryTableShape` | `d953192aeae541c32409da57697a279701679daf04155202acb5cf3ca96a8e2c` | LP1 | 0/pass | 0:01.78 | 3893004 | 0 |
| `AspisGeometryTableA0` | `d1a7f69b350d152be75edde50d845ac516f43561d00c8f9d728bfb78b4d0f836` | LP1 | 0/pass | 0:06.08 | 3946368 | 0 |
| `AspisGeometryTableA1` | `ca973e440c661a045256bf58ec39e5eaf329a923a4cb1a5153c8b307c84526ed` | LP1 | 0/pass | 0:06.04 | 3946564 | 0 |
| `AspisGeometryTableA2` | `c9fe3735e966d0483f2600d4351537edfe88203f781d6927d67df0412f677aad` | LP1 | 0/pass | 0:06.06 | 3949508 | 0 |
| `AspisGeometryTableA3` | `a5f2bfa9588ff77817b9900c3d2df75445ee3fe56ee9b48dc3ac0a7d31bb5fe3` | LP1 | 0/pass | 0:06.03 | 3946916 | 0 |
| `AspisGeometryTableA4` | `f482dbcff59a386b1f70b6ef927fc4c41ffeeabc500273c70e9b8ae725dd43d6` | LP1 | 0/pass | 0:06.06 | 3947636 | 0 |
| `AspisGeometryTableA5` | `2937a111ca4f26f08d8d5097f77776d1fd69b96c53ad7cdca4fd70cfc4beff4d` | LP1 | 0/pass | 0:05.87 | 3948572 | 0 |
| `AspisGeometryTableA6` | `df9a41971f1c87795dc62b0b475beb2d2bba03a2a8a296a17305b09efc653782` | LP1 | 0/pass | 0:06.15 | 3951160 | 0 |
| `AspisGeometryTableA7` | `bb49500cc4680f2294e9e45766eb8c2ec4a469f3a6177baf4695abf4c79bd0fe` | LP1 | 0/pass | 0:05.85 | 3952412 | 0 |
| `AspisGeometryTableB0` | `eafcae694a7eaa849c4c19e100c595ca96972077b6ce30775de90ef11cc2e26e` | LP1 | 0/pass | 0:06.14 | 3953548 | 0 |
| `AspisGeometryTableB1` | `0d528b138a2619a96e1670d03d5ed8e2d88c35daac22343d0e7b6be36d6dc157` | LP1 | 0/pass | 0:06.46 | 3949852 | 0 |
| `AspisGeometryTableB2` | `1cf9909382d935d20d950256938436a8314cae160fa6654c35a654035c5fc1be` | LP1 | 0/pass | 0:06.07 | 3960036 | 0 |
| `AspisGeometryTableB3` | `3379cceb70f14437f26dd050c704e4f1555d0467f90aac62145efa2ce5b2d98f` | LP1 | 0/pass | 0:06.01 | 3953912 | 0 |
| `AspisGeometryTableB4` | `208b8d1ed8767abd07b3974e666b7f7774403957bc2a4d4f265a33cc3f69aa4e` | LP1 | 0/pass | 0:06.23 | 3953300 | 0 |
| `AspisGeometryTableB5` | `dcfa9df60bce87193b1a07686f984bcfc9fb07b3e1f0fa2a75177c9b03376270` | LP1 | 0/pass | 0:06.21 | 3954040 | 0 |
| `AspisGeometryTableB6` | `8eb5ac5586dae69dafbc678fa2ab1ecaba9f0aa38abf4ce7e1a6d96840ab6de2` | LP1 | 0/pass | 0:06.18 | 3955972 | 0 |
| `AspisGeometryTableB7` | `8a840d6a3f6ff439ffa749f5537aaecfdacb65d19ad6bc21fa3d3526328f375c` | LP1 | 0/pass | 0:08.68 | 3954928 | 0 |
| `AspisGeometryTables` | `3b86f717fda7a3a695b4fd7572ffac65288527bb14258d551cdb9421032efb2c` | LP1 | 0/pass | 1:09.08 | 3999560 | 0 |
| `AspisGeometryIndices` | `76f5f83512950c623f33521a2876ce879a590d94b1ed53434c566c954fdc038e` | LP1 | 0/pass | 0:01.21 | 3107364 | 0 |
| `AspisGeometryModel` | `36f268fa359ddbeb7337b5456cc866910565f2de7ed131cc99594afb0b2076e0` | LP1 | 0/pass | 0:01.68 | 3886404 | 0 |
| `AspisGeometryFastDomain` | `ab2d3ec290476fbe11600304ad12d23977638d3fe64281ca9705e22af00988fb` | LP1 | 0/pass | 0:01.60 | 3898832 | 0 |
| `AspisGeometryFastDomainCases` | `f01a377b8f2f9a3f2b7b817ad8c043a2bcfc5b40ccb86a8aa1fb5701cf39f2b9` | LP1 | 0/pass | 0:01.56 | 3889512 | 0 |
| `AspisGeometryQueryValues` | `13c628b5daa8393a0159bcef3fb482f10b56ffdf2c1ec359e2de68e27bc44ce9` | LP1 | 0/pass | 0:01.77 | 3904336 | 0 |
| `AspisGeometryBatchStep` | `9afae77c1aaca28c9e39c7da8851e92bbbe83b3856d4053df05f4ae4401b3872` | LP1 | 0/pass | 0:01.29 | 3115020 | 0 |
| `AspisGeometryPrefix` | `c7fa469002a83e286f4bc8d84e7a9b368430fd3f735a97d1f3ba7e957b46897e` | LP1 | 0/pass | 0:01.51 | 3129556 | 0 |
| `AspisGeometryPrefixAlgebra` | `4381e31f43f6605d0b4467babe094ec3a23388cba721fb44ef5c2038b8e3c29f` | LP1 | 0/pass | 0:01.33 | 3119920 | 0 |
| `AspisGeometryBatch` | `394962d60375650a125f911c36a30365a09f829dac56d6a613d146514305fbb8` | LP1 | 0/pass | 0:01.78 | 3134752 | 0 |
| `AspisGeometryGroup` | `c1206d210205fd2bea2b89e5c88d7789a88bde04dbbff0c633bb8fac25604d39` | LP1 | 0/pass | 0:01.94 | 3140076 | 0 |
| `AspisGeometryRangeStep` | `d08359199e4078f2a085b0f59f07c1e628ff8c35ac1465b36ab50a1c0a85d58d` | LP1 | 0/pass | 0:03.44 | 3931024 | 0 |
| `AspisGeometryFinish` | `b90b68f8e93f2f60c85c2ee20a7cdd8471504f42683849c0c40309696ba21e25` | LP1 | 0/pass | 0:01.49 | 3123480 | 0 |
| `AspisGeometryIteration` | `44c3b576956a9ba75b621bcb14409a2e6590797a96a365b9d749612d8e7b9e4f` | LP1 | 0/pass | 0:02.24 | 3914992 | 0 |
| `AspisGeometryRangeCases` | `f9dc87fd4fc8ca22daee5be5be854d5bf4ab2c999b767ca55adb985b9aa3e9c9` | LP1 | 0/pass | 0:01.25 | 3112464 | 0 |
| `AspisGeometryEmpty` | `309fcae2b8cdc599dbc399c445cbd8053f4d04ae6ed4cccedbfad66e2cb30d47` | LP1 | 0/pass | 0:01.46 | 3120344 | 0 |
| `AspisGeometryRange` | `a46c20f51d758d727de7d76b1e773b1f1f5100e307fe608eb28183d87c601ba6` | LP1 | 0/pass | 0:01.88 | 3907752 | 0 |
| `AspisFirstCoefficientsArithmetic` | `67aecd172dbb9c4fc8dba7632e4e57f16b3737046249907974b4bf39cedf8b6f` | LP1 | 0/pass | 0:02.04 | 3896840 | 0 |
| `AspisFirstBaseAlgebra` | `fd21a57c9ca815ba7abeb6e169964573e41b5c1f9ae053fd733ae2932de78e94` | LP1 | 0/pass | 0:01.81 | 3905816 | 0 |
| `AspisFirstBaseQueryView` | `bb4b460cd3572bd75c4ddb22609fcb90c604767f10701cf53a15b2475c6d43f4` | — | —/blocked | — | — | — |
| `AspisFirstBaseFoldLoop` | `983d7ddcbd87e00e76673396500747fd3eec1358caa883fd21114cc8c0c6e701` | LP1 | 0/pass | 0:01.85 | 3121440 | 0 |
| `AspisFirstBaseAccumulateStep` | `c31ed4ddfd4dd807e72588ffa63b2ab7044a01b6cef583dc1d81060c82baa956` | — | —/blocked | — | — | — |
| `AspisFirstBaseAccumulate` | `ff787ab57814ffb6c87fe3e518e03271f6b518ed4f3140919fd7e3b4e562bc30` | — | —/blocked | — | — | — |
| `AspisFirstBaseFinish` | `98cbf2bde7cfe76c893ca3a810b010f485914df2f412f86385a5666315ca147c` | LP1 | 0/pass | 0:01.43 | 3114628 | 0 |
| `AspisFirstBaseOutputStep` | `6f4ab235dfba9cf9190df8d9b75d659414064d554d7ac77da4356e9ee4cce182` | LP1 | 0/pass | 0:02.12 | 3136884 | 0 |
| `AspisFirstBaseOutputRow` | `743ad2f3da0367af2a733ac61888c68c098be65d3b10a96817d0170c419737d5` | LP1 | 0/pass | 0:01.60 | 3118864 | 0 |
| `AspisFirstBaseOutput` | `3eeea812edbd9b9e9382b38028e03d92d729e8b1a24afea44ebfe146e0b6a4a2` | LP1 | 0/pass | 0:01.57 | 3118736 | 0 |
| `contracts.AllocatorABICompilerSourceToELF_tryReserveExact` | `b479e82c16851177a6d13dae7349fa063822417be0fd84796359d9ff3dfe29ad` | LP1 | 0/pass | 0:01.29 | 2725148 | 0 |
| `AspisFirstHeap` | `d87e73aec4b5bc0a66c1ce0f422ef24b8c95f100af31756e5dd0a030954bba4e` | LP1 | 0/pass | 0:01.36 | 2736324 | 0 |
| `AspisFirstFilledU64` | `ecab64e39edf3c746fd10ffdeb8213c0c44c2b8fb6eca7655ea2dbf285f39977` | LP1 | 0/pass | 0:01.32 | 2733816 | 0 |
| `AspisFirstBaseStorage` | `a6bb3423d84ca0f071e018982c0acf9297d1aa1ee8de35f95ee5c8cb6604b8fc` | LP1 | 0/pass | 0:01.40 | 2745276 | 0 |
| `AspisFirstBaseTight` | `da3a7675c8049c243a0bc7ede085d6eb3a8d376fd4df952bcccbf2d5e8644189` | — | —/blocked | — | — | — |
| `AspisFirstBaseSum` | `2443f22edf43b42110e7adb237f8a5f56151dcfe1805ef5f9c5e4bc558b76253` | — | —/blocked | — | — | — |
| `AspisFirstCoefficientsStep` | `7f778354e8d36017bc94a04fb370d856ff1c119973317ce33a636557ef2bcef0` | LP1 | 0/pass | 0:18.40 | 3916336 | 0 |
| `AspisFirstQueryView` | `db7f0ac7042fbd11fce8cfd1f12a97cca8135a7c85bd4cdcad18d51ef829ae36` | — | —/blocked | — | — | — |
| `AspisFirstExtensionAddress` | `9c56c44768ffe1ea8ccd3cff158784272ef15331afaafdc5f05f7c2da9115d21` | LP1 | 0/pass | 0:01.59 | 3120180 | 0 |
| `AspisFirstScanned` | `ace64369fc637f81a253feacfeca3aa3833a82ad422f90aa5eb5512e66ff6af1` | LP1 | 0/pass | 0:03.29 | 3962160 | 0 |
| `AspisFirstScannedDomain` | `c6738253bb6e885981f089e567e4fe46bc53eee43c645eeadb5e88bb4c441fba` | LP1 | 0/pass | 0:02.39 | 3952432 | 0 |
| `AspisFirstExtensionRead` | `4bac3d4da7f57da09c4f9576c65139b90c89b1677c26d415e1892be6cb3d2372` | LP1 | 0/pass | 0:01.90 | 3944608 | 0 |
| `AspisFirstKDot` | `5244c7dce5441307cb9bffb102287fc7f9441c0acbc2d20ad1fd7b6dd1773d46` | LP1 | 0/pass | 0:01.62 | 3118388 | 0 |
| `AspisFirstK4Step` | `0c361f9adf247f733e2676b14cef5cd3b244801520d87e35a1da5f08ff43225f` | LP1 | 0/pass | 0:01.73 | 3124772 | 0 |
| `AspisFirstK4` | `960b54c587313200ae2afab027df129e14b0c24b4c45340ce4c13f90653d31ab` | LP1 | 0/pass | 0:01.84 | 3130636 | 0 |
| `AspisFirstExtensionStep` | `838176d7c17dead0e7d0be9ea0a8bcaa59c57d67e7e83b05fb2e83dd7db06ee2` | — | —/blocked | — | — | — |
| `AspisWideLimbsRefine` | `dc8e7e9d9f29e0e06480a2af70c889495c77d40815ed221a38a12e514f662917` | LP1 | 0/pass | 0:03.89 | 3120504 | 0 |
| `AspisFirstWideQ` | `c9280fcf3c46affa9a5de4dbd3729dcd3b4aca129faef1229efd2596b88c8b30` | LP1 | 0/pass | 0:01.72 | 3117944 | 0 |
| `AspisFirstEDot` | `c261798ef5add13503b517f0e2e898f8cd81717992c049137959e687b9baa283` | LP1 | 0/pass | 0:01.83 | 3126572 | 0 |
| `AspisFirstFinish4` | `9291ccda3158c472426e17d0e05e7ff7c9303cf32350eb5ef0d32d32b5e1a22c` | LP1 | 0/pass | 0:02.22 | 3129700 | 0 |
| `AspisFirstExtensionLoop` | `e51e08689648ef1ef0f60361a8c822a4dc931b201e45f1ad4446b4b723c99381` | — | —/blocked | — | — | — |
| `AspisFirstRightRead` | `7754a8e91db5f5144bcb4211078a7dcb79d1a56d7f3683f381322b4e587bccb0` | — | —/blocked | — | — | — |
| `AspisFirstPhysicalDefinitions` | `5238c09352f46a486727fa9faa8379cf4d1f0f8ff38f5a8e8fb04850363f34d4` | — | —/blocked | — | — | — |
| `AspisFirstCubic` | `4950918f279e3aa4fc866487b1edb152dec62b969fae7d93635ae6803f1e0c9d` | LP1 | 0/pass | 0:01.73 | 3128988 | 0 |
| `AspisFirstCircleRearrangement` | `fc5ecc40f9a9af74ef5d6ff90c76f66bcb5dbc73050d27fd0e82aa8f47d55bc2` | LP1 | 0/pass | 0:02.03 | 3899948 | 0 |
| `AspisFirstPhysicalAlgebra` | `0705335bdcd853e178394e480a9105cf9c523158b2510fe431c54b1b5ecd699d` | LP1 | 0/pass | 0:06.47 | 3949624 | 0 |
| `AspisFirstPhysicalWord` | `5141161200dff0be818b8389f3dd3570b12a7ad635b87121c76604f5c87499d2` | — | —/blocked | — | — | — |
| `AspisFirstCircleEmbedding` | `f2cdfecf25c09fd80a631cde89fae4e2cc44497fce179aa1e2f46eae43481988` | — | —/blocked | — | — | — |
| `AspisFirstChannelSum` | `d00895171d061f52cec7832a2226beab5dcb2371b69df4970f05af299c9ba80f` | — | —/blocked | — | — | — |
| `AspisFirstBatchModel` | `2cf77fb15eb91ca05eacb92fa533c4d2d21f3a86600b2611f39b44dbaa5e0f31` | — | —/blocked | — | — | — |
| `AspisFirstCoefficientsLoop` | `85ef47bcd4d743bbbfaacd602ab5cd51c629a0bbf15b19fa867dda129edc6178` | LP1 | 0/pass | 0:02.46 | 3913280 | 0 |
| `AspisGeometryQueryCases` | `387076bd754f988bf8e7b3e7211a7d48af5908aea88bd671af54d32ad1692fa0` | LP1 | 0/pass | 0:02.57 | 3906856 | 0 |
| `AspisGeometryJoin` | `48b3a370016939c553195bc03cf032f5782f99c9318b07bc1d680f7aa8f12d12` | LP1 | 0/pass | 0:02.35 | 3901080 | 0 |
| `AspisGeometryRangeDomain` | `eb2cd44271d1b705f1db6c60ce2c08483faee04acf25dab154ffcced5baa4671` | LP1 | 0/pass | 0:02.28 | 3913188 | 0 |
| `AspisFirstCoefficients` | `ac194c465efce47321990aad61d28d46f99d1c5d561512cffb55a3f94eb04ef8` | LP1 | 0/pass | 0:02.27 | 3913388 | 0 |
| `AspisFirstPhysicalRows` | `140c8d268c007de2f96af822267489318ca456a4bc4a12caa34d6354381bb48f` | — | —/blocked | — | — | — |
| `AspisFirstE4Step` | `59219545152f2de088439f85e4e56532d42b1f3a5517299a3e32cf1dc0182134` | LP1 | 0/pass | 0:01.81 | 3126600 | 0 |
| `AspisFirstE4` | `c7ceff513960d84b1591ac6882ee26cb67d35ee883ba5d3785d96f8c7e1e8a2e` | LP1 | 0/pass | 0:02.10 | 3130132 | 0 |
| `AspisFirstContraction` | `ec3034f0da8c338b2335f8c9b53fc425ab5627f7e884e0cff9a3d4c03a88a4ee` | LP1 | 0/pass | 0:02.41 | 3130108 | 0 |
| `AspisFirstBaseContraction` | `b29fe9c1afbcb632332b19cbea84d07a15d37449442232d4a6fdd6e19979d362` | LP1 | 0/pass | 0:02.24 | 3134644 | 0 |
| `AspisFirstExtensionContraction` | `c4765ac9536b16840aff3e6c43e04910a60470923db5dba920d469c4abc3651b` | LP1 | 0/pass | 0:02.31 | 3131940 | 0 |
| `AspisFirstBatchCalls` | `6fb41eb1fab6c0c3da59463e0a43268de2fb64f6828a3ce17e61955e45b38e31` | — | —/blocked | — | — | — |
| `AspisFirstRightIndex` | `3bae5aaa7fffbbe6e80f895b46d2cf54e589316ce9e5735458907d6ae98cab30` | — | —/blocked | — | — | — |
| `AspisFirstRightBody` | `643c0a6e2def858c884f90b6f37dce8ba0b1c07ca99516decfd5a46dabfcc59d` | — | —/blocked | — | — | — |
| `AspisFirstRightLoop` | `2ad87c9b6ce818ddf2783a8895cd5651f5a79f727eef036b2470ee746dbb0eed` | — | —/blocked | — | — | — |
| `AspisFirstBatchPhysical` | `b4bdd77b048feff99e9eea9bceb2f723892019d13885902f3d39bda4116e3b27` | — | —/blocked | — | — | — |
| `AspisWideEqualityRefine` | `266ef5858773265e6a748fa509bc93b517216e563976b46cfa346c288de6690d` | LP1 | 0/pass | 0:06.56 | 3130952 | 0 |
| `AspisFirstPhysicalComparison` | `6b2acd054d293fd2afb4342582d5284cd0732e0a55688ae59774e17c84a415d5` | — | —/blocked | — | — | — |
| `AspisFirstGammaProducer` | `ac37064607c9d8e8cf5f2f4b34e83a88f537f26269f2d9a33d77776e220abade` | LP1 | 0/pass | 0:01.51 | 3115348 | 0 |
| `AspisFirstBatch` | `a776b6789027e95fb856356a28f3b1b8c8997fdb0df2b9c7231d2ca978979108` | — | —/blocked | — | — | — |
| `AspisFirstParentCoherenceFinding` | `7d0d8e5f99d32325b4e05e2772f390f086d438488fa182c0813fa53f38f5cc97` | — | —/blocked | — | — | — |
| `AspisFirstRound6Audit` | `cde82e39243ba09ddea2d3570b4012c60745d939175fe5b26ab01465fdd25438` | — | —/blocked | — | — | — |
| `AspisWeightsLibraCompose` | `55f365881c9ce34e177a050468cded4b87da608d1fe4cb5e899cd486d397f53c` | — | —/blocked | — | — | — |
| `AspisWeightsDomains` | `a71b7f2f86e1a3ba49dafa86072d90da9bc7c29de98075aa8bdb4a70d0831bbe` | LP1 | 0/pass | 0:02.21 | 3991092 | 0 |
| `AspisWeightsRound4Audit` | `4158402805855125d853368e88eee27b97ecf3e9d8673c0c0f22d01b5dd15b87` | — | —/blocked | — | — | — |
| `AspisPoolSuccess` | `6904a1a0672ea510690cf64ee00ab8a8d560b4c807c92cd48c8b2fdb5df171c1` | LP1 | 0/pass | 0:02.16 | 2755692 | 0 |
| `AspisPoolDigestCodec` | `0cb0dbcc1a6a0a2b9ea815226c02610f946fd023b0e953cca9fca1e59844c69d` | LP1 | 0/pass | 0:02.05 | 2747936 | 0 |
| `AspisPoolDigestRoundtrip` | `793eb1bc6ae1b11dece0a664ebd7e019aadb26f907b5315858cb1e798dda1dec` | LP1 | 0/pass | 0:02.15 | 2755004 | 0 |
| `AspisPoolDigestInverse` | `a7225605d01ea692bbb7c29f75ca7026c0616bb9e1a50d5885a405bba408f8fe` | LP1 | 0/pass | 0:03.58 | 2764352 | 0 |
| `AspisPoolRequestDecode` | `9e32d3b56724229c83b6702a59c22d5281e095f17732ea7e1a0b219f9b66753e` | LP1 | 0/pass | 0:03.38 | 2758376 | 0 |
| `AspisPoolPaymentWire` | `d4b6fa95c296e5b75c4652f6c523ead9941c971a669cdbf2384b3d9476c62836` | LP1 | 0/pass | 0:29.26 | 3100648 | 0 |
| `AspisPoolPaymentValidation` | `aca0566d0086cdfd75a8c4b1ff119bad1aefd39d993fd988e7b6585b0bfda05e` | LP1 | 0/pass | 0:02.00 | 2735684 | 0 |
| `AspisPoolPaymentInverse` | `63417c3d4810d018cc7b972b1a22f2d5c74e7f7be4b6d64f6aa1222c65a0df7f` | LP1 | 0/pass | 0:08.12 | 2806020 | 0 |
| `AspisPoolRequestRoundtrip` | `feba70de4cdb4afbcd8cd51493a8beb6f57a58699195a47a0b8799412ce8b9c9` | LP1 | 0/pass | 0:01.73 | 2734672 | 0 |
| `AspisPoolPayoutCodec` | `49ce70ab50e793bfa090057b6e9cffd3ce15a6ccbf315b45839115db9c0c1417` | LP1 | 0/pass | 0:01.92 | 2739600 | 0 |
| `AspisPoolDispatchPlan` | `b3d57cc2c4ba99f243c67189e28772dac4b35dc380c4478e19361e93067ade6c` | LP1 | 0/pass | 0:03.02 | 2758908 | 0 |
| `AspisPoolWithdrawalDelta` | `73c8272c36fa3301a9ed6ff107354b34e29add6248eb90e3cf1a592e80fe8997` | LP1 | 0/pass | 0:02.77 | 2750012 | 0 |
| `AspisPoolWithdrawalAuthority` | `cd8e65dee488e2aa24f7e323aa91f2bdfb9137eb5fd2b315a7be8137c3aff8ce` | LP1 | 0/pass | 0:02.28 | 2746264 | 0 |
| `contracts.SdkInstructionBuilders_transferWritable` | `6656cacc7f5a2f762931cde7aa16c007636280d9a731d25415ab25a2a7d34847` | LP1 | 0/pass | 0:01.35 | 2719616 | 0 |
| `AspisJoinRound15Audit` | `71f44fd37abadc68c9ecb89a5b8f87e82e60b4058e97d89a48b4e6c80a828804` | — | —/blocked | — | — | — |
| `AspisS1MaskFinding` | `3a9669da77fb04cf1948a3b35de462cdfbad41b45c397dff6ff0ae9976ef9cd4` | LP1 | 0/pass | 0:01.43 | 3108836 | 0 |
| `contracts.SdkInstructionBuilders_assignWithSeedWritable` | `1fbec32a9b311c4231953e9113b19820b63ae841360a833e5ce935748a35f8e2` | LP1 | 0/pass | 0:02.24 | 2719816 | 0 |
| `AspisPreparedBounds` | `f3fb9855ad63b0a1fdce04eee6e77c113f9b3db631fdcd6ad1f9cf95225dba9c` | LP1 | 0/pass | 0:02.84 | 3116340 | 0 |
| `contracts.SdkInstructionBuilders_allocateWithSeedWritable` | `bdf853bb68953117d71d5ef815a1cc7fb5ad966f65e042ccdea834910d6e805b` | LP1 | 0/pass | 0:01.83 | 2719772 | 0 |
| `contracts.RuntimeCpi_RuntimeReturnData_invokeForReturnData` | `1207ef2a68b0b6523bd214056f6a258490162a1076409e73a6cae8d6c0ddc704` | LP1 | 0/pass | 0:02.63 | 2717588 | 0 |
| `contracts.RuntimeCpi_poolInvokeFrame` | `7597a13802536071a87620779a943693444292666cae86d83782b4afa726c443` | LP1 | 0/pass | 0:02.66 | 2720032 | 0 |
| `contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes` | `8251b1fe29188003a1392726222fe715e9340040209085397699c3447513fa26` | LP1 | 0/pass | 0:02.35 | 2717872 | 0 |
| `contracts.SdkInstructionBuilders_createWithSeedWritable` | `3a6f9ff7acfbb6324973bf79ac2727cd9bb94e853a099a4c03051aa92c485e50` | LP1 | 0/pass | 0:01.86 | 2719888 | 0 |
| `AspisJoinRound16Audit` | `db20b5fcf7de7b9e133a35cc4a9ad118c6614b32efaa49575bfb39d748f45a89` | — | —/blocked | — | — | — |
| `AspisGeometryBatchCases` | `ecf3e48546bc3765192e9b7262fff843056a28ba8ed8faac7759fc30b5221867` | LP1 | 0/pass | 0:01.61 | 3115476 | 0 |
| `AspisGeometryAudit` | `ee5dd4234c342a4f070e50664d007051d4c2e225f7f906e4046ebc6b0096a985` | LP1 | 0/pass | 0:02.75 | 3891088 | 0 |
| `AspisGeometryRound2Audit` | `1122dc89559014c99784b52dd04f3e55eb855f5d75e5dac566e2db25158b1813` | LP1 | 0/pass | 0:02.44 | 3883172 | 0 |
| `AspisFinalKOf` | `d1980d16be7e6b3e4c4ebca48dc3f1e556ea56a59793dcc92480f2bf9060135a` | LP1 | 0/pass | 0:02.22 | 3114948 | 0 |
| `AspisSemanticMaskPower` | `f74b3efbc43abfb0feeff5ec5aaf40d00805530d344c55f2756c422306c08abb` | LP1 | 0/pass | 0:02.07 | 3119120 | 0 |
| `AspisSemanticPublicSerialization` | `e35d55493c7067bf2f3cc1762cb8eea286472820cd0d71bcaf65f430209826f4` | LP1 | 0/pass | 0:11.95 | 4012644 | 0 |
| `AspisSemanticByteCodec` | `d5de3916acedcbb8b94d5c8413659f2ab75aece4b1519392be1f33c24dee6e85` | LP1 | 0/pass | 0:02.34 | 3941968 | 0 |
| `AspisSemanticFieldBlockCodec` | `76827c6796fd56bca6d98046f44e82021b7fad178577d3dc1df78b8881cf5516` | LP1 | 0/pass | 0:02.42 | 3951724 | 0 |
| `AspisSemanticIndexCodec` | `890a4380d7bbcada4381bea437e7bbc7f7893d0d8c40cba4a824eea978a0490d` | LP1 | 0/pass | 0:03.34 | 3965032 | 0 |
| `BindPublicEmission` | `bf1ec0eb12a46af941bee6fcb1728ee555716cd90d7aaa5d437b982017ae400a` | LP1 | 0/pass | 0:14.34 | 3966880 | 0 |
| `BindValidationDigest` | `1f0ac565def33e6237caf7b611975d0a3185f0671ef4e4b3a8d6231556aa9bea` | LP1 | 0/pass | 0:04.09 | 3966476 | 0 |
| `BindValidationPayment` | `7aa2211202a874f131c25dda229277de024db1b4d60927c2d89f508a0f71f397` | — | —/blocked | — | — | — |
| `BindValidationTransition` | `a7b1b6a3d798ed6f470a491f2c43b92de0296688ed0b32f96d9233f7292a7c2c` | — | —/blocked | — | — | — |
| `BindValidatedPublic` | `cdf141f2a44b48ecac3c60349615f37facec787d545483b7be972615ff6d2886` | — | —/blocked | — | — | — |
| `BindPublicEndpoint` | `9e34a0dd93e525fd21b51b3d64d9d02ecd4c610f8bac6d76903227d098bffb56` | — | —/blocked | — | — | — |
| `AspisFinalRoundsAlgebra` | `5a44587c85abee8db18a9926b7439b0b5634f3420190cfc86edc57862c9dc007` | LP1 | 0/pass | 0:01.34 | 2194068 | 0 |
| `AspisPoolTerminalRanges` | `9406b14d2bed6bc04db3364c5fe43fbe53c8f12c3736761a2c69eac427d02226` | LP1 | 0/pass | 0:01.83 | 2728324 | 0 |
| `AspisPoolWithdrawalPlan` | `46661e7c649577d7c4511e6149afef4fda630c63e1f043636e6775ee162b7867` | LP1 | 0/pass | 0:01.92 | 2743036 | 0 |
| `AspisPoolWithdrawalIdentity` | `c506b56a1afd42d7b37563a85522e39a2eff83452ce615beca448400d3d13cf2` | LP1 | 0/pass | 0:03.94 | 2785192 | 0 |
| `AspisPoolFixedIds` | `8cfe7fe2bf2a3bfd074f76928a9f30ead1b2b5059281943b7e98f3b6096c296c` | LP1 | 0/pass | 0:04.26 | 2770352 | 0 |
| `AspisPoolWithdrawalAccounts` | `e8b570342be00670ea32d99f105b929a340bb54b5fe77272c90ae9d156c7e1b8` | LP1 | 0/pass | 0:02.40 | 2747380 | 0 |
| `AspisPoolTerminalPlan` | `ce787bc5e0abce9b412374794184040010da8b632c3de55b88c20bc74d01a007` | LP1 | 0/pass | 0:01.89 | 2740024 | 0 |
| `AspisPoolPlannedPayment` | `9f5bb335df20e0a80d4d1ceed3831c3b91df7cadca1e1eddc749ae5ddd56918a` | LP1 | 0/pass | 0:02.14 | 2742412 | 0 |
| `AspisPoolWithdrawalModel` | `3dca6330e3d188af92999b1aadda8c93a7babec80e5c7591181f9e9d6695bb1e` | LP1 | 0/pass | 0:02.50 | 2755132 | 0 |
| `AspisPoolWithdrawalInfos` | `00eef3c5ad23d031f0e24ccee6054a1fb55c12d593c4030fed8b06aee51f5cf8` | LP1 | 0/pass | 0:01.84 | 2735632 | 0 |
| `AspisPoolWithdrawalSettle` | `f4b461d0177235776d594229cce265d67fde7c7af39d18a4302a1527ebdccc46` | LP1 | 0/pass | 0:02.04 | 2745368 | 0 |
| `contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoData` | `e025213c0c37387387305f12debd7e04200a78619b490201c82b9099b6e12425` | LP1 | 0/pass | 0:01.72 | 2719996 | 0 |
| `AspisPoolRuntimeWorld` | `f38a5c1216acfb7f6967b6b4d2ed54e7baf3fb20e914a23c4417317c067ba923` | LP1 | 0/pass | 0:02.71 | 2760108 | 0 |
| `AspisPoolPlanWorld` | `872b09c103dc933750cb748a9abf1fe2e38f4e0a46c44e86dbcc7b6b801a56ce` | LP1 | 0/pass | 0:04.29 | 2774504 | 0 |
| `AspisPoolStepWorld` | `05b81694e6d03053346b640a422c5cfb52f76040de0fd8167ab2e2f1149d3144` | LP1 | 0/pass | 0:01.75 | 2733896 | 0 |
| `AspisP1AccRound8PoolAudit` | `7fcc930590d4e373def0b794ea97b5ac046ccc427762502cf0169bfa5f07da7d` | LP1 | 0/pass | 0:01.81 | 2729216 | 0 |
| `AspisSemanticScalarKernel` | `11c52e0a0d6b9d34fb1358cc704273d9472a69a49190ed646dad81b2c47bd540` | LP1 | 0/pass | 0:02.61 | 3940616 | 0 |
| `AspisSemanticScalarFinish` | `8fee6f2c0dbf9fd4fe868fbfa8f2563d175fe011c72be470be3c5c106440006a` | — | —/blocked | — | — | — |
| `AspisSemanticDigestInsert` | `8a5a1da52056173be5a09f3e6ce43ab36db99ea3e9a8b58b262d691e39d94946` | — | —/blocked | — | — | — |
| `AspisSemanticModelInputs` | `29528f9891b797f06afc3013ae227504d8e8d369c524a728b8471106054e1fba` | LP1 | 0/pass | 0:02.72 | 3961096 | 0 |
| `AspisSemanticAbsorptionKernel` | `c5441952d14cd3fa9060bd75236f2be78d8aea72a48740b5f52c0f8cbd7694b1` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleInitialMap` | `32170fc0fdfa415eb2940f4bffc5402020530f3b2f1fa4fa28b77d43354ef90d` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleVariant` | `9e8a093132f753a1c07746aff76311f463369f7698afa2195549b294e308ea6b` | LP1 | 0/pass | 0:02.33 | 3942620 | 0 |
| `AspisSemanticHighSum` | `6fa79ef405f0dc4e9bd2862cb90aef3e9b18c3c225ea25cd806830e63d9799fb` | — | —/blocked | — | — | — |
| `AspisSemanticHighRanges` | `3a7aac9eda8b22923ed28ba66bdcd00507525669ed2de6a967428078563d27a4` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleValues` | `8b77eafc9a44216202dafc568a8dc5ac3f3001fbc43cd3f41493d2d2d1d624d0` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleSetup` | `de9cc67b9c9064c0c1da2b9b18dde5b9d6af44b6cf82e031e3d7cf2225b45fc5` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleAccumulate` | `ffd384a873a555d5143d1b980fda939a4332bbebc200c0c296e77cfbc7cf4dd7` | — | —/blocked | — | — | — |
| `AspisSemanticPathKernel` | `c3857c7441e95867df5fce60f7cd472144fbd51b68bcefaf9f0d3c59c02ab961` | — | —/blocked | — | — | — |
| `AspisSemanticPathAccumulate` | `e99ad95e8a3f80353513232e907fdf97ff700ad0d41e010e520f50e20d085c2d` | — | —/blocked | — | — | — |
| `AspisSemanticSharedPreweightedUpdate` | `999fd3f11601b5c8d2a3426a830cb99f2e26db64a061547e1b06c934d9e808ef` | — | —/blocked | — | — | — |
| `AspisSemanticSharedPreweightedLoop` | `0534f4f0596c2defa3e6e31bbe61f1d273be9a75ba67a1ef7621af9ff23bff19` | — | —/blocked | — | — | — |
| `AspisSemanticSharedPreweighted` | `ed02f1b754734bf69d02405bebbf026238d156f2f2161c3d35b850b3562b2be7` | — | —/blocked | — | — | — |
| `AspisSemanticValueBits0` | `371644cbb4a32e5c7baa596e1adf5add2dd63eaac2e19eaa4ffafcd17bcec236` | — | —/blocked | — | — | — |
| `AspisSemanticValueBits1` | `913a531892d7a0f729581debb06268ceb2b1f0905f12340b57fe7be6676d8abe` | — | —/blocked | — | — | — |
| `AspisSemanticValueBits2` | `5b4c6ad2948ab79279f4dae4f3f32b59da47d757209fa6e7b79940b876b719e2` | — | —/blocked | — | — | — |
| `AspisSemanticReconstruct10` | `449e1ce04c8b040ddcf631f09cf809cd9c02a2a816c87a397ddcad364042c483` | LP1 | 0/pass | 0:04.38 | 3967792 | 0 |
| `AspisSemanticValueRange` | `fa2de53488fddcd7c65b32e9b78ffc527fbf28570c9abc6de5ddf76383b62805` | — | —/blocked | — | — | — |
| `AspisSemanticValueFactor` | `0350cdee06ebfa9a1f9ce542816cd4b677528087cfa1c882f4bc556292a0bb47` | — | —/blocked | — | — | — |
| `AspisSemanticValueSelectors` | `1412cfc18f91b786b84543fdede26b0098fe625751256c3af864ade1656b75b1` | — | —/blocked | — | — | — |
| `AspisSemanticValueAccumulate` | `13c7bff10fb700a681eafd3c851a4fff4cd07ee83b3d5ccc7d90e4c9712a24e5` | — | —/blocked | — | — | — |
| `AspisSemanticOccupancyLoop` | `b9aeae7efefa38bb57f030b131a94c750bce0e908e48431d10e7333625874f9c` | — | —/blocked | — | — | — |
| `AspisSemanticOccupancyKernel` | `b3eeeb4d621c28c88f6b729fa74f9cb4054a1b66ea5c88b9f7e75cdfd5c07d24` | — | —/blocked | — | — | — |
| `AspisSemanticOccupancyAccumulate` | `adefad03a9470d50e4fcfe80cc7b2c80b65c1ad8438bdbb18439250103031810` | — | —/blocked | — | — | — |
| `AspisSemanticPacked` | `5ffadc1c3b012fd8f09e6299e013da25fed48ae726c55a9a1199d4d11dd1f9e0` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonGroupStep` | `d10ad623caba29121ee8f4714dc696ff127c02572f0c17b66844042c4ae26116` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonGroupLoop` | `ce67650efbbea97b953dbe89a194a70973a3568a2e9a8745f91e59cc95cfb518` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonColumnCell` | `f8a2ec4ab2b7c14714238a220629b6fd68e328ad838d075dd5a0b43f5f1277b3` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonColumns` | `9b7f16c7e1490366f7cdf57fb2ba726d4fb355d75eb3a764999dfee40d896361` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonOutputCell` | `e7c244a305b1436436986e2d4a02e078cf4a0f75c2b2b71272e74b33f26fb40b` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonOutput` | `0cea1ba0de3fd21d442c11f0a04b5a33180c90891edeba60a9f7379f8152e8f5` | — | —/blocked | — | — | — |
| `AspisSemanticSelectorSplit` | `96742809a4abe2ceeb59956bad4dbb61190900c27aadce91961558efed6fa31d` | — | —/blocked | — | — | — |
| `AspisSemanticSelectorExpand` | `a13f6b35b2a6287f71a8640eb36958031bc5c45023e72a54e0cf16bc20975da4` | — | —/blocked | — | — | — |
| `AspisSemanticPointSelectors` | `6831e4d397a71ebab01a123dd1a9ff6967c851c902044e85909b7aad06037eca` | — | —/blocked | — | — | — |
| `AspisSemanticSelectorBits` | `a2457a15cf95b654004fc2983131bdf34aff1c39ecc66c45d5f3d3424bf68c8f` | — | —/blocked | — | — | — |
| `AspisSemanticSelectorModel` | `ed2b81d6b618b96b0fdba4ab5fce99f8f240d00a770cadbd21fd5d549d010059` | — | —/blocked | — | — | — |
| `AspisSemanticScheduleModel` | `ab6b6296805b53d2fd0e9a5e6b26977868f5bf05a3a79c8f42cc86c15c1445f5` | — | —/blocked | — | — | — |
| `AspisSemanticWindowAlgebra` | `1624bb2d3899a27774d07c95ad701db16a2d00c63f86730f37bdeb02f9b1ece7` | — | —/blocked | — | — | — |
| `AspisSemanticScalarWindows` | `6af7ffac491020ad1d7f1a303c5d5b3c9743612d07810693e4f034830ae80d7d` | — | —/blocked | — | — | — |
| `AspisSemanticWindowPacking` | `7aac790a968692b33d5f87ff4582062f243cf771073d28a4bbe2d01cff989e86` | — | —/blocked | — | — | — |
| `AspisSemanticPackedModel` | `6d612f8a20aff33f5ae4a97f7f84837a5b164d730744bd04c1798b35122dd341` | — | —/blocked | — | — | — |
| `AspisSemanticPackedEndpoint` | `ef4ff144122e03ec0a4811631ad52487c84d6a39462c6d7b87a06c0b7f696874` | — | —/blocked | — | — | — |
| `AspisSemanticExactPacking` | `3f4e06a88bdad140ad6d8d93b465a2b79856322a904f1c9bed9bc4674fdd1bc1` | — | —/blocked | — | — | — |
| `AspisSemanticPackedLane` | `780be8ab989cacdcf75b3b8456a15641b8063d6edf248ff6c4b18159841583a2` | — | —/blocked | — | — | — |
| `AspisSemanticCompositionRead` | `62c4807f3ccd46b0042de3e25578efa18d56dfe57536abdcbe6f3b878a1f5e88` | — | —/blocked | — | — | — |
| `AspisSemanticCompositionColumns` | `d005805bc77b27d3c38a61fe24e12753f3b9f834e0d5468c2d11cb7fe63922c7` | — | —/blocked | — | — | — |
| `AspisSemanticHornerLoops` | `04692a054081dace9b098259d7a4a97e6a8e93ebf514100e2c1347471d16fd46` | LP1 | 0/pass | 0:02.66 | 3943760 | 0 |
| `AspisSemanticCompositionHorner` | `fa7910ff12375fd7c97b9a29df2ca48ca72d797df2163acdac086cc1e3304c11` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonExternal` | `1673fdb74409123ea96aebd30fbae5bc0d25ce1a3838932d4743364deb10443f` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonDiagonal` | `6671941ee61ce7a4c9953b427609d3f31b51c037ba55f8c85c2fb5247b83acb6` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternal` | `2162db2c035609b0c7c4ea7d19188637b91c934695ef19d2c08f90d39093f290` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalRound` | `7fdfab7bcc75320d093c14df04fbe833577520beb0505a417bd7a20d05047cbc` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonFullRound` | `523865c6a43dbac73214332793c2b7f4e50599aa50a9a319b7872237de930eec` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedMatrix` | `e193ced854a74919bcae4d4790e5fbd32d3250f963605f4821ffe6f1246981f6` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedCheck` | `e1ea4641c1278ad713d3c3c2b0cf11b494d619ae71e4bdd5796b165a093950b8` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedTail` | `c06b53382a9dd3ed15df437f938119753876f84eebab49697bd196547f32b1c5` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonLocalPacked` | `d10cdd2c2fc0430b061f3a8ee97d939ee93ce2bf79a75188291090d235a2a91e` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedGroups` | `7eb5353c30f0df4f2f6a61a6865e9003c34aafebd4f8897f86f51f53b14f1fff` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonMap4` | `cd6bb3cc92eb9d76ddf3d0dd86a2dd78cb6db01be50481f9da5b9ba8f5687e85` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedExternal` | `198590e66c6c9fac3283078e6a2fa98210fb600bcab9019ad6cdb69d263a16a9` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonPackedRound` | `a426cd95b4448cc16c24ead1138bd9b477738c256f83bdd873d0d0e2cfdd55f9` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonM31Round` | `117d75b449fca3481c8c68149d52df90516cefff4f556d4061d7aa17cdfe47b7` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonConstants` | `12d8bc9840ea0590f37d0ca6e1277be876468f62d41aa036d1782f89903b49c9` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonLeading` | `292e1527317b046feead50d7db37f4d4c4d7dd27411e165dd1dee1b5fcdeb1ba` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInterpolateLimb` | `61e611e90ab056915f6a923a5e534297247b45e956eccd7d3fb48ee833560d5c` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInterpolateCell` | `22f7f1276d9d1d7f9859b250c841b8e36fd5f9b516da0ab61e4e8775182656e1` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInterpolateColumns` | `9b6a3b9bab7c3b23b7329cb3ce3058e5f8ac68dee95f1253d1b3b33df0d67a9f` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonFullPair` | `43ad57e6f2bd2f0d363ab6cb58a2db2b255f08a259834fd77ab57d8507c3a987` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalConstants` | `020c740256d7aa8aba829e3009da8728d3ed000ac2f3a4fc26ccd31bcb94a4d5` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalMaps` | `2452abc394e7046526020905db9089e3a76ac87c19714a7ad7ab7075539f0d47` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalVectors` | `baba81ef57aef2367ee4d8b48fdbc298c20feb9ef75971faa8decdeb7e28b683` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalSum` | `f1e5ea181b3ce9f9e6d84a3494fb99fbdf04b806d09a67402bf3478bdd0e3ecd` | — | —/blocked | — | — | — |
| `AspisM31DotRangeRefine` | `6a96d1e40fac5b9ff91b7178bebaadf656e3b3cb72a64cf4f693b9f38c330c00` | LP1 | 0/pass | 0:03.45 | 3138528 | 0 |
| `AspisM31DotGroupsRefine` | `a5d8422188344730d173b87e19b3725f5c90e3f24ae5209e6e70a066075ea4f8` | LP1 | 0/pass | 0:13.06 | 3144844 | 0 |
| `AspisM31DotSevenRefine` | `2ce85497a0e4010be36a3ad08edf4fb215954f4179761e1d6b3ffedeadd89244` | LP1 | 0/pass | 0:09.10 | 3186796 | 0 |
| `AspisSemanticPoseidonInternalEven` | `5c1ae8c846709db5e9254b2e85bccee0e7a72edb16c41db879c193bf64f9e570` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalOdd` | `4bdee4ea8597c7ac32b90fdda8addb2486acbf29cbe93fa9dbe21f6efed5a5d9` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonInternalPair` | `4099f1058a9b02b0d83377440dd3b4756fc0458b537396f98ab53f9f74dc74a5` | — | —/blocked | — | — | — |
| `AspisPreparedChannelRefine` | `8314893afd66102a40b483f468532d694de618490877fc52173dd1683f807025` | LP1 | 0/pass | 0:02.52 | 3119416 | 0 |
| `AspisPreparedDotRefine` | `453cf3a623b7054d896523c7c0f5674cbcbfe6ddc4a93dd7b96e91494930f3ef` | LP1 | 0/pass | 0:04.93 | 3158596 | 0 |
| `AspisSemanticPoseidonOracleOutput` | `0aff14e39a10a33a1a1efa44ca6b87e08140c995f063e3d15c7443ba165babe8` | — | —/blocked | — | — | — |
| `AspisSemanticProjection` | `d0e963fd679cdda21c1477ba0d5f26ab8e842e984d3222d82747073696244d9d` | LP1 | 0/pass | 0:02.24 | 3432188 | 0 |
| `AspisSemanticPoseidonOracleProjection` | `a3ebc0f4e37ac363848dba4ec060903cbc0342fec3fb4725ef9f716d5c1df298` | LP1 | 0/pass | 0:02.26 | 3437052 | 0 |
| `AspisSemanticPoseidonOracle` | `e4945c5704d35194ae9ef52af8a49452ef8c5273933c12a0840b977e2f180ae3` | — | —/blocked | — | — | — |
| `AspisSemanticPoseidonSelector` | `0130533178311b7ffc11da9594c9590341118a74139b69a92d934729a32637b1` | — | —/blocked | — | — | — |
| `AspisSemanticCompositionModel` | `1722ed7ebe4b330bd27a253139980ec292d207088f5fb1991d228b97b09f3af8` | — | —/blocked | — | — | — |
| `AspisSemanticEqualityFactor` | `03ec43b7fe383bde4c217c99202052b7880bbe72e3aef480f5c1ccbecba9ea5f` | LP1 | 0/pass | 0:02.11 | 3112608 | 0 |
| `AspisSemanticEqualityValue` | `8cdb2a7b972521aac8135efa67d4ccd90f577c134a48a51a755c3d3797459ed5` | — | —/blocked | — | — | — |
| `AspisSemanticTerminalModel` | `103658c947782c0889b08cad2685af12f607faca1526d04b0fd0620501f2d13b` | — | —/blocked | — | — | — |
| `AspisDigRelationRead` | `1d3ec88396a356f17b5f95c442db857fa5c94ff049e2b6139556af2ca45b7e97` | — | —/blocked | — | — | — |
| `AspisDigValidatedCell` | `8c42860e3d0fd953babb711cda166f5f767af630ea3fc23d4e04d45b3dcc570d` | — | —/blocked | — | — | — |
| `AspisDigValidatedValues` | `42e734f59dec24d1718dfca7d457254372c4ed122ff65447ccdb3e41cc726dc2` | — | —/blocked | — | — | — |
| `AspisDigDecodeK` | `a05daeac071c964f05d91d2cba6ca653eaf82ff3bf9aabd4cc340c5bcaa9f21b` | — | —/blocked | — | — | — |
| `AspisSemanticCarriedFields` | `42e1bd0c707c5e4db2765e91bb89b2e368a67ea62964c8173b0539bd632316ff` | — | —/blocked | — | — | — |
| `AspisDigSemanticClaimFields` | `a62159666b45c0d698dabda4a5923769db21aaaad902dff177b1d0c9eaa32762` | — | —/blocked | — | — | — |
| `AspisDigVerifiedClaimSource` | `4bf8eb5a40f2929135188aea27f9b28f3d6938487014190e00281b11b2690df0` | — | —/blocked | — | — | — |
| `AspisDigClaimsFields` | `00a81fedd33e5f0c29d9a451a7dbb544adfae1d0e7fe28e9559c152e5c21c1c3` | — | —/blocked | — | — | — |
| `AspisSemanticVerifiedCarried` | `5274c9cdf43ba392edbd460efc91233379407981b7258b70095059898e8d7cab` | — | —/blocked | — | — | — |
| `AspisDigRelationBytes` | `dab61dee4904be9f14d0783cfc292aec6e05862947f9066a7354fe6ec7abc029` | — | —/blocked | — | — | — |
| `AspisDigCircleClaims` | `6c16f5c74a598ff513df3866a6f33494ebe742796b4a519f17841ef52a4c105d` | — | —/blocked | — | — | — |
| `AspisDigPreparedGammaValues` | `716d2754adbf9135807ee45ac3d83ba1c32c085bd3d183c38ac8d9ff5ca340a1` | — | —/blocked | — | — | — |
| `AspisDigPreparedClaimValue` | `ae06cbc81a60c1c32692003bca7fa3bf49a9f923a57dd50013b2e1a6d1ce9af8` | — | —/blocked | — | — | — |
| `AspisDigRelationModelValues` | `ba04ae54a7dfb6ec51ac1263358be0fd7587c047d5882528e1d7eeecc6e00b2d` | — | —/blocked | — | — | — |
| `AspisDigRelationInputs` | `1cd8e2fe432e6c7e4434d6cbd7054a694fdda087c5d1a6587414392f84439da2` | — | —/blocked | — | — | — |
| `AspisSemanticRound9Audit` | `829ed36707940b7c209b805e6357c3cd66d5d67159ad2d7071ccf5820ad1e2fc` | — | —/blocked | — | — | — |
| `AspisSemBLift` | `08dd53c2eeb827a4319b256bbf98368ce29692f32d5292bdb80e62f3fbe1bb8e` | — | —/blocked | — | — | — |
| `AspisPoolSettlementPath` | `355f6f1b9ae507ae028f8920a2895bfd2c00b783b7ae2b13c4f84719eb35f5d6` | LP1 | 0/pass | 0:03.16 | 2762360 | 0 |
| `AspisPoolMarkerCreationCalls` | `b497456ce3dfcf4293661b2a279a7659225a0de139be8746a535b8ea8600bc05` | LP1 | 0/pass | 0:04.49 | 2754616 | 0 |
| `AspisPoolSeedCreationTrace` | `26154d58a479bc427e0dd7b04b896f48a329b22bbb3a362d0bd514403c3f7c42` | LP1 | 0/pass | 0:03.06 | 2753328 | 0 |
| `contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne` | `0bddd57579a97ad96f54ba34a397ab40800c6e196b7cf088087f3238896a584c` | LP1 | 0/pass | 0:01.88 | 2719924 | 0 |
| `AspisPoolSeedCreationPhysical` | `c1bbabce62765eef41a6163baea86bfae7a15f9a241856417f7d5792034a16b6` | LP1 | 0/pass | 0:02.29 | 2745760 | 0 |
| `AspisPoolMarkerCreationPhysical` | `81061ed7b4267ba295ccccaddc12dfd65bf06dacee0948e823c136c1596b80e2` | LP1 | 0/pass | 0:01.82 | 2735412 | 0 |
| `AspisPoolSeedCreationFrame` | `354e5bf335ed50c0711e702a35be47e708436521661f6b719cbf573fb5e0f22d` | LP1 | 0/pass | 0:01.84 | 2732768 | 0 |
| `AspisPoolPhysicalFrame` | `1d520b8fca9544cc2aaaea542325be8858775497892f4ca1ff7de5beded103dc` | LP1 | 0/pass | 0:01.90 | 2733864 | 0 |
| `AspisPoolWriteRanges` | `7735bd1f455fc7fd227e924500df72661e35d95fd3e015588e62c21e25bddabd` | LP1 | 0/pass | 0:02.08 | 2740728 | 0 |
| `AspisPoolWriteSourceChecks` | `e96484b82bceea45f3a07790b08e66299aca62de281044550cf3670d88117923` | LP1 | 0/pass | 0:02.17 | 2751616 | 0 |
| `AspisPoolRootWritePhysical` | `3d32cb68247f98f63ec61e9d4f797dd438337a684ffa024b721fb67ef273a37a` | LP1 | 0/pass | 0:02.14 | 2744012 | 0 |
| `AspisPoolNonTokenWrites` | `0111281bc576e45e9f08d89c3c921020d650c085d1239df1adfea418ada87f45` | LP1 | 0/pass | 0:02.18 | 2736812 | 0 |
| `AspisPoolTerminalWritePhysical` | `a4e368870373cd5cbaa2239d36b03d93b8d5776eaf5793b111f6f35a0c90c75a` | LP1 | 0/pass | 0:02.13 | 2738760 | 0 |
| `AspisP1AccRound11PoolAudit` | `28fae4b86796cedc0e4e48a168b2e07bc702b7a110f194f70756f09b903a71bd` | LP1 | 0/pass | 0:02.17 | 2730300 | 0 |
| `AspisWeightsRound3Audit` | `f02b7a526aa04445585424a505752ecbd1afeaacc6010990b2fe7269b5988edf` | — | —/blocked | — | — | — |
| `AspisPoolUniqueKeys` | `3f9f0ff12c19f8561fcd5a92932cb30fc3e0d16716c1132216fe849a0d0d5229` | LP1 | 0/pass | 0:04.35 | 2753856 | 0 |
| `AspisPoolAccountDisjoint` | `d5847722c6dc907ff4b577c335e85bee1b1e4344ed8465fe3dca262ab5f2fa46` | LP1 | 0/pass | 0:03.10 | 2758388 | 0 |
| `AspisPoolLayoutChecks` | `4fec47865dc491995f0d1970b72f6afc930b71251a976b49c0dec052d7cb2d1c` | LP1 | 0/pass | 0:11.02 | 2854768 | 0 |
| `AspisPoolHandlerSourceChecks` | `757afca5d577b74c4d81261a58d7fd859fc54a550d851b615d7a6928fcf2ca6f` | LP1 | 0/pass | 0:03.25 | 2760568 | 0 |
| `AspisPoolHandlerExactCalls` | `338c16c550368d61bfdf3610c2c599e4243b528ef5814fc9e3238af983c1f579` | LP1 | 0/pass | 0:03.20 | 2762908 | 0 |
| `AspisPoolInstructionFrame` | `76a23070d4b341caaef9b9203c7204d651b2d0f04d94ac8a928c12f38d86f128` | LP1 | 0/pass | 0:02.78 | 2743276 | 0 |
| `AspisPoolPhysicalSettlement` | `ee74855bb85dd11c945d6aabe8c7d02e0a373ceba1a0f2d66b9da64d17f30c3d` | LP1 | 0/pass | 0:02.23 | 2737144 | 0 |
| `AspisPoolCopiedDeltaPhysical` | `6916891f57bd6edc2cf748e63725a42d99c5005dfbf511c42fe20058cedf3bf5` | LP1 | 0/pass | 0:02.29 | 2742480 | 0 |
| `AspisPoolRangeAccountKeys` | `97cb0eaaf8dd7e8aeb9cb0a134cb4bc1d0e6353d9580268f852ee5ac3b8b766a` | LP1 | 0/pass | 0:02.53 | 2738072 | 0 |
| `AspisPoolWriteKeyDisjoint` | `2d1c58135265ea0ffc237a552d2bd5dd1c88f75d8ef1b26692df5c8c5820240d` | LP1 | 0/pass | 0:03.13 | 2744780 | 0 |
| `AspisPoolMarkerStage` | `a26f45efdeefdd488be54d23e63b56090da68e79b9006be23dca9f21b860e7db` | LP1 | 0/pass | 0:02.47 | 2734320 | 0 |
| `AspisPoolWriteTraceApply` | `2103648a3a09ba0900e64385a6a676818bc5f47fb7a37928e78134e2488073ca` | LP1 | 0/pass | 0:02.35 | 2733740 | 0 |
| `AspisPoolRuntimeAcceptance` | `a5b7e870ea53d03aba94a15c19adb67c87cef1ea9daa104157b3cf376817783f` | LP1 | 0/pass | 0:03.67 | 2757204 | 0 |
| `AspisPoolVerifierReadonly` | `e499a312dfb96d72482060e763d812c2ba6765e85fe90ab68ffd4418a2571aa7` | LP1 | 0/pass | 0:04.35 | 2758580 | 0 |
| `AspisPoolTerminalValidation` | `67703d994f1e680554a80dee4d7e6f6e69b9ff81dabfae3f494aed680bd18f31` | LP1 | 0/pass | 0:02.77 | 2731476 | 0 |
| `AspisPoolTerminalVerify` | `0c893cf0a0537c547abba7c1d5bb435c55e226168147ba0f59d8cb8f2294972e` | LP1 | 0/pass | 0:02.97 | 2753300 | 0 |
| `AspisPoolReadonlyAcceptance` | `cd10696d797e17868763feb3989085d117f01ceecb5b157358d2db7f463b5916` | LP1 | 0/pass | 0:02.58 | 2735744 | 0 |
| `AspisPoolTerminalAcceptance` | `ef5172a6f4d5058be4c20d07b6adff07ed25d6c9c5ab30c71ed1846ede253568` | LP1 | 0/pass | 0:02.10 | 2719440 | 0 |
| `AspisPoolVerifierPredicate` | `5243903854771c972afb786f16d5c72f1ae5b3b77d1e866e23a58f4172045040` | LP1 | 0/pass | 0:02.64 | 2738180 | 0 |
| `AspisPoolVerifierPhysical` | `fabe1cf85865e672fffb7dde8d6c781fdc976985dce7a8b428e4223457bb310a` | LP1 | 0/pass | 0:02.36 | 2745612 | 0 |
| `AspisPoolLoadedDirectory` | `9f6d88d25653503e5eee07d2b40c12fafdffd30419b0bcc811b56ee5c2dd65e9` | LP1 | 0/pass | 0:06.18 | 2776104 | 0 |
| `AspisPoolTerminalRequestTransport` | `1401ca822cacccb45f7d0fa012fcddb5fd808cf9f1c0c85d55eacd05d0b23bc8` | LP1 | 0/pass | 0:03.47 | 2754692 | 0 |
| `AspisPoolDirectoryScope` | `c2c37dfbbc9b96dffba502282101e2009337964a3794d0326b9cb12b3efea80a` | LP1 | 0/pass | 0:02.19 | 2735308 | 0 |
| `AspisPoolWholeHandlerStep` | `5b6973603f46d5718e855211a175c14d91848f7a959af406223baf3db5505790` | LP1 | 0/pass | 0:05.64 | 2787912 | 0 |
| `AspisPoolWholeProcessStep` | `e17ebb829dac61faf463e167bb4e61c29df4347d42466bbc7923cbee8b9f41b4` | LP1 | 0/pass | 0:02.77 | 2749032 | 0 |
| `AspisP1AccRound12PoolAudit` | `3edaccf550ee5d0bb8f42ff83df4a27f2376ea31bc1708a741a7b9a5dafff41f` | LP1 | 0/axioms-failed | 0:02.72 | 2738964 | 0 |
| `AspisPreparedCanonicalRefine` | `65c693c26e463e459853407e4408eb74926743cb9658d9b6cea774923911db54` | — | —/blocked | — | — | — |
| `AspisPoolHandlerPhysicalSettlement` | `753895966556106f739fe293c870e7582507269dcd1ffde765e061d0420a3d51` | LP1 | 0/pass | 0:02.54 | 2747816 | 0 |
| `AspisPoolPublicPhysicalSettlement` | `1f25b1526ea75307cc225febbc40daf3ad52b7d50735b620089bd78eeb1b2b52` | LP1 | 0/pass | 0:02.47 | 2734668 | 0 |
| `AspisPoolHandlerStep` | `1713062170752c6b08f97bd0f53ff1f135a567f0cf359f7588db62dba8ef7f47` | LP1 | 0/pass | 0:02.94 | 2744172 | 0 |
| `AspisP1AccRound9PoolAudit` | `f935c10d0d81434142384dfd9227912a0c3feb1bc33779c218f3b2f38abfe0ad` | LP1 | 0/pass | 0:02.96 | 2726116 | 0 |
| `AspisPoolBorrowSnapshotScope` | `b3c110af837c475c07a6c1b7206ebf08c29df7aff29fbecad57d0fe74e6b2a93` | LP1 | 0/pass | 0:02.34 | 2720788 | 0 |
| `AspisP1AccRound10PoolAudit` | `07b7c54bdac13deb257d44babe243d87a2685544c8da73750d9f2030c5f64529` | LP1 | 0/pass | 0:02.73 | 2727540 | 0 |
| `AspisFinalTranscriptRows` | `df9b7cb1bf15461ca31523fe9de133213f8a74ec1025d6533cd6d9af738eb334` | — | —/blocked | — | — | — |
| `AspisFinalContextState` | `9ee3ccb9536c30dcd084d1ce4078dbe26c76b74cf3278429b23026c5fad857ac` | — | —/blocked | — | — | — |
| `AspisGeomSavedState` | `9180f0c79da866142cd2bd208a3c8ae2398e44dcd7538eff93c92924f730f175` | — | —/blocked | — | — | — |
| `AspisGeomDigReaders` | `25a544552a18c9a771ac916396b94e249fde6a4292c6a4f4a71ef34c1a9ec0bd` | — | —/blocked | — | — | — |
| `AspisFinalMatchingRead` | `80612628b29917a84f4d1ac111a40d1950b209d761d48744d88c7c49b6c27d2b` | — | —/blocked | — | — | — |
| `AspisSecondFoldAlgebra` | `a972f139ed45983a7259be9674e48c7010534bb43ce094d874e3587df5b1f1c2` | LP1 | 0/pass | 0:05.51 | 3982364 | 0 |
| `AspisSecondFoldConflict` | `79ac3d3e0e642c95d77697b4c8a3ea3f208e11eebf265b4b87f5675b25041da1` | — | —/blocked | — | — | — |
| `AspisSecondFoldConsistency` | `cf3a0bb2e5787903249f6a128abf6e291c341090fc1c15e496526f8a2acd2b10` | — | —/blocked | — | — | — |
| `AspisSecondContextWord` | `88d62da667c5c332b39dd631602d4ac672f640de5e7f0431349547e925278dff` | — | —/blocked | — | — | — |
| `AspisFinalMessageRead` | `92b2a8e862a39be475ad3ffa8aaec6db59e55a1a764ce4aeed06f2321620f969` | LP1 | 0/pass | 0:04.35 | 3959316 | 0 |
| `AspisSecondFoldArithmetic` | `0065cef1f743618a1ce30f6636de78f4b9427c14d34d0bd4b67c76728cd87f27` | LP1 | 0/pass | 0:25.11 | 3997532 | 0 |
| `AspisSecondFoldRead` | `c4f4e43699553724adbe61c2af02b377a6f09b3fec6fec4d3c88f7f2f8d81827` | LP1 | 0/pass | 0:03.85 | 4154080 | 0 |
| `AspisSecondFoldRecord` | `e7be9ea08148e16d8495d5e4d38c3c33620731e0cc4191b329d7b9c27a8298e4` | LP1 | 0/pass | 0:02.83 | 3118516 | 0 |
| `AspisSecondContextCells` | `fe20cb1b8f2beb5ccfc2fac06882858e097815102b1b65dc2897b2b57f1e1569` | — | —/blocked | — | — | — |
| `AspisFinalArithmeticNeeds` | `cce2d5c5ad2123340f694444f3ff657a506e6a95822b9838acdf4be445c65ae3` | LP1 | 0/pass | 0:03.41 | 3108748 | 0 |
| `AspisFinalDotScalar` | `82c66af53f696c615726144f21f10322158687852a886b075bce40a4d249e133` | LP1 | 0/pass | 0:02.97 | 3127416 | 0 |
| `AspisFinalDotRawLoop` | `d04bba7544c85d0c8647958aafdf712f632b0b3d394e4cb4cb9ed0794b4a358f` | LP1 | 0/pass | 0:03.16 | 3121640 | 0 |
| `AspisFinalDotPush` | `fa80cf47c68366148b3101ef8157861dcd39e0fca0c370a970d365f77cb0ea97` | LP1 | 0/pass | 0:04.40 | 3117228 | 0 |
| `AspisFinalDotReduce` | `95cbabdcae7ca25fc7c22aa286072b4afcebf376df88af84e67089724185b133` | LP1 | 0/pass | 0:04.23 | 3118556 | 0 |
| `AspisFinalDotViews` | `bc705c0de5142bdd2ab21be487855936816ae932c3141274643d154dd291d5e6` | LP1 | 0/pass | 0:03.03 | 3125156 | 0 |
| `AspisFinalPublicDots` | `828c097011ba7411a9aff72c411015a6ae991c28a716a3bfb5a59f1a8f5049a9` | LP1 | 0/pass | 0:04.88 | 3125216 | 0 |
| `AspisSecondFoldStep` | `0b9bb6f4eddccdd840d18a9177540e31d536c7463cc959976ac7cd4807c1a73e` | LP1 | 0/pass | 0:10.54 | 4027592 | 0 |
| `AspisSecondCoefficientsArithmetic` | `9916004f3ae67c6b390cf7287f1bc54de3c4a03a68a9828ea26568b49e98d558` | LP1 | 0/pass | 0:35.58 | 3979084 | 0 |
| `AspisSecondCoefficientsStep` | `83c2d8035d346f2340a6ad3e9ec658259495215b056f160372a9183a55c7970c` | LP1 | 0/pass | 0:04.05 | 3994168 | 0 |
| `AspisSecondCoefficientsLoop` | `cdcf33e437fbad55c3103b805b2b77e1127df7f003c57ffd489006ff203c5ed9` | LP1 | 0/pass | 0:04.05 | 3993388 | 0 |
| `AspisSecondCoefficientAllocation` | `17c2b1c2f2846f51fbd3fc42f06e7599db4e47bbc7399de6e1f6bc2a7e74413d` | LP1 | 0/pass | 0:03.10 | 3980304 | 0 |
| `AspisSecondCoefficients` | `2946f3c87ee3c92471cb2ec47b74b4b377ed06134c7e9b0e5ee857dc509c3e14` | LP1 | 0/pass | 0:03.38 | 3987776 | 0 |
| `AspisSecondCoefficientChannels` | `6483345924e19c581eca621da2c7e75aa81a954606e1f14ac54c1e801bf347fa` | LP1 | 0/pass | 0:04.11 | 3983664 | 0 |
| `AspisSecondFoldLoop` | `574f850716ea1fd852721da8edc134219b9386c5162de3d01a48a36d0595dc6f` | LP1 | 0/pass | 0:04.34 | 3995272 | 0 |
| `AspisSecondFoldCubic` | `0fb19294016bebd91944b53132a3a2f8eb9c426d6cea01cdfa93823e777ebba4` | LP1 | 0/pass | 0:05.04 | 3971140 | 0 |
| `AspisSecondFoldFinish` | `2379e7411a5c08d61cfb0796ea57dea0ea78568e5138109b234b72a9a9a146d6` | LP1 | 0/pass | 0:05.50 | 3979740 | 0 |
| `AspisSecondFoldModel` | `c9289525f7dbf916116dcaee9b4a03177027fef303301d8646f3941539ab57a3` | LP1 | 0/pass | 0:26.57 | 4185528 | 0 |
| `AspisResultTupleCut` | `67842f912da57ca06bba7d2aae27f31ed95bc989290b4d582b46a060c388c96d` | LP1 | 0/pass | 0:04.30 | 3975600 | 0 |
| `AspisSecondFoldCut` | `79d57c597522626d8ef96333acd07b848ab15a6d75f0d47fbad0160fb8577736` | LP1 | 0/pass | 0:04.37 | 3991708 | 0 |
| `AspisSecondFoldRhs2` | `571ba1131616e42b8d1f4031933a411d4479972a2562107866a3139508d31233` | LP1 | 0/pass | 0:04.78 | 4158608 | 0 |
| `AspisSecondHsecondOC` | `8ad88b56959c7065d906c476d81918817c3be4b66e13154f4f49063576ba50e5` | — | —/blocked | — | — | — |
| `AspisSecondOffCollision` | `a83251744e23e83cd81525bbd56ca16c5ba62cb3757e46d5a8a91b290ed206fb` | — | —/blocked | — | — | — |
| `AspisGeomHsecondOCAProved` | `096b1fafee313dc2f139ff1403384f889d7fb51a84431b006b72ad7454ae782d` | — | —/blocked | — | — | — |
| `AspisGeomRound8Audit` | `1cc4816a676dff0ff38c71949298424f49681dd8e81578467a50468e2a149e5a` | — | —/blocked | — | — | — |
| `AspisFinalMessageAlgebra` | `ef50e76ad858b108a588e5a5fca13919ac416a2143b377a39818d130b270f673` | LP1 | 0/pass | 0:03.43 | 3968896 | 0 |
| `AspisMerkleRound5Audit` | `a28cc0a9d72726ee46b630f1163f16b6dbf04f7a530f7ef237b8cfaf81304cd2` | — | —/blocked | — | — | — |
| `AspisFinalRoundScalar` | `952ce0a2b3fbc84fe1c6d87471c2fa9dd58da17a35edf4323ec150e06ab35ae1` | — | —/blocked | — | — | — |
| `AspisSemBWindow` | `3d2ef3b0712ab3f5775d304721762ec15f32d031f2d06f78055242d80c78e0c7` | — | —/blocked | — | — | — |
| `AspisSemBBinaryWeight` | `4aa13b651d2060ff4bb76ec4c0ef08aaea07f0ffdce390792753f9173c20fdfd` | — | —/blocked | — | — | — |
| `P0EnvAudit` | `13186834110a82aa03b5d8cee34255e96c929fd9bf07901fe612630f127056bf` | — | —/blocked | — | — | — |
| `AspisHonestSumcheck` | `754d4de37fc1bb69c0b4ebebf6a52b67732d93b1d21393530c0ef4d45fe44371` | LP1 | 0/pass | 0:02.70 | 2046612 | 0 |
| `AspisHonestSemanticSumcheck` | `469f962f058f118cb4ba9a6470b44a5ba45bf378d0e8f4232360f306ce5f345d` | — | —/blocked | — | — | — |
| `AspisHonestMaskIdentity` | `a27c0c47a2f03a9388a12e99b1cfe73a469ead8238682a934abe525eaa6fdcb1` | — | —/blocked | — | — | — |
| `AspisSemBPowers` | `9ffd9e69a0468cc7be1437f2532381b99138275d259383ed7870b055847db90b` | — | —/blocked | — | — | — |
| `AspisSemBPatternModel` | `5cb9e7aecf793ad1645c499e8daa2a220a68b23cf777881a88d919104f89ec60` | — | —/blocked | — | — | — |
| `PIN2_PublicWireTeeth` | `a313138a96db9423bd3d4372fe069ebf7b0152e51f0c4e6c04dd561ac5e299fe` | LP1 | 0/pass | 0:02.79 | 3434984 | 0 |
| `BindRawDecodeCounterexample` | `8da0c096b927aeb2c89933064fa13e47ba05d284269d8e4cf1868ca982e0abd5` | LP1 | 0/pass | 0:03.37 | 3432472 | 0 |
| `AspisHonestOccupancyTrace` | `7b7840930b8ff977278e7eb59138fa73d6ceef95c28c6c10aa114e2985531813` | LP1 | 0/pass | 0:04.41 | 3427268 | 0 |
| `AspisFinalPairNoWrap` | `7ec216aa76b0667addce833f1111cc7062ece6ff82cbe4f2f862617aee4690c7` | LP1 | 0/pass | 0:03.66 | 3124484 | 0 |
| `AspisFinalPairArithmetic` | `dadc119110b08f7010e715fe39a4619bf44afa078008a2adb2e20b1fbdadb300` | LP1 | 0/pass | 0:07.72 | 3135228 | 0 |
| `AspisFinalPairCapture` | `005cf94d0e4db495b4b05e5304855632f7162c77dbef381b72507ba9530dcd5e` | LP1 | 0/pass | 0:02.95 | 3120116 | 0 |
| `AspisFinalQueryBasis` | `06c325095a9b7f5745885e0d0133afc6d0f32b572cd32461902097215029165e` | LP1 | 0/pass | 0:12.46 | 4040520 | 0 |
| `AspisFinalQueryExtension` | `c3c1fdd3cee05f92a5c1cd9f60deee87a30288391b82e5f0e0433c4066b08b93` | LP1 | 0/pass | 0:03.90 | 3990904 | 0 |
| `AspisFinalPairStep` | `93b418a958bce4f6350ac0aa558a28a90120c3c3062097e4e270af7126da19c6` | LP1 | 0/pass | 0:07.52 | 4013232 | 0 |
| `AspisFinalPairAlgebra` | `a1dc5ca1e81dc4870aad58fea3c8012ef968c5b9a86d7afb5657306ac89429c1` | LP1 | 0/pass | 0:07.05 | 4061448 | 0 |
| `AspisFinalPairInner` | `c3bf23341ec4061946d4d338c29e7bad60146b5bbecde70dd5fe301c53e35951` | LP1 | 0/pass | 0:04.28 | 3998712 | 0 |
| `AspisFinalQueryStep` | `1f3b1982c4997f007ec84eb64abb01f104027ebb55bd494c1d7c1e13d2da66e1` | LP1 | 0/pass | 0:03.80 | 3995160 | 0 |
| `AspisFinalQueryLoop` | `226db5841c7c7e7ec93ab5629ca63357521885a77509315398a1ba94c9a136c6` | LP1 | 0/pass | 0:03.69 | 3999492 | 0 |
| `AspisFinalQuery` | `bda77f5b9218d9a699819d394c661475231ca667eaabc5ef5f4797a54aff04cf` | LP1 | 0/pass | 0:03.12 | 3994516 | 0 |
| `AspisSemBPrepare8` | `e631e71d2461823ee118dc44e1a4d43d4bd11c3e017373306925f7f9a43476e3` | — | —/blocked | — | — | — |
| `AspisSemBPatterns` | `6380157eab4537c054d771b346b5488dac18a104285c781a96164c239f7c5fe4` | — | —/blocked | — | — | — |
| `AspisSemBWindowAbort` | `feab34fccafff7df50da4b3040b2659d61f22ef1acdacaa75d3a27ab7511c12a` | — | —/blocked | — | — | — |
| `AspisSemBInterfaces` | `8dd01fdf4e0e3aea2bd6a4b22749bd89b1869d5bb72d63b3ad9de4504ebd9793` | — | —/blocked | — | — | — |
| `AspisDotLengthFinding` | `e04c5643ebf4351fc7ff8f5c74d01b6aef74de2e06999c27395301a7f64f4491` | LP1 | 0/pass | 0:02.59 | 3117852 | 0 |
| `AspisCollisionAudit` | `37b5876444410f772f4bd7e66d10cf565d8f3d11057b8da3b547fa7c6e22237a` | — | —/blocked | — | — | — |
| `AspisFinalMessageStep` | `3c5fb3621fc2b6e4f3accc18a257c976cc26081dd8049c496a6d87b8514b8732` | LP1 | 0/pass | 0:03.21 | 4155228 | 0 |
| `AspisFinalCertificateRows` | `16251a4686332293087180af408b167a67038aa8ad79bdc35d6bbbeb842f5309` | — | —/blocked | — | — | — |
| `AspisFinalClaimsContext` | `7399e29e8e18dc50cd1679fd35f024369d0f4674746687787816935fb35f7f1e` | — | —/blocked | — | — | — |
| `AspisFinalClaimsRow` | `7d94b5e46e56b25d3f66766b2b28045865b3702555f7f06d4f10cbede8307429` | — | —/blocked | — | — | — |
| `AspisGeometryRound5Audit` | `fcdc02770f59de9a19bd4bbd6015f01dd70efc6964456953e9de3dfdd7329482` | — | —/blocked | — | — | — |
| `AspisRRComposition` | `b576710742b3e0cca9c2d48c02485571d710cbfb36fd79ba88ecae84678f202c` | LP1 | 0/pass | 0:01.82 | 1859668 | 0 |
| `AspisRRGame` | `b4c215fb4cf69fba87e6c1b5dce9644278d011064e3a424aa3302d28ffe83446` | — | —/blocked | — | — | — |
| `AspisRRHybrids` | `65630c3dbf107c4d75bd5bb5a25dbbcafca5acb05aa3e27c08cf8158431cf6d9` | — | —/blocked | — | — | — |
| `AspisRROperational` | `4c58938cff37fb45ca4841b03870471b0b0cccf4fa83595ba5e58374b272272d` | — | —/blocked | — | — | — |
| `AspisRRRejectedReachability` | `6e1c66c301a1f95a96423d52c4deb08d7ee16bc8c8678d764f35d3367aa413d9` | — | —/blocked | — | — | — |
| `AspisHonestAppend` | `c43aa054ffaa6a2f19bf36ac01271731883ad31f569994b15aef9d5950e45fd4` | — | —/blocked | — | — | — |
| `AspisMerkleAudit` | `5b21020053f19e67a00d9e6579b0c11377a6f9e28f37f4a856695740e1d986d9` | — | —/blocked | — | — | — |
| `AspisSemanticMaskBasis` | `3dc48605c1523d2aa9f9b6b57afc0f71834cd8c2451eb41b115595a31c470d29` | — | —/blocked | — | — | — |
| `AspisSemanticMaskLinears` | `999334f6ccdc742ed6f2ca0097d11a4ddbdda317f0ca68e9be375c20a5c64aad` | — | —/blocked | — | — | — |
| `AspisSemanticMaskScatter` | `c6d063cc9bab1c47539b03def6bf4743f17d902ee3711271a3b404b789339408` | — | —/blocked | — | — | — |
| `AspisSemanticMaskScatterLoops` | `49d80d0e58c1786e2de9f47783f741fcb9130560ae8111d8e66a76b334235d40` | — | —/blocked | — | — | — |
| `AspisSemanticSelectedMask` | `7ea570d06532f9b068d960b554042c29c594ab897868cb5b2ddab30aa71b6e2c` | — | —/blocked | — | — | — |
| `AspisSemanticMaskSparsity` | `e2eeafac2a9cb649f1a7d69a9c03030b65fa9854bb51d37a09c1bc4b72df8b92` | — | —/blocked | — | — | — |
| `AspisSemanticMaskPolynomial` | `69a54255d426e41acf17b2b31fb8047b01bd3609979601338314d34b03a2b3c2` | — | —/blocked | — | — | — |
| `AspisSemanticMaskSum` | `2b56bb18db65beb88ef3d4fda7bf9a49f956774ef6ecb974ffeea6a39c4c91c9` | — | —/blocked | — | — | — |
| `AspisFirstFixedCells` | `0a6cf3cef4749ebd8625b1425e7da2f8b31a0cd2d50e23967d38c48677bca231` | LP1 | 0/pass | 0:01.30 | 1605708 | 0 |
| `AspisAdapterReturn` | `90b74f551504e1a962ac019ccb2e78cd1d9d64aa8869018e4e9f4d8977c56265` | — | —/blocked | — | — | — |
| `AspisP1AccRound3Audit` | `01718420e2068aee68f9f6c2186ffc97026b1fbf199c5fc44a6149b26da70563` | — | —/blocked | — | — | — |
| `AspisFinalRoundUpdate` | `839637dd8a7dc72f6e1dcbb8e8a3e038d1d1295775feb95d85925a5d3c172f59` | LP1 | 0/pass | 0:03.27 | 3135124 | 0 |
| `AspisParserDigestOrder` | `bcd9dca5401f496583fcee5a5fad177acefaddff23429749718cb8935ff78254` | — | —/blocked | — | — | — |
| `AspisParserRound6Audit` | `3904d7143ff27cec9ac10af241e78e0bd7c933c2ea2547b375bbff87e41168ed` | — | —/blocked | — | — | — |
| `AspisFirstQueryDomain` | `85125d7bde06a74c527186a0ceeb409e13d57b8bd2b61919709f67cb4fe2e052` | — | —/blocked | — | — | — |
| `BinLeafLengthWork` | `1811af6608804c55eec93f38bddb274d74c7d78dc21705274d2f2766dc6b5d4e` | LP1 | 0/pass | 0:01.47 | 1631832 | 0 |
| `BinLeafBoundedLength` | `b134b41b8dd5c74975f8c25e794f5af7cc809c50b141d484c43bc482dcc55c1c` | LP1 | 0/pass | 0:01.43 | 1627636 | 0 |
| `AspisSemanticRound8Audit` | `c31e8dcf63eaa904e003db84ffcad8a68249e13765e5e515b143b2c00e7a8654` | — | —/blocked | — | — | — |
| `AspisRelationDomain` | `08c13e5a368bd895eb3a1f16a703fd27ea720c3f758b6c33334a1ed212d5393c` | — | —/blocked | — | — | — |
| `AspisSecondAlpha` | `7c4e88f3499bb1f9c693034ba1d92e096fe01061054f0710a5706fa294839115` | LP1 | 0/pass | 0:03.66 | 3966316 | 0 |
| `AspisSecondAlphaDomain` | `f8c09970fc53cedc999ae68b33d9290083ffd3c196ea7f3c13794d6affa9634f` | LP1 | 0/pass | 0:03.58 | 3969880 | 0 |
| `AspisP1AccRound2Audit` | `6a22823cd4eb8d23ec98478806824c8178be6da675d76f9c63855736c0f70b1c` | — | —/blocked | — | — | — |
| `AspisHonestValueTrace` | `b2663c577dbe0e89f08292793aa72d23d1b951e0b5b7b12115c2b2566576d7bc` | LP1 | 0/pass | 0:03.92 | 3443120 | 0 |
| `AspisSemBLeftDigest` | `1526c962194fafe5664256d8720352388b98e6d1179d51dafcc34a7e5c1fab81` | — | —/blocked | — | — | — |
| `AspisSemBRecipientStep` | `6ca25d39bc0d0ed28a608d25b566e056eafee6631666b75cc273a5b677dbe963` | — | —/blocked | — | — | — |
| `AspisSemBDigestModel` | `823330e9fd7023d0f20cafbf29004cc107ae35122f17a8f47b5257c46ad84af1` | — | —/blocked | — | — | — |
| `AspisRRFreshnessCounterexample` | `cf1b4e8a5e1d19835dcfacd84252333bc38879a1c504819ad030a97f245064b9` | — | —/blocked | — | — | — |
| `BinLeafListWork` | `9d9d7b8972c0f6cdcb48d6924401328295b85515ae12d56f98ccf26933f9f827` | LP1 | 0/pass | 0:02.05 | 1642668 | 0 |
| `FixedWidthDecoderWork` | `031071e858737eb15c76589a139f0ca228be72dba0000ae09d301d198cafa661` | LP1 | 0/pass | 0:01.40 | 1631836 | 0 |
| `AspisSemanticMaskModel` | `b1702e5e279e1b622736817f38ef48248a22912893c21e031288b1999c92b2ef` | — | —/blocked | — | — | — |
| `AspisAcceptedQueryBlocks` | `0befd74f72ad56ee057d2d3cfe4dcec91d20ef8a35440cdbc3061507d8b7d534` | LP1 | 0/pass | 0:03.29 | 3651016 | 0 |
| `AspisAcceptedQueryRow31` | `6cd9918ed467adb76434a0f912f9eb707d29104d0cb183b3fca97dc06add9e0f` | LP1 | 0/pass | 0:02.63 | 3646144 | 0 |
| `AspisSemBCarryDigest` | `cd3680ec72051530637f276ff0c553609c12c0c819ce19ca9890ce41d3312917` | — | —/blocked | — | — | — |
| `AspisP1AccRound6Audit` | `8b28b6210494e010de03686efa506201cbda45967e9e365284ddf0f00c2fe674` | LP1 | 0/pass | 0:02.07 | 2722524 | 0 |
| `AspisHonestPoseidonTrace` | `2e2eeb87a4ef54b17ce8c704095305ada582e0438de066cabe136d19adc6a77a` | LP1 | 0/pass | 0:02.88 | 3440716 | 0 |
| `AspisHonestScheduleTrace` | `6ab34457e7821ed3d861077be492a013363546d25eee67c7febb703ce62bdc87` | LP1 | 0/pass | 0:02.63 | 3440256 | 0 |
| `AspisHonestPathTrace` | `92902be6aa373862c9e71eea302cd1dcc5ee02bd8f67f644d544b60c8fd262d7` | — | —/blocked | — | — | — |
| `AspisHonestTraceRegions` | `695d7bb7ee420998cb18f4d2fef3e53bb1bacc10a38931cf9ed92c9fc5dda65c` | — | —/blocked | — | — | — |
| `AspisHonestSpend` | `43c437ef95896432a917b4b45760854d25f7a87dd1356961e50fbbca3f3c97ff` | — | —/blocked | — | — | — |
| `AspisHonestAssetTrace` | `2336115c9576371546e9b8299063dc589c6c259dd2eb86db1dff3d6542c1298b` | — | —/blocked | — | — | — |
| `AspisAdapterLaneDecode` | `8d7bae1c9af7b6781df26afb01b6bf135ab7f980e7b527fdd28fe38c00268664` | — | —/blocked | — | — | — |
| `AspisP1AccRound4Audit` | `7f1c28091cdd420727d02935e71e648d615a66d6b74f822c0ad0db5b9dec6093` | — | —/blocked | — | — | — |
| `AspisFinalRoundsParse` | `4532bb9d0d6c972998816638604153d0396c4b29560a81525a7f77576f800071` | — | —/blocked | — | — | — |
| `AspisFinalRoundStep` | `3b53e55c8319c156bafb04a3b6dd13bb16577eb0a67eff3bf4091dcdb21b056b` | — | —/blocked | — | — | — |
| `AspisFinalRoundSchedule` | `c0d6ff2ae5310f5a8913046af124cf0f0ea4daf5ec939ee140305a89ae1c0987` | — | —/blocked | — | — | — |
| `AspisFinalRoundsLoop` | `c1dd276b6b4cb40362bf1a489260a64bd33a0462ead03cb6bf79266d92931445` | — | —/blocked | — | — | — |
| `AspisFinalRounds` | `edc9820efee8f10bf7d41399a91dd592a61ed552558bba8cf27a0174ff477dc5` | — | —/blocked | — | — | — |
| `AspisFinalMessageLoop` | `70235b138bb271c13ff59c11edc1c66625ead8d4d27671a1db7977eadb20cf3e` | LP1 | 0/pass | 0:04.18 | 4164656 | 0 |
| `AspisFinalMessage` | `dd096810cc565b86db7a9e49371f66442ffe1828dcdf2b1e78eb5e481ab04fd2` | LP1 | 0/pass | 0:04.54 | 4159540 | 0 |
| `AspisFinalMessageContext` | `efe13a67939b2fe58df5c684aff48099f5b940357fba2acb7cac017e791f6344` | — | —/blocked | — | — | — |
| `AspisFinalSuffixRows` | `69c963e4310c9d3e9317ab085b5f552cc66bd80dc8f91312383e473bb84551b2` | — | —/blocked | — | — | — |
| `AspisFinalSumcheckStagesCut` | `8bc5f825616f04b6cbb95c15fd91f52522f31bc1348e18faf2307597b7341b30` | — | —/blocked | — | — | — |
| `AspisFinalQueryModel` | `18081af24f681c11e27fe262836299a45e46dab10b5c4629f44b9270321b37dc` | LP1 | 0/pass | 0:05.74 | 3997276 | 0 |
| `AspisFinalSumcheckValue` | `e8f0ed876c76f086f3628bea393d646153b5bea7a7f468333bbdae5b55b1655c` | — | —/blocked | — | — | — |
| `AspisFinalHfinal` | `9cfbba7004a853d0d31dea0f51abec892933c34c14067fd2a7f839065afe4156` | — | —/blocked | — | — | — |
| `AspisGeomRound6Audit` | `4acdfe3ef15df17404d0d03bc4d8a54a43c99738eafdb191b921953d01e67b64` | — | —/blocked | — | — | — |
| `AspisDigRound16Audit` | `2c2344aad78d61431122de85f9fa37bebd2fdaf94adc53a98ab2e67ecf665e1d` | — | —/blocked | — | — | — |
| `AspisFastPairingAudit` | `55a2ca657036d9e299dd39de4c54eb37031a628d70df8082c2d00a7bf00df264` | LP1 | 0/pass | 0:02.49 | 3110512 | 0 |
| `AspisHonestMaskReader` | `d2a811accd7495fc0e115f1b9af74dffb27458873199218613fc2fb0153f7ad0` | — | —/blocked | — | — | — |
| `AspisSemBCarry` | `fd164d84728125e8bfe5df53858f54823a5b06202ce7cbf4a776b52c441d5a58` | — | —/blocked | — | — | — |
| `AspisSemBOffsets` | `b1048bcb5e609d75b024aa436787ecc4adbf9205e0d119c78d84c96a285eaee1` | — | —/blocked | — | — | — |
| `AspisSemBRecipient` | `80affc444a1147a20a861c4e0373e93eed4d888cef85aefaa33f7e3eed4b6e15` | — | —/blocked | — | — | — |
| `AspisSemBSumProducts` | `2bf7f5e54177f064a3bf7c82569253a7a766114d5ee516b6173369fbd029c4db` | — | —/blocked | — | — | — |
| `AspisSemBAudit` | `e3de600d0f522835a79b1eb98bb048a4ac7d3f21c16331b5c5b26881870e334f` | — | —/blocked | — | — | — |
| `AspisHonestPublic` | `fb2b99259bd33ec2e634eb2ac8c45e234a6527533650a3581f8243b07c4b2941` | — | —/blocked | — | — | — |
| `AspisQM31MulAddRefine` | `45c2dcebf0d3d6c1fabbd5b7706686a3ff73cd4115c82cb2cdb562ff19f6989e` | LP1 | 0/pass | 0:13.90 | 3244956 | 0 |
| `AspisMultiplicativeAudit` | `da804b89e884c1cf7193bc0631626e031b38ac5987d8ac9aa9f9c57c2f2420dc` | LP1 | 0/pass | 0:02.30 | 3104172 | 0 |
| `AspisDigRequestLengths` | `cb27d283fab265592eda6a76b35144575b45767cbdfda27ffdf26273d5f3a23e` | — | —/blocked | — | — | — |
| `AspisGeometryRound4Audit` | `3280a4ade7880b444e4477c056f6dd5875990399a54211d3b32f5f8294fdbd4d` | — | —/blocked | — | — | — |
| `AspisFirstSelectedContext` | `fcbdfd5c0214f229790725fd714f0658d3a94c5ff41e289db53aa6745a550dd5` | — | —/blocked | — | — | — |
| `AspisFirstByteCells` | `23a1334e256c913ade46f8656d4403bc9be23e592f392c570bcb701850650cb2` | — | —/blocked | — | — | — |
| `AspisFirstOpeningCells` | `bdb007b070eeb73aa02671e0f0ab2f04c4cfefe8eea0d8085afd41bbb0f6c476` | — | —/blocked | — | — | — |
| `AspisFirstMixedDecode` | `21b3cec22ef545d475efb51180084aa1e36380ca2769679a480a7ea3a1fd71a8` | — | —/blocked | — | — | — |
| `AspisFirstContextWord` | `222e96398433a470981cbfe60a2f56ce496034a1392796b48c4943b59f655c55` | — | —/blocked | — | — | — |
| `AspisSemanticPublicFinding` | `838d1b2c72a6bf2de0d5783d06aac1bc486a54139343b1a10aca9d4413937339` | LP1 | 1/failed | 0:02.50 | 3426600 | 0 |
| `AspisPoolPaymentBridge` | `8a6addc35d87741d27d993fed99f55a3bcb1d5a878cf42be777c10d51f97c67b` | LP1 | 0/pass | 0:02.67 | 2752896 | 0 |
| `AspisP1AccRound7Audit` | `05f6b04df66d8cef8ffc07900b691b29d1aa75bde340e77c1069a218db4a41f6` | LP1 | 0/pass | 0:02.41 | 2729840 | 0 |
| `AspisWideViewsRefine` | `2967b901fa395f00f6072e42f85fd2dfb85d693aa809582ac1e12ebf3a94912a` | LP1 | 0/pass | 0:02.50 | 3126640 | 0 |
| `AspisDigRound17Audit` | `836941cf65635e1f81f1a6aa93d59652979a8dd53694ff338d780e9019032d6d` | — | —/blocked | — | — | — |
| `AspisHonestSemanticReader` | `521d9185480281ea42d4df6c597a5217ecfbb4aea4205ebdead54f6a05db67ef` | — | —/blocked | — | — | — |
| `AspisHonestCompactValues` | `2e3e6db1a7c75d57cc56763d8bb94de5cd6fafe47f2cebb7506e0b45768b5a3d` | — | —/blocked | — | — | — |
| `AspisHonestCompactRows` | `be6d5ead11f8d62ef0611ae474ad2835187575d85a2a0b78460cb428413a0a7f` | — | —/blocked | — | — | — |
| `AspisHonestCompactAssembly` | `089c184f67373ef51f41fdf84abddbf3664f25297f8ed4d9095a7f878f0dedd9` | — | —/blocked | — | — | — |
| `AspisHonestCompactReadback` | `411eeb4816b07c2d1eb96089a6442805d9798b19bcc7e813da844200efda6a4c` | — | —/blocked | — | — | — |
| `AspisFirstContextScans` | `043cdd67e6a539e7b915f279d08c66c84e597ef98d815564931fc695336cebd4` | — | —/blocked | — | — | — |
| `AspisFirstInitialContext` | `95b9b54e077d0f72c23d11fb81cad367d6a17124cf68e6aad745bb91106951c0` | — | —/blocked | — | — | — |
| `AspisFirstGammaContext` | `06502f9ecd71a307c80c04d506a264164e812537b5bf8600614d4b739e556c0e` | — | —/blocked | — | — | — |
| `AspisFirstFoldEndpointOCA` | `fe8ecc26ee3ce0f73f7f96e746336d07aaef44e9be1d26acf6cba184a7947bb4` | — | —/blocked | — | — | — |
| `AspisArithmeticRound4Audit` | `709dd93b86015d8a81128a2f568b36207177524a0cb75de0d217e2954399501a` | LP1 | 0/pass | 0:02.33 | 3109356 | 0 |
| `AspisSemanticRound7Audit` | `f1f65ea3f9f17ba7798613aedaf1e185457e74df450b911858220e04136004b9` | — | —/blocked | — | — | — |
| `AspisRRLazyContext` | `37e7672e1fc01df31b60231158cf191cd7ec148ca066ac99d4f654603a167e5b` | — | —/blocked | — | — | — |
| `AspisRRReadScope` | `f8f656a23fcbc711d58b6e5b95b53c1fb702420f5f7ed5a506546f19f7457c82` | — | —/blocked | — | — | — |
| `AspisRRScopePrefetch` | `e77008b43238ffe27b5e1b1ddf591bf9d17da5ccabdc5f10976a14e7ebcc4b36` | — | —/blocked | — | — | — |
| `AspisRRCoinReject` | `e8d39dacde1541d8e1b72c0d2237aefc4194871bafa82045a10b923f128e3004` | LP1 | 0/pass | 0:02.02 | 1896964 | 0 |
| `AspisDigGuard` | `eb2440fa860c7168afb3fa04fc69a33737f1bf2bfcd0614d1e8c42622a937369` | — | —/blocked | — | — | — |
| `r33-436.AspisR33ConstantWalk` | `ad6e7b256b15e355b2598ac4d4221526cf430df8b19f7ef68783fb9bb3fbde25` | — | —/blocked | — | — | — |
| `PublicPrimitiveDecoderWork` | `0bee125a39a01bf5bf450cf59f6d4f9574942aa775c8503c6be8669668bdea84` | LP1 | 0/pass | 0:02.90 | 3438176 | 0 |
| `AspisRRProbabilityLift` | `f18c468c1482847bc4e02f73443336aa349282c2a8796083644f62c0773e6e0f` | — | —/blocked | — | — | — |
| `AspisRRBoundShapes` | `bc2283ab211cbfea6e3aa16c23af187b31f8ab7742ce6265ce9c0bd797d0e8a4` | — | —/blocked | — | — | — |
| `AspisHonestSelectedSemantic` | `d3a0fbe9c185994869755315629bdb99608e6dda862963ac47895e872d9212cd` | — | —/blocked | — | — | — |
| `AspisDigCallCount` | `fb535d7813817e6225439de3d9c883344d0d365ecae5d153d76a9ea2953627c2` | — | —/blocked | — | — | — |
| `AspisDigSourceCount` | `5922c578fd2e7e760a6a8c101dde245cdbb43ff05c78773caf42ca6c51f6df09` | — | —/blocked | — | — | — |
| `BindRound4TopAudit` | `0327eb66b6de3e6fc697f0200823f0f2f68e4c9ebe7c91f69576bbeacdcc300a` | — | —/blocked | — | — | — |
| `BindCorrectedTopAudit` | `3e716c959988844b8962acf640245114b2ae1bb6b2d74dd9d9b722107644429d` | — | —/blocked | — | — | — |
| `AspisSemanticPublicEquation` | `8c7926b8d8539c650909970a2f55d4f5154d2080c32f1e2cdec1368ab9757fc4` | LP1 | 1/failed | 0:13.68 | 3956180 | 0 |
| `AspisStage2TransportOCASix` | `72a964bd1d542ed150a4e0c81eba98e9efd98540e1ac0a579491b8dc09837f49` | — | —/blocked | — | — | — |
| `AspisDigMerkleCount` | `ad71a71b05b2b1bc95742f783a2107d3cd1c8efb8030e10cf0b7ba68b1c262b4` | — | —/blocked | — | — | — |
| `BindRecordedGates` | `eb72bd3495d7f3c28aab803458fa59e97617a5fc684070b0abf1a05a0f589ac6` | LP1 | 0/pass | 0:12.34 | 3527116 | 0 |
| `BindRecordedTeeth` | `6a3928e31b7a238b210427462b0d91cbed9205e8ec82d86ac0b0c91a2ab9dd02` | LP1 | 0/pass | 0:06.90 | 3599920 | 0 |
| `AspisGeometryRound3Audit` | `01b4a7fd36628262748336eaaf8dd3ef18efe2e08d20fb5ab2012bdd2aeae0c0` | — | —/blocked | — | — | — |
| `BindPortAudit` | `bbcb8a27064afedc8e296196ebca4a7d07b6f0a74853ab2b74835364afe7d2c9` | LP1 | 0/pass | 0:02.81 | 3432172 | 0 |
| `AspisRRAttemptDensity` | `731a978d0886b7501208f98317e6754830c1d583a255dd8c2c352176c89ccae1` | LP1 | 0/pass | 0:02.54 | 1908996 | 0 |
| `BindRound3Audit` | `7afb743f7ead512e88de58f81a995ff274f9f7334ea54b24eff83aabc0109311` | — | —/blocked | — | — | — |
| `BindClosureStatementAudit` | `8b42018b3f047f912289f1c3f1a6d4ae1c61eb37f25bc7dde06caccc1fdbe023` | — | —/blocked | — | — | — |
| `AspisHonestBudgetBase` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisHonestSelectedSerialized` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisHonestSemanticSerialization` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisLib_Tag` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBAppend` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBAppendFactor` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBAppendLevel` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBAppendSum` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBArrayCells` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBArraySmall` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBEmptyRoot` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBEmptyTarget` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPairAdd` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPointSelectors` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPublicDigest` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPublicEquality` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPublicFactor` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPublicModel` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBPublicNative` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBRightDigest` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemBWeightedAdd` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticCopyTransport` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticFieldTransport` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticPoseidonTransport` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckBoundary` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckDecode` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckPolynomial` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckRound` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckRounds` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckValue` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisSemanticSumcheckWide` | — | — | —/source-provenance-blocked | — | — | — |
| `AspisWeightsGeomStatementCheck` | — | — | —/source-provenance-blocked | — | — | — |
| `BinDecoderInitialStarts` | — | — | —/source-provenance-blocked | — | — | — |
| `BinHonestQueryBudget` | — | — | —/source-provenance-blocked | — | — | — |
| `BinHonestStartFrames` | — | — | —/source-provenance-blocked | — | — | — |
| `D0InstanceAdmission` | — | — | —/source-provenance-blocked | — | — | — |
| `D0ScheduleAdmission` | — | — | —/source-provenance-blocked | — | — | — |
| `DecoderFiniteStartSupport` | — | — | —/source-provenance-blocked | — | — | — |
| `Frozen2StartChargeCompletion` | — | — | —/source-provenance-blocked | — | — | — |
| `Frozen2StartChargePrefix` | — | — | —/source-provenance-blocked | — | — | — |
| `Inspect` | — | — | —/source-provenance-blocked | — | — | — |
| `OracleDecisionFeasibilityMerkle` | — | — | —/source-provenance-blocked | — | — | — |
| `OracleDecisionPrereqStarts` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortActualAcceptanceC6` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortCandidateChecksC4` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortCanon` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortCompactDraft` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortDataChoiceDraft` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortExperiment` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozen2Checkpoint` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozen2Reached` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozen2Resource` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozen2Roots` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozenOrderAccounting` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozenOrderChecks` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortFrozenOrderDecision` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortJoinSplitOrdering` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortReachedRootsC6` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortReachedRunC6` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortRuntimeBindingC7` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortSelectedArithmeticC4` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortSelectedConsumerC6` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortSelectedObservationsC6` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortShortCircuitDecision` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortSparseLeafCountC3` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortStoredAdmissionC4` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortStoredDecisionDraftC4` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortStoredProjectionC4` | — | — | —/source-provenance-blocked | — | — | — |
| `OraclePortStoredReductionC7` | — | — | —/source-provenance-blocked | — | — | — |
| `R0P.CircleSampler` | — | — | —/source-provenance-blocked | — | — | — |
| `R0P.SemBadSets` | — | — | —/source-provenance-blocked | — | — | — |
| `R0P.SemRounds` | — | — | —/source-provenance-blocked | — | — | — |
| `R15WriterModel` | — | — | —/source-provenance-blocked | — | — | — |
| `R16CanonReduction` | — | — | —/source-provenance-blocked | — | — | — |
| `R16DecisionErasure` | — | — | —/source-provenance-blocked | — | — | — |
| `R19BudgetOriginalReads` | — | — | —/source-provenance-blocked | — | — | — |
| `R9PoolCheckpointCodec` | — | — | —/source-provenance-blocked | — | — | — |
| `R9PoolSavedTenModel` | — | — | —/source-provenance-blocked | — | — | — |
| `RWireInitialTag` | — | — | —/source-provenance-blocked | — | — | — |
| `TrustedStd_rangeClone` | — | — | —/source-provenance-blocked | — | — | — |
| `contracts.SdkTypeModels_poolAccountInfoClone` | — | — | —/source-provenance-blocked | — | — | — |

## Final record validation

All eleven [record checks](rebuild-x20/validation.json) passed: all 1,067 landed files are accounted for; attempt names and source hashes are exact; receipts are complete; scopes did not overlap; every scope had the required caps; swaps and OOM events were zero; successful stdout contained neither sorryAx nor ofReduceBool; and successful source/header dependency closures had no affected old-object fallback. Largest per-module peak RSS was 4,185,528 KiB. Final lane disk footprint was 257 MiB before quarantine movement (no deletion). This validates the record and partial replay, not the failed switchover gate.

## Handoff

Established: the frozen landed source inventory, compiled import classification, exact input paths/pin hashes, and only the per-module successful elaborations in this record. Assumptions and theorem statements are unchanged; no end-to-end target is established. Reused: accepted X20 patched library/program builds, x3 packages and the recorded Aeneas-free object subgraphs. Ran: per-module capped compilation of independent committed modules and exact axiom comparisons wherever a requested top completed. Remaining blockers: missing committed provenance for affected host sources, recorded stopped compile branches, and uncompleted/mismatching top axiom gates. Next deliverable: the leads reconcile committed ported-source provenance and packaged external references, then authorize a fresh rebuild for the stopped closure. HOLD stays up for the lead to manage.

Status: target not yet established.

## Round 2

### Frozen landed inputs and provenance findings

Merged current `origin/future-version` (`e72585ef954d69856fc9eba5d3baf7f0ca01b676`)
first. Frozen merged revision: `d98d93a516a633cad0b88a20458b1907b4816b0e`.
All 1,067 landed refine modules are byte-identical to the round-1 frozen
inputs; the upstream change does not justify silently omitting prior findings.
The [round-2 graph and provenance audit](rebuild-x20/round2-provenance.json)
records every landed path/hash/import, the retained compiled graph traversal,
and one shortest import path from each affected landed module to the missing
name. This checks current committed blobs, not sparse checkout availability.
The 1,392 x6 source bytes proposed below supply the prior library provenance
repair; their landing is still a prerequisite for replay.

**Finding A/D-1:** `AspisSemanticHighRanges.lean:2` and
`AspisSemanticRound7Audit.lean:28` import `TrustedStd_rangeClone`.
The real source is `lean/refine/contracts/TrustedStd_rangeClone.lean`, module
`contracts.TrustedStd_rangeClone`, declaring
`AspisContracts.TrustedStd.rangeClone : Prop`. Nineteen landed modules reach
this mismatch. None is excluded. No top-level source of the requested module
name was retained in the round-1 host-source scan. A committed file under a
different module path is not substituted by guessing an import-root change.

**Finding D-2:** historical object name
`contracts.SdkTypeModels_poolAccountInfoClone` has no corresponding landed file.
The actual landed source is
`lean/refine/contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean`, module
`contracts.S2TrustedSdkBorrow_poolAccountInfoClone`, declaring
`AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone : Prop`. No landed
import of the historical module name was found. No rename or contract
replacement was performed.

Unlanded overlays with no landed consumer are listed separately in the audit
for exclusion from the later replay, including SemB round 2, semantic round 10,
Inspect and the unlanded honest serialization modules. Any landed consumer of
a missing source remains a finding rather than an exclusion.

### B: standalone source evidence commit and mandatory stop

Evidence-only commit: `37cccb97b2eae608bc3890682a4af8af806d65d9`.
It adds [the complete copied source tree and provenance](../../../../evidence/aspis-extraction-20261112/x6-ported-src/README.md).
There are 1,392 final ported Lean sources, each with SHA256 and import list;
all match an independent read-only host inventory. All 1,392 recursive source
and dependency compile keys reproduce exactly and match the retained success
markers. All 227 reused x3 inputs match their explicit input hashes. All 1,392
corresponding x6 `.olean` hashes are inventoried; no object tree was copied.
The retained scope receipts have no direct per-module input hashes. Their
absence is explicit: the later round-2 compile from the committed copy is
required evidence, and has not run here.

The pre-port carried sources, retained pipeline/compile scripts, trim inputs,
closure tables, historical port diffs, classification and receipts are included.
No retained single script applying all later port proof edits was found; the
pipeline is not misrepresented as such a script. The upstream L187/x3 trees
are referenced by the historical tables rather than copied wholesale.

Validation actually run: read-only host collection; full source/hash/import
inventory; recursive-key and reused-input comparison; complete frozen tracked
Lean catalog check for prior missing sources; current landed import traversal;
per-file size check (largest 2,729,631 bytes); source evidence verifier exit 0.
No compiler, package replay, theorem check or new axiom audit ran. No host files
were written. HOLD was absent when inspected; its old round-1 retained record
remains unchanged. No new theorem or assumption was introduced or discharged.

Non-zero collection/check commands: initial tar exit 2, exact error
`tar: x6/run/records.tsv: Cannot stat: No such file or directory` followed by
`tar: Exiting with failure status due to previous errors`; actual result/key/ok
records were then collected successfully. The worktree-relative sparse-config
probe exited 1 (`cat: .git/info/sparse-checkout: Not a directory`). The copied
evidence whitespace check exited 2; [all exact diagnostics](rebuild-x20/round2-evidence-whitespace-check.txt.gz)
are retained. Source whitespace and empty TSV fields were preserved to keep
byte identity. There were **no non-zero compiler exits in round 2**, because
no compile launched.

Stopped at the explicit B boundary for the lead to land the standalone evidence
commit. C–F remain pending. In particular, no slice equality rename candidate
has been prepared or committed, no R0P rerun or unbound-carrier replay has run,
and no mapped axiom-set gate has been accepted. After landing, merge the new
current landed set and record its revision before continuing; check HOLD
before every compile, use one admitted 8 GiB scope at a time, preserve exact
errors and adapt nothing. D retains its separate review stop.

Status: target not yet established.

## Round 3

### Step 1 mandatory stop: declaration-name difference

Merged `origin/future-version` at `2296b5fe7a44cde6823096e1bbbc435945fdb986`
(B landed), producing `078d9d2307d0541acfa17bbd8c30b85640d7f1a1`.
Read `/Users/dominic/ZK/AGENTS.md` completely. No Lean compile launched.

Read-only SSH recovered the retained lane source copies listed in
[host-copy-comparison.json](rebuild-x20/round3/host-copy-comparison.json).
That record gives every absolute host path, host and committed SHA256, and
byte comparisons. Exact host bytes are retained as `.lean.txt` records,
with full-file and declaration-level unified diffs beside them. Declaration
comparison preserves every byte from `def _root_.` through the body before
`#print axioms`; it does not normalize whitespace or rename identifiers.

- `W/p0/sem/src/contracts/TrustedStd_rangeClone.lean` is fully byte-identical
  to committed `lean/refine/contracts/TrustedStd_rangeClone.lean`:
  SHA256 `30b1a5ebfe7021409039eeef0b847aaef6f859ad802103cfa823b5007376c103`.
- `W/p0/acc/pool-src/contracts/SdkTypeModels_poolAccountInfoClone.lean`
  has SHA256 `f8b21f657c8aa258e84392a811a0ed9cb7c058ab52b14d3bf3805cf305eba531`.
  Its declaration differs from the committed counterpart; see
  [exact declaration diff](rebuild-x20/round3/pool-historical-declaration.diff).
- The separately retained current Pool source,
  `W/p0/acc/pool-src/contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean`,
  is fully byte-identical to that committed counterpart:
  SHA256 `2b37aece53d3e2ebf559929eaa3c9db8b43bfb9ce5a48b3f9ac3adae76d2ea93`.

The historical declaration is
`AspisContracts.SdkTypeModels.poolAccountInfoClone`; the committed declaration
is `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone`. The Prop body
bytes match, but the declaration bytes do not. This is a declaration-name
difference, not a proved equivalence or permission to substitute contracts.
Under round 3 ruling 1 ("If ANY declaration differs ... STOP and report"),
work stopped here. No import-resolution checker or shims were written,
no plumbing changed, and C–F remain pending. The retained copies are source
recovery evidence only: this round did not establish which exact source
produced each historical object. Round 2 found no landed consumer of the
historical Pool module name; that earlier finding has not been replaced by
an exhaustive round-3 import check.

Validation actually run: fetch/merge; read-only host path inventory and source
collection; exact comparison against committed blobs; SHA256 and unified
file/declaration diffs. Reused: round-2 provenance findings only. No theorem
statement, hypothesis, proof, Rust, emitted Lean, model, Aeneas library, or
host file changed; no new axiom audit or compile receipt exists. No assumptions
were discharged, added, or changed. Remaining blocker: lead disposition of
the historical Pool declaration difference, followed by completion of source
provenance and the exhaustive import-resolution check. Next deliverable after
that disposition: the checker and, only where authorized by byte-identical
declarations, a standalone shim commit for landing review.

Status: target not yet established.

## Round 4

### Binding dispositions and standalone shim

Read `/Users/dominic/ZK/AGENTS.md` completely. Initial fetch/merge reported
already up to date at the round-3 branch head `645d8fca9b2`. The shared
`origin/future-version` ref subsequently advanced during source auditing.
Merged its frozen revision `cd0ee2d6473a09ff18296f2e1d68b3647a4326cc`, yielding
`8a27bd964a720b3f4ba39c6cfa01447812fa892c`; final checks use those immutable
hashes, not the moving ref. The [landed source delta](rebuild-x20/round4/landed-source-delta.tsv)
records all 22 new refine files since round 3. They are included in this audit;
their compile delta remains pending C–F.

Per the one-tx lead's binding disposition, historical
`W/p0/acc/pool-src/contracts/SdkTypeModels_poolAccountInfoClone.lean` is a
**STALE OVERLAY OBJECT** from before the S2-ENTRY reclassification, not a
landed dependency. The exhaustive current source check finds zero landed
imports of that module and zero references to
`AspisContracts.SdkTypeModels.poolAccountInfoClone`; exactly 16 landed files
use/declare `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone`.
Round 3's retained exact diff shows that the only declaration difference is
the namespace. No Pool shim, alias, equivalence theorem, or contract change
was made. This disposition supersedes the round-3 stop on that stale object;
it does not attribute current sources to historical compiler receipts.

Standalone shim commit **`41679aec604`** changes exactly one file,
`lean/refine/TrustedStd_rangeClone.lean`, containing only:

```lean
import contracts.TrustedStd_rangeClone
```

It adds no declarations and needs no additional plumbing. It remains absent
from the frozen landed revision. Send this commit alone for landing; the
merge and audit-record commit are not part of the requested shim slice.

### Exhaustive read-only import and receipt checker

[check_import_resolution.py](rebuild-x20/tools/check_import_resolution.py)
runs with `python3 -I`, reads committed Git blobs, emits JSON on stdout, and
writes neither sources nor host files. It checks every explicit import in
all **1,106 landed refine files**, including bind, contracts and r33-436.
There are **2,234 import edges and 1,147 distinct imported module names**.
Each resolution records its committed path/blob/SHA256 or an exact upstream
package source revision/path/blob/SHA256. Explicit source roots and the
retained byte-matched object-set source plan are used; historical lane
sources and arbitrary basename matches are not resolution candidates.
All 1,392 committed x6 manifest source hashes are checked. The 21 standard
package witnesses use Mathlib `9d581dfff2e41de989072ea63abf3daf69311520` and
Lean `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`: read-only host Git/source
checks, with Lean bytes compared to that exact upstream commit. Source-name
resolution does not establish elaboration or the recursive build closure.

The [complete final report](rebuild-x20/round4/import-resolution.json.gz)
finds exactly one unresolved landed import:
`TrustedStd_rangeClone`, directly imported by `AspisSemanticHighRanges` and
`AspisSemanticRound7Audit`. There are **no other unresolved imports**.
Exactly 19 landed modules transitively reach this name. Checking the frozen
landed tree together with the separately committed shim gives **zero
unresolved imports**, including the shim's own contract import. The checker
returns **1** for the expected missing shim in the landed tree; its separate
`candidate_unresolved` list is empty. It does not treat an unlanded shim as
already landed.

The receipt audit scans all committed refine JSON/JSON.gz records, supporting
uppercase/lowercase path fields, argv, shell commands, nested receipts and
inherited environments. It records each matching attempt and JSON location,
including failed and historical attempts. Across 142 receipt-bearing record
files, **5,772 receipt occurrences flag 1,101 distinct landed modules** with
lane overlay paths before non-lane builds. Occurrences can duplicate the same
attempt across retained records; these are not 5,772 fresh compiles. Any lane
root is conservatively flagged, including this lane's output roots: its
location alone cannot certify an overlay-free dependency closure. Expanded
receipt paths are preferred to shell expressions; unresolved shell expressions
are not certified as complete final environments.

The five remaining modules have no recoverable recorded `LEAN_PATH`:
`AspisDigGuard`, `AspisMerkleLeafAudit`, `AspisMerkleRound4Audit`,
`AspisMerkleRound5Audit`, and `AspisMerkleSortAudit`. They are unknown, never
classified clean. Another 1,633 retained receipt/summary occurrences lack a
path, even when another record supplies a flagged path for that module.
Every module's status and all missing occurrences are explicit in the report.
**No final environment is approved.** C–F must build/use only committed-tree
sources and their dependency closure, without lane overlay fallback.

Reproduce the final audit offline from the retained package witnesses:

```sh
python3 -I docs/research/future-version/refine/rebuild-x20/tools/check_import_resolution.py \
  --landed cd0ee2d6473a09ff18296f2e1d68b3647a4326cc \
  --candidate 8a27bd964a720b3f4ba39c6cfa01447812fa892c \
  --package-witnesses docs/research/future-version/refine/rebuild-x20/round4/import-resolution.json.gz
```

Expected exit: 1, with only the landed shim gap and no candidate gap. The
[validation record](rebuild-x20/round4/validation.json) retains the exact
executed command, checker/report hashes, exit, wall time (6.005 seconds),
child peak RSS (375,685,120 bytes on macOS), parser fixture results, and
byte-identical online/offline output comparison. No Lean compile or
`#print axioms` ran; the shim has no theorem statement or hypothesis.
No assumptions were introduced, changed or discharged.

Diagnostic checker outputs are retained alongside the final report:
the initial scan supported only structured receipt fields; the next added
argv/shell/nested formats and fixed candidate resolution of an otherwise
unused contract module. A subsequent diagnostic used a moving upstream ref
with an older package witness set and reported three missing Mathlib
witnesses, not established source gaps. The final frozen run recollected and
verified all 21 witnesses and resolved those three imports. Parser changes
were checked against every earlier imported-module list and nested-comment,
multiline/multiple import and string fixtures. These checker corrections
required rerunning the checker; no formal regression was repeated.

### Mandatory landing stop

HOLD was absent on the read-only host inspection. No compile launched, no
scope/admission was requested, and no host file was written; the one-scope,
8 GiB/no-swap compile policy therefore had no launch to govern. No wallet/key,
Rust, emitted Lean, model, Aeneas library, proof body, or shared environment
was changed.

Stopped after (2)+(3) as instructed. The shim is ready for the lead's landing
review. After it lands, merge the new upstream revision and perform C–F:
R0P four, the 19 importers with exit 0 and identical axioms, finding modules
on the unbound path, the bijectively mapped axiom gate, and the landed delta
replay, all with an environment built only from committed-tree sources.
Then prepare the sliceArrayEq rename candidate and stop for review. None of
those compiles, axiom comparisons, rename preparation or switchover has run
in round 4. No security/refinement target is established by this import audit.

Status: target not yet established.

## Round 5

**Replay complete; gate NOT APPROVED. Stopped for rename-candidate review.**

The initial fetch/merge was already up to date: upstream
`cd0ee2d6473a09ff18296f2e1d68b3647a4326cc`, frozen branch revision
`3b29d43dbc4f9ad740c2c9969735258caa3cc6bf`, including shim `41679aec604`.
The shim was compiled here without waiting for upstream landing. A later
explicit tracking-ref fetch merged upstream
`f055842c33fd594f6f272f0382e1bb972ff2ac8b`, producing the delta freeze
`726eedd279f5285538e9eda3f446117c5faabc04`, initially adding 38 refine modules.
A subsequent tracking-ref fetch merged upstream
`d8047fa5d5f2db70c0309d5ea59919ea3ae19d99`, producing the final delta freeze
`76a8dc55cac1cf2ff32f9ce2b85995c0428d4ed7`. It adds another 162 refine modules.
The final queued delta covers all 200 refine additions plus 16 newly reachable
committed support modules (216 new recursive keys); no existing key changes.
The final branch contains 1,307 refine modules: 1,306 upstream-landed files
plus the separately committed shim. The legacy source-plan/result field
`landed` denotes membership in the branch's refine source set, including that
shim; it is not a claim that the shim has landed upstream.

The [initial source plan](rebuild-x20/round5/source-plan.json) and
[delta source plan](rebuild-x20/round5/delta/source-plan.json) read Git blobs,
not lane source overlays. The model sources come from the committed
`x6-ported-src` evidence copy, with the landed binding sources selected on the
bound path. New bound and unbound output roots are each complete namespaces;
no old lane directory or `x6/objs` is on their LEAN_PATH. The only x6 reuse is
by individual read-only references whose entire source closure is unchanged
and Aeneas-free. All 1,392 live x6 object hashes match the committed retained
manifest ([check](rebuild-x20/round5/x6-object-check.json)). Accepted X20
library/program objects and the nine pinned package roots are reused.
All 15 accepted packaged source files match committed blobs; all eight
principal raw/packaged Funs/Types hash checks match the supplied pin.

`AspisSemanticPublicFinding`, `AspisSemanticPublicEquation`, `AspisDigGuard`
and the explicitly baseline-only inspector `BindImpactAudit` are classified
UNBOUND. Their source bytes and statements are retained. All other landed
modules use their transitive verifier, Pool, joint or model classification
in the bound universe. These classifications make no equivalence claim
between the pre-binding and corrected carriers.

The unchanged `contracts.CoreArraySliceOps_sliceArrayEq` compiled with exit 1:

```text
CoreArraySliceOps_sliceArrayEq.lean:21:4: error(lean.unknownIdentifier): Unknown constant `Aeneas.Std.Slice.Insts.CoreCmpPartialEqArray.eq`
CoreArraySliceOps_sliceArrayEq.lean:22:6: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.ok` could not be determined
```

Its failed elaboration printed `sorryAx`; that output is rejected. Its object
is absent and dependants are blocked. The full source-path diagnostics,
hints, stdout, stderr and receipts are retained in the final evidence. No
landed source is adapted. Independent branches continue.

Three committed diagnostic modules contain hard-coded report writes outside
this lane: `AspisR33ConstantWalk`, `P0EnvAudit`, and `AspisGeomRound8Audit`.
Their source bytes are unchanged. Their launches are write-confined by
Linux Landlock to this lane, so an attempted shared-report write must fail
normally and be reported. The lane-only positive/negative confinement plants
pass ([record](rebuild-x20/round5/confinement.json)); no path redirection or
Lean/library interposition is used.

All compiles use one admitted `FV_CAP_G=8` fv_slot scope at a time,
`lean -j1 -M7000 -DElab.async=false`, explicit LEAN_PATH, and a HOLD check.
Two completed-scope checkpoints changed driver plumbing only: pre-binding
classification of AspisDigGuard, then protection of the three report writers.
No Lean process was killed and no completed module was replayed by those
resumes. Queued audit controllers were revised before they launched a compile.
A queued scratch-controller log was reused once while it contained only wait
messages; no source, object or compile receipt was lost.

The [external-map inputs](rebuild-x20/round5/external-map-inputs.json) retain
all 119 program-tagged raw-template declarations, their exact Source lines,
identical packaged declaration-block hashes, X19 shared-names.tsv rows,
and retained raw printed types. The final audit uses Lean.collectAxioms,
the operation behind #print axioms, with full Name.toString values. Exact
set equality, map injectivity/surjectivity on listed externals, same-external
provenance/types, and unchanged standard axioms are mandatory. Comparator
plants reject extras, omissions, non-injective/ambiguous maps, unverified
external identities and a renamed standard axiom. Missing evidence is never
called a pass.

The sliceArrayEq candidate is prepared only under
[rename-candidates](rebuild-x20/rename-candidates/REPRODUCE.md), with the
one-reference diff, old/new source and Prop SHA-256 values, inverse-map byte
comparison, unchanged contract comment and exact trust-map row bytes. Its
scratch compile ran last, after the other replay and axiom work completed.
It is not installed in lean/refine and cannot satisfy a normal replay edge.

Every non-zero Lean exit has its exact error, full stdout/stderr and receipt in
[compiler-errors.md](rebuild-x20/round5/compiler-errors.md): the sliceArrayEq
errors above; `P0EnvAudit` exit 1, line 22:0, `permission denied (error code: 13)`
for `W/p0/env/r33-import-graph.tsv`; `AspisR33ConstantWalk` exit 1, line 16:0,
the same error for `W/p0/env/r33-final-model-measure.tsv`; and one focused
inspector exit 1, `cannot import non-module contracts.TrustedStd_rangeClone from module`.
Only the inspector import mode was corrected. No proof source was adapted.
Tooling-discovery non-zero exits are kept separately in
[operational-nonzero.json](rebuild-x20/round5/operational-nonzero.json).


### C: committed-tree replay

The initial 3,945 source contexts finished with 1,611 passes, 2,124 provenance-checked
reuses, 3 failures and 207 blocked contexts. The final 216-key delta added 168 passes
and 48 blocked contexts. Across both: 1,779 passes, 2,124 reuses, 3 failures and
255 blocked contexts. These are source-context counts, not unique refine modules.
An explicit fresh Zerocheck compile supersedes its historical reuse row.

All four requested R0P targets passed with exit 0 in the complete bound object root:
`R0P.PositivityChain`, `R0P.CopyRegistry`, `R0P.LogUpCompress`, `R0P.Zerocheck`.
Zerocheck's newly recovered old baseline comes from its hash-matched retained pure
x6 object; it is not claimed as a recovered historical environment receipt.
The shim `TrustedStd_rangeClone` passed, source SHA-256
`6751ac4ca7f4ee68458485026e1b6efe1a327db03120cbd1df24274d86a6335b`,
object SHA-256
`1a338e8d4bd512ec481e0bb3910b2526c445071c5c578978b2ada650eb4cb5b5`.

Of the 19 original transitive shim importers, 16 pass; the following three are
blocked by the unchanged sliceArrayEq dependency failure, not the shim:
`AspisSemanticRound7Audit`, `AspisSemanticRound8Audit`, `AspisSemanticRound9Audit`.

The exact 19-member results, commands, source hashes and dependency status are in
[focused-results.json](rebuild-x20/round5/focused-results.json), the per-context
[module gates](rebuild-x20/round5/module-gates.json), and complete compressed receipts.

### E/F: pre-binding findings and landing-record axiom equality

All four UNBOUND targets passed: `AspisDigGuard`, `AspisSemanticPublicFinding`,
`AspisSemanticPublicEquation`, and baseline-only `BindImpactAudit`.
The first three match their landing-record axiom sets (5, 4, and 4 observations);
BindImpactAudit adds no independently recorded axiom declaration.
No carrier correction was inserted into their source path.

The five modules without recoverable environment receipts in round 4 are:

| Module | Committed-tree result | Axioms against landing record |
|---|---|---|
| `AspisDigGuard` | exit 0, unbound | PASS {'PASS': 5} |
| `AspisMerkleLeafAudit` | exit 0, bound | PASS {'PASS': 9} |
| `AspisMerkleRound4Audit` | blocked; no compile launched | unavailable; not credited |
| `AspisMerkleRound5Audit` | blocked; no compile launched | unavailable; not credited |
| `AspisMerkleSortAudit` | exit 0, bound | PASS {'PASS': 7} |

Both external maps pass: verifier 45 entries and Pool 74, with unique domain/range,
identical raw-template declaration blocks and Source lines, and equal printed types
after only program-namespace removal. Every pair cites X19 `shared-names.tsv`.
The type displays were rendered on both sides with the same explicit width; no
whitespace relaxation was used. See [verified map](rebuild-x20/round5/external-map-verified.json).
Every observed external is listed with its trust row in
[observed-externals-trust-rows.json](rebuild-x20/round5/observed-externals-trust-rows.json).
All current successful axiom observations are within the allowed standard/emitted set.

Exact set equality still FAILS overall. The 11,112 declaration observations contain
10,695 passes, 405 missing baselines and 12 failures (observations may repeat a
declaration in audit importers). Among 1,307 branch refine modules: 1,005 pass,
25 have no independent recorded declaration, 14 lack a matching baseline, 5 fail,
3 fail compilation, and 255 are blocked. Missing evidence is never waived.
The exact failing comparisons and their original landing-record pointers are in
[axiom-findings.json](rebuild-x20/round5/axiom-findings.json):

- `AspisWeightsRowJoin`, `AspisRefine.weights_circle_coeff_0`: landing record includes
  `Classical.choice`; replay contains only `propext` and `Quot.sound`. Exact standard
  axiom equality fails even though the dependency set is smaller.
- `AspisPoolSeedCreationTrace`, `AspisRefine.Pool.SeedCreationCalls`: the recorded
  `solana_system_interface.instruction.create_account_with_seed` dependency is absent
  after the verified namespace map. Set equality fails.
- Ten observations in `AspisPayoutModel`, `contracts.SdkTypeModels_poolPubkeyEq`,
  `AspisP1AccRound5PoolAudit`, and `AspisP1AccRound6Audit` have historical bare `choice`
  versus current full `Classical.choice`. The old abbreviation is unresolved; no
  standard-axiom rename or equality waiver is applied. Two are audit importer
  observations, so the module and declaration failure counts differ.

Universe applications in printed constant occurrences are parsed as Lean syntax
(e.g. `Quot.sound.{u}` has constant Name `Quot.sound`); the original display tokens
are retained. Malformed Markdown spans and historical failed-elaboration `sorryAx`
outputs are retained as rejected evidence, never used as passing baselines.

### D: scratch rename candidate; review stop

The final Lean action was scratch attempt
`REBUILD-X20-R5-candidate-1794885937406692380`, exit 0, wall 0:02.08,
peak RSS 2,705,920 KiB, swaps 0. Conditions (i)-(iv) pass in
[sliceArrayEq.json](rebuild-x20/rename-candidates/sliceArrayEq.json): explicit bijective
one-pair map, reproduction script/receipt, same-external evidence, unchanged trust-row
text and Prop structure with old/new hashes, and exact mapped axiom equality.
Its axioms are `propext`, `Quot.sound`, and
`AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq`.
No candidate object is on the normal replay paths. Nothing is adopted into
`lean/refine`, and blocked dependants were not replayed through the candidate.
**STOPPED for review.**

### Evidence and limits

[Validation](rebuild-x20/round5/validation.json) covers all 1,885 compile attempts:
1,782 source-replay attempts, 3 scratch preflights, 95 successful full-name axiom
batches, 1 failed focused inspector, 3 fixed-width type audits, and 1 final candidate.
Every receipt records target, argv, source revision/hash, LEAN_PATH, exit, wall,
peak RSS, swap, admission and cgroup limits/events, plus axiom output. All record
checks pass; scopes never overlap; swaps and OOM events are zero. Maximum RSS is
6,290,444 KiB (`BinHonestStartFrames`). No unchanged full regression was repeated.

Complete evidence is retained as `replay-receipts.json.gz`, `delta-receipts.json.gz`,
`scratch-receipts.json.gz`, `axiom-receipts.json.gz`, `flat-type-receipts.json.gz`,
`axiom-inspector-failures.json.gz`, and `host-evidence.tar.gz` under
[round5](rebuild-x20/round5/README.md). Hash/source checks and driver checkpoints
are preserved there. Accepted X20 libraries and Aeneas-free x6 references were
reused; the requested four R0P targets, committed affected closure, delta,
pre-binding findings, full-name axiom inspectors and candidate were run here.

No new theorem or hypothesis is introduced or discharged. Existing contract and
trust-boundary assumptions remain. This is compilation and axiom/provenance
evidence, not source-to-model or security closure. The next deliverable is review
of the scratch rename and adjudication of the exact landing-record differences;
any source change requires its own focused replay.

Status: target not yet established.

## Round 6 — approved rename, blocked-context recovery, and old baselines

**Gate: NOT APPROVED. Status: target not yet established.** All 255 previously
blocked contexts now compile, and `AspisStage2TransportOCASix`,
`AspisStage2TransportOCASeven`, and `AspisStage2TransportOCALib` compile on
symlink-free paths with axiom sets exactly equal to their landing records under
the verified name map. The remaining gate gaps are listed below; no missing
baseline is credited as an axiom pass.

### Frozen source and branch-local adoption

Merged `origin/future-version` first: upstream
`4deb899b65580c6942be85f74b030b953cb1a82f`, merge
`eb78aea11cff925c2e5ab398e837c4c83614d95e`.
The approved one-pair rename is committed alone in
`48c1800709be2e954b7135203bfd472dea8466e2`, at
`lean/refine/contracts/CoreArraySliceOps_sliceArrayEq.lean`.
Its SHA-256 is
`1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56`.
The old reference is `Slice.Insts.CoreCmpPartialEqArray.eq`; the new reference is
`AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq`. The Prop, trust row and comment
are unchanged under the inverse map. This remains branch-local: upstream's
contract still has the original `5bfdb209…` bytes. It is not sent to
future-version by this job.

A subsequent upstream delta added 25 Lean modules. Its merge freezes this run at
`9d87f43ff6fd4499c475ec0012d5cedc9b58f640`, upstream
`783df0b05e068c91d59b67e2dc9e2ee9052fb273`. All existing recursive keys were
unchanged by that delta. There are 1,418 branch refine modules, including the
branch-only range-clone shim. Exact revisions and hashes are in
[adoption-and-revisions.json](rebuild-x20/round6/adoption-and-revisions.json).

### Compilation and axiom results

The focused replay ran 367 successful source compiles: the contract, the 255
blocked contexts, 86 initial upstream additions and 25 delta additions. It reused
3,903 exact recursive-key objects and retained the two unchanged diagnostic
failures. No context remains compilation-blocked. These are source-context
counts, not security-proof counts. See the exact
[255-context results](rebuild-x20/round6/blocked-context-results.json),
[OCA results](rebuild-x20/round6/oca-focused-results.json), and
[complete receipts](rebuild-x20/round6/replay-receipts.json.gz).

The final axiom comparison has 14,892 passing declaration observations,
zero mismatches, zero unaccepted axioms and zero missing requested current
observations. Another 669 supporting-context observations lack baselines:
608 are unbound non-primary contexts and 61 are bound non-landed support
observations. They remain uncredited and are individually listed in
[axiom-findings.json](rebuild-x20/round6/axiom-findings.json).
The primary-module gate is 1,408 passing comparisons, four independently observed
empty old/new declaration inventories, four without independent old evidence,
and two retained diagnostic compilation failures. Full sets, historical variants,
source provenance and trust rows are in the [round-6 evidence index](rebuild-x20/round6/README.md).

The comparison now normalizes the historical `source-sha256` field as well as
`source_sha256` and source-target `sha256`. Two geometry observations that first
appeared to add slice equality/ne axioms actually have different explicit source
hashes (`abc90f5b…` / `7844b3c3…` versus current `9cfbba70…` / `8ad88b56…`).
They are excluded as different-source evidence; no external difference is waived.
Their exact record pointers and hashes are retained in
[excluded-different-source-observations.json](rebuild-x20/round6/excluded-different-source-observations.json).

### Binding rulings applied

**Logical axioms:** removing a logical axiom is allowed only with an unchanged
statement; adding one is forbidden. An external may be neither added nor removed
without explanation. The full old/current printed statement of
`AspisRefine.weights_circle_coeff_0` is byte-identical, SHA-256
`a1a27ef19b571ca9c6ffc9037dde21b7be4137539bd520e1c960e07c2c01d7db`:

```text
∀ {F : Type} [inst : Field.{0} F] (x y : F), Eq.{1} (AspisRefine.weightsCircleCoeff x y 0) (AspisWeightsFactors.circleFactor x y)
```

The `Classical.choice` removal satisfies the strict-subset condition; the current
proof is `rfl`. Matching successful landing records already have only `propext`
and `Quot.sound`. The earlier choice-bearing observation came from a failed
whole-module compile and has a different explicit source hash; it is retained,
not promoted to a successful module baseline. See
[printed statements](rebuild-x20/round6/weights-printed-statement.json) and
[the ruling record](rebuild-x20/round6/weights-ruling.json).

**SeedCreationCalls:** the loaded declaration
`AspisX2.solana_system_interface.instruction.create_account_with_seed` remains
an axiom, with no body or redirect. Fresh root collection prints it in the
`SeedCreationCalls` axiom set and matches the old landing set under the map.
The imported cache omits it; processing `.create` before the inductive in a shared
collector state reproduces that exact omission. The compiler's exported axiom
cache retains a cyclic inductive/constructor sentinel result. This is a reproduced
display/cache artifact, not an accepted external removal. The ordinary
`#print axioms SeedCreationCalls.create` output also contains the mapped external.
The inspector uses a diagnostic namespace copy of the pinned toolchain collector;
no installed Lean/Aeneas library or emitted source was modified. Exact printed
sets, the still-axiom declaration, source hash and reproduction are in
[seed-diagnostic.json](rebuild-x20/round6/seed-diagnostic.json) and
[audit-receipts.json.gz](rebuild-x20/round6/audit-receipts.json.gz).

**Bare choice:** each of the ten observations is resolved separately using its
recorded-source hash and the explicit `open Classical` at source line 34
(`AspisPayoutModel`) or line 7 (`SdkTypeModels_poolPubkeyEq`). There is no global
spelling assumption. All observation/record pointers are in
[choice-per-observation.json](rebuild-x20/round6/choice-per-observation.json).

### Old baselines and remaining gate gaps

Of the original 25 modules without a recorded declaration and 14 without a matching
baseline, 36 now have old-environment baselines. The unrecovered three are
`AspisRefineEnv`, `BindImpactAudit`, and `TrustedStd_rangeClone`.
Four investigation modules also have recovered old baselines. Nine additional
gaps discovered in this round were checked: eight were recovered, while
`AspisRRObligationPublicHybridLaw` remains unrecovered. All four remaining cases
lack a recorded old path with an available object and hash-matched retained source.
No current object was substituted as an old baseline. New observations of retained
old objects are labelled as new evidence, not fabricated historical receipts;
source/object hashes and exact old paths accompany them. See
[old-recovery.json](rebuild-x20/round6/old-recovery.json) and the
[original 39-module results](rebuild-x20/round6/missing-baseline-results.json).

`P0EnvAudit` and `AspisR33ConstantWalk` retain their round-5 exit-1 evidence:
`permission denied (error code: 13)` for their hard-coded writes outside the lane.
They were not rerun unchanged or granted broader write access. Five new inspector
exits were non-zero: private collector API access, `import all` without `module`,
two missing command imports in old-model environments, and generated private names
printed as ordinary identifiers. Each was corrected only in the inspector, with
new attempt names; failed observations are rejected. Every non-zero Lean exit has
full stdout/stderr/time/exit verbatim in
[compiler-errors.md](rebuild-x20/round6/compiler-errors.md). Non-Lean discovery and
tooling errors are in [operational-nonzero.json](rebuild-x20/round6/operational-nonzero.json)
and the retained preflight log.

### Resource and fidelity checks

All 458 new compile attempts use one admitted 8 GiB scope at a time, no swap,
HOLD checks, explicit LEAN_PATH and `lean -j1 -M7000 -DElab.async=false`.
Peak RSS is 5,493,384 KiB; all swaps and OOM events are zero, and scopes never
overlap. No Lean process was killed. A controller-only checkpoint allowed its
active capped child to finish normally; its recovered receipt is included.
The final lane footprint is 1.6 GiB. Exact commands, targets, revisions, source
hashes, exits, wall times, RSS, swaps and axiom output are in the
[validation](rebuild-x20/round6/validation.json) and
[resource ledger](rebuild-x20/round6/resource-metrics.json).

The committed-tree roots and accepted X20 roots have no symlinks. Reused objects
are individual hard-link references checked by recursive key, hash and inode;
no object tree was copied. There is no scratch-candidate object, old proof-lane
overlay or unfiltered x6 root on a replay path. The four pinned emission hashes
match the brief. No theorem or hypothesis is added or discharged, and no model,
Rust, emission or installed library is changed. This establishes packaging/replay
and axiom-provenance results for the frozen source, not source-to-model refinement
or security closure. The next deliverable is the four missing old-evidence cases
and reconciliation of the two diagnostic writers before gate approval.

Status: target not yet established.


## Round 7 — final dispositions and frozen gate

**GATE: APPROVED (pending the other lead's cutover merge)**

Frozen merged source revision: `ac47293cd0f8a503795a45c21b711a23f72e7fc2`; upstream
`99a048feb3326915557d050b089cfcedb5534fdb`. Merged `origin/future-version` first, on top of
round-6 record commit `5ada79c5c84`. Round 6's frozen source was
`9d87f43ff6fd4499c475ec0012d5cedc9b58f640`. The delta adds 69 Lean modules
(54 pinned-fixture modules and 15 RR modules); no old recursive dependency key
changes. This is a delta replay, not "no delta" and not an unchanged full regression.

### Counts and replay evidence

The frozen branch contains 1,487 refine modules (1,486 on
upstream plus the branch-only shim): 1,478 PASS; 1 PASS_IMPORT_SHIM; 4 EMPTY_OLD_AND_NEW_MODULE; 4 EXCLUDED_TOOLING. Thus
1,483 modules are included in the release replay manifest,
and four tooling modules are explicitly excluded. There are no unresolved
primary-module gate failures. Historical pre-binding findings
`AspisDigGuard`, `AspisSemanticPublicFinding`, and `AspisSemanticPublicEquation`
retain their separate unbound contexts from rounds 5/6, with exact paths in the
[release replay manifest](rebuild-x20/round7/release-replay-manifest.json); those
objects are not placed on the bound environment paths below.

All 69 new source compiles pass; 4,272 unchanged
source contexts reuse round-6 evidence, including the retained diagnostic writer
failures now dispositioned as excluded tooling. Both generated-fixture `--check`
commands pass. Changed chunks were inspected for broad unfolding and large
`norm_num`/`decide` reductions; list membership is bounded per chunk, byte lengths
use symbolic list lemmas, and the slice/trace bridge uses named symbolic certificates.
No source or model was rewritten for the replay.

Delta axiom comparison counts: `{"PASS": 2646}`;
zero missing requested current observations and zero unaccepted current axioms.
Unchanged round-6 comparisons and its explicitly justified name map/rulings are
reused by exact recursive key, source hash and object hash. Its 669 supporting-context
missing-baseline observations remain individually retained and uncredited; none is
an unresolved primary-module obligation. Full declarations, printed types and
axiom sets are in the [audit receipts](rebuild-x20/round7/audit-receipts.json.gz),
[delta comparisons](rebuild-x20/round7/delta-axiom-comparisons.json.gz), and original
RR/P3 landing records. These are the claims already made by their source lanes,
not new whole-component refinement claims.

### Binding final dispositions

1. **`TrustedStd_rangeClone`: PASS_IMPORT_SHIM.** Its only source command imports
   `contracts.TrustedStd_rangeClone`; its own gate is the retained exit-0 compile
   plus verified resolution to that committed-tree object's replay path. It
   introduces no declaration. The baseline is the imported contracts file, whose
   old/current source SHA-256 is byte-identical:
   `30b1a5ebfe7021409039eeef0b847aaef6f859ad802103cfa823b5007376c103`.
   That contract's round-6 axiom comparison passes and is unchanged.
2. **`AspisRRObligationPublicHybridLaw`: PASS.** Baseline: RR-LEAN round-17
   `RR17-public-law-1`, exit 0, wall 0:03.16, peak RSS 4,378,292 KiB, swaps 0,
   source revision `e10591509b8f8ee153f0190bb3b16053f8cc2cad`, source SHA-256
   `d59bfddc117420d441891faca7650e74cb01d626e9aa1ff499b2f35495e123f0`.
   Its historical source has no `#print axioms` command; the record therefore
   labels the baseline print honestly as a new inspection of the retained
   hash-matched old object on the recorded round-17 path, not as historical stdout.
   Old and current `#print axioms AspisRR.Obligations.PublicHybridLaw` are exactly
   `["Classical.choice", "Quot.sound", "propext"]`; full printed types are byte-identical.
   See [receipt and disposition](rebuild-x20/round7/public-law-disposition.json).
   It remains an alias of the open `PublicHybridDensity` obligation, not its proof.
3. **`AspisRefineEnv` and `BindImpactAudit`: TOOLING.** Excluded from the axiom
   gate and release replay. The committed upstream tree has no importer of either,
   and neither source declares a theorem or lemma.
4. **`P0EnvAudit` and `AspisR33ConstantWalk`: TOOLING.** Also excluded. Neither
   has an importer on the frozen upstream tree or declares a theorem/lemma.
   ConstantWalk's one raw line-start `theorem` prefix match is the docstring word
   `theorems`, not a declaration. Both execute host file I/O at elaboration time
   using hard-coded `/home/dombarker/...` paths: specifically `run_cmd` in
   P0EnvAudit and `#eval show CommandElabM Unit` in ConstantWalk. P0EnvAudit writes
   `p0/env/r33-import-graph.tsv`; ConstantWalk reads `lean-src/headline-iii.txt`
   and writes `p0/env/r33-final-model-measure.tsv`. Their retained permission-denied
   failures are tooling evidence, not proof failures, and were not rerun or granted
   broader write access. The [tooling source/import check](rebuild-x20/round7/tooling-dispositions.json)
   covers 33,100 committed Lean files on upstream and gives
   exact source hashes and line numbers.

### New environment files

All three deliberately select the same packaged joint X20 program universe.
Only the exact-key round-6 object root and the round-7 delta root precede the
accepted X20/Aeneas/Mathlib roots; no scratch candidates, old proof-lane overlays
or unfiltered x6 object root is present. Every replay source and path root is
symlink-free, and successful context objects plus their resolved dependency hashes
were checked. Shared lead path files were not modified.

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_verifier_bind.txt`

SHA-256: `0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298`. Content (one line, final newline included in hash):

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_pool_bind.txt`

SHA-256: `0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298`. Content (one line, final newline included in hash):

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_joint.txt`

SHA-256: `0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298`. Content (one line, final newline included in hash):

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

### Resources, scope and handoff

The 80 new capped attempts comprise 69 source compiles and
11 inspectors. Each receipt records target, exact argv,
source revision/hash, explicit LEAN_PATH, exit, wall, peak RSS, swap, HOLD check,
cap/admission/events and complete axiom output. Every new attempt exits zero.
Maximum RSS: 4,870,212 KiB; swaps/OOM events are zero and
scopes do not overlap. One 8 GiB scope at a time, MemoryHigh 6 GiB,
MemorySwapMax 0; no memory-killed or unchanged full regression was rerun.
Pinned emission hashes still match all four brief hashes. Final lane footprint:
`1.9G	/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20`. See [validation](rebuild-x20/round7/validation.json),
[resources](rebuild-x20/round7/resource-metrics.json),
[final host checks](rebuild-x20/round7/final-state.json), and
[round-7 evidence index](rebuild-x20/round7/README.md).

No theorem or hypothesis is introduced, changed or discharged. Contract hypotheses
and the recorded emitted-external trust boundary remain. Approval is the frozen
packaging/replay/axiom-provenance gate only; source-to-model and release security
obligations remain open. HOLD was neither touched nor removed. Nothing was written
to future-version; the contract rename stays branch-local pending the other lead's
cutover merge. Next deliverable: that cutover merge against this exact frozen
revision and environment manifest.

Status: target not yet established.


## Round 8 (pre-cutover delta)

Merged `origin/future-version` `c59beb7ed49da683c0076284f5e24c86b86cd8f4`; final frozen source revision:
`36f009c62896bc2ed69b4600939cc209d921e4d3`. The Lean delta from `ac47293cd0f` is exactly the five modules below; no other Lean source changed.

| Module | Exit | Wall | Peak RSS (KiB) | Axiom comparison |
|---|---:|---:|---:|---|
| `AspisRR28AdversaryBudget` | 0 | 0:02.34 | 4,392,248 | 5 exact matches |
| `AspisRR28MemoPaidMass` | 0 | 0:03.97 | 4,422,040 | 3 exact matches |
| `AspisRR28SemanticPaid` | 0 | 0:02.27 | 4,392,676 | 6 exact matches |
| `AspisRR28ResidualJoin` | 0 | 0:02.17 | 4,387,860 | 1 exact match |
| `AspisRR28VerifierPrefixMass` | 0 | 0:02.11 | 4,393,300 | 4 exact matches |

All 19 `#print axioms` sets exactly match the successful, source-hash-matched
RR28 landing attempts (`RR28-budget-2`, `RR28-memo-3`, `RR28-semantic-3`,
`RR28-residual-1`, `RR28-verifier-3`); only `propext`, `Classical.choice`,
and `Quot.sound` occur. Failed historical landing attempts are not baselines.
The complete statements and hypotheses remain those in
[RR28 statements](RR-LEAN-ROUND28-STATEMENTS.md); no theorem or hypothesis changed.

Replayed only these five committed-tree modules, in dependency order, one
8 GiB scope at a time (MemoryHigh 6 GiB, MemorySwapMax 0; all swaps/OOM events zero).
Each compile used Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`, checked HOLD
absent immediately before launch, and used the round-8 output overlay followed by
the approved `W/p0/rebuild-x20/lean_path_joint.txt` environment. The three approved
path files remain byte-identical to round 7; sources and all path roots are
symlink-free. Existing dependency object hashes and pinned emission hashes match.
Unchanged round-7 evidence is reused; no full manifest replay ran. Exact commands,
source hashes/revision, paths, resources and stdout are in the
[receipts](rebuild-x20/round8/replay-receipts.json.gz),
[plan](rebuild-x20/round8/plan.json), and
[validation](rebuild-x20/round8/validation.json).

**GATE: APPROVED at 36f009c62896bc2ed69b4600939cc209d921e4d3**

Approval covers this pre-cutover packaging/replay/axiom-provenance delta.
The source-to-model and release-security obligations remain open. HOLD and
future-version were not modified. Next deliverable: the other lead's cutover merge
using this frozen revision and the recorded round-8 overlay.

Status: target not yet established.


## Round 9 (final environment files)

Snapshot of `origin/future-version`: `d2764e265410cd15faadea96b021a9f394174635`. Merged it before compiling; branch source revision `0876741eb7d8b17575ae96fcc7d3003ca88a1f46`. No Lean source delta was introduced by this merge: the branch retains the approved contract rename. The final files prepend `W/p0/rebuild-x20/round8/out` to the byte-identical approved round-7 path (SHA-256 `0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298`). No other output root is added. All roots, their ancestors and recursive contents were checked for symlinks; none were found. Original approved path files and HOLD were retained.

The merge message was amended after the smoke to add the required record suffix: final merge `4caacad860b56e28a5dfe2ee986bbf8d41ae992f` has the same source tree `ba7a6be1fd2320a091a391babc9b3ee0d5447a95` as the original receipt revision above. Receipts retain the revision recorded at execution.

### Exact final files

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_verifier_bind.txt`

SHA-256: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2` (one line, final newline included).

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_pool_bind.txt`

SHA-256: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2` (one line, final newline included).

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

`/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_joint.txt`

SHA-256: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2` (one line, final newline included).

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

### Landed-source coverage and explicit exceptions

The exhaustive [coverage audit](rebuild-x20/round9/coverage.json.gz) inventories all 1,492 upstream `lean/refine` files, including bind/contracts and tooling. Module names use the approved manifest mapping (in particular, `bind/` is a source layout directory, not a module prefix). For each module the audit resolves the **first** `.olean` on the final path, hashes it, and compares its retained successful replay provenance with the upstream source SHA-256. This checks recorded compile provenance; it does not extract a source hash from an `.olean` header. 1,485 match. All five RR28 modules resolve to round-8 objects with matching landed source and object hashes.

The following six modules have **no `.olean` on the final path**:

- `AspisDigGuard`
- `AspisSemanticPublicEquation`
- `AspisSemanticPublicFinding`
- `P0EnvAudit`
- `BindImpactAudit`
- `AspisR33ConstantWalk`

`AspisDigGuard`, `AspisSemanticPublicEquation`, and `AspisSemanticPublicFinding` retain the round-7 historical pre-binding dispositions and separate unbound contexts; their objects must not be added as a general bound overlay. `P0EnvAudit`, `BindImpactAudit`, and `AspisR33ConstantWalk` retain the round-7 excluded-tooling dispositions. The other excluded tooling module, `AspisRefineEnv`, has a matching object. No excluded diagnostic writer was rerun.

One further landed file has **no source-hash-matched object on the final path**: `contracts.CoreArraySliceOps_sliceArrayEq`. Upstream source SHA-256 is `5bfdb2099f893a989372e82aa5a3e44f8a0db54f8a07c7e851b42db91a9674af`; the first resolved object is `/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out/contracts/CoreArraySliceOps_sliceArrayEq.olean`, SHA-256 `1682a0809edcadeb240bf5f033f45c0456db46de3c7ae7828266fdd6ce9d11bd`. Its approved committed-branch source SHA-256 is `1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56`. Upstream still uses the pre-cutover unqualified `Slice.Insts.CoreCmpPartialEqArray.eq`; the approved branch source uses `AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq`. This is the existing branch-local contract rename, not a newly accepted source mismatch. The other lead's cutover must land that rename. Consequently these files fix RR28 resolution and pass the requested smoke, but **do not establish literal all-landed source-matched coverage of the current upstream tree**.

### Smoke and axiom evidence

Each final file was tested in its own nonoverlapping `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180` scope with Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`. The smoke imports exactly `AspisRR28ResidualJoin`, `AspisStage2TransportOCALib`, `AspisHonestAcceptedRun`, `AspisSemBEvaluate`, `AspisPoolWholeProcessStep`, and `AspisRRObligationS3Fixed`, then prints `AspisRefine.Stage2.rust_failure_bound_oca_lib`; it introduces no declaration or proof. Source, exact argv, revision, explicit LEAN_PATH, admission, cap, cgroup peak/events, wall/RSS/swap and complete stdout are in [all four receipts](rebuild-x20/round9/smoke-receipts.json.gz) and [validation](rebuild-x20/round9/validation.json).

| Final file | Exit | Wall | Peak RSS (KiB) | Swap | Axioms |
|---|---:|---:|---:|---:|---|
| `lean_path_verifier_bind.txt` | 0 | 0:02.66 | 4,666,608 | 0 | exact record match |
| `lean_path_pool_bind.txt` | 0 | 0:02.46 | 4,666,244 | 0 | exact record match |
| `lean_path_joint.txt` | 0 | 0:02.50 | 4,667,104 | 0 | exact record match |

MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0; all OOM/memory events zero. The first verifier smoke also exited 0 (wall 0:02.48, peak RSS 4666780 KiB, swap 0); its controller comparison failed because the new print omitted universe annotations. That observation is retained. The inspector source was corrected with `set_option pp.universes true` and a new attempt; no proof/object/environment change or unchanged full replay occurred. All three corrected prints match the retained successful, hash-matched round-6 `AspisStage2TransportOCALib` record, including every external constant and its universe annotations. Existing round-6/7 external trust-map dispositions are reused; no new axiom or contract hypothesis is accepted. Full theorem statement and hypotheses remain at `lean/refine/AspisStage2TransportOCALib.lean:49`, with the successful recorded stdout copied in [baseline](rebuild-x20/round9/oca-baseline.json).

HOLD SHA-256 `dddca02f3fe04be089107c67517b30c69d07c895a03e352aed7d5cd643b7eb5d` was checked before every attempt and after completion; it remains in place. Only the lead's authorized smoke scopes ran under it. No future-version ref, Rust, emitted Lean, installed library, model, theorem or hypothesis was changed. Round-7/8 replay evidence is reused, with these new path and smoke checks only. Remaining cutover prerequisites are the recorded historical/tooling dispositions and the branch-local contract rename; the next deliverable is the other lead's cutover using these exact final files.

Status: target not yet established.


## Round 10 (first-resolution check)

**PASS for the requested final-path source-provenance coverage check, with the seven recorded exceptions.** Refreshed `origin/future-version` is `d2764e265410cd15faadea96b021a9f394174635`; local source/record base is `52096828209c1cf5d73ce3dd3e6ab0afba75ca18`. This is a filesystem/hash check only: no Lean compile, elaboration, smoke, axiom inspection, or manifest replay ran. No host file was written. No future-version branch or HOLD was changed.

### Exact diff against the gate files

All three gate files hash to `0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298`; all three final files hash to `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. An exact byte comparison establishes, for each file, `final = (W/p0/rebuild-x20/round8/out + ":") + gate`. This only adds the round-8 output root at the front; no other root, order, byte, or final newline differs. The full literal unified diff for each of the three host file pairs follows and is retained separately in [paths.diff](rebuild-x20/round10/paths.diff).

```diff
--- /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_verifier_bind.txt
+++ /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_verifier_bind.txt
@@ -1 +1 @@
-/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
+/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
--- /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_pool_bind.txt
+++ /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_pool_bind.txt
@@ -1 +1 @@
-/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
+/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
--- /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/lean_path_joint.txt
+++ /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/lean_path_joint.txt
@@ -1 +1 @@
-/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
+/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

### First-resolution coverage

[The checker](rebuild-x20/round10/check.py) independently enumerated every committed `.lean` file under `lean/refine` with `git ls-tree`, and hashed its committed bytes with `git show`. The approved module mapping strips the `bind/` layout prefix and maps `r33-436/AspisR33ConstantWalk.lean` to `AspisR33ConstantWalk`. It walked every final LEAN_PATH root in order for each module and recorded every existing `.olean`, not just the first. The three final paths are byte-identical, so the exhaustive object walk applies independently to all three.

For each object, the checker hashed its bytes and matched `(module, object SHA-256)` to retained replay provenance and a successful compile receipt. The trace includes `round5/results.json`, `round5/delta/results.json`, `round5/flat-types/results.json`, and round-6/7/8 results; reused objects retain their earlier successful compile attempt. Every resolved object has a receipt with exit 0 and a unique recorded source hash equal to the expected committed hash. The retained compile-source bytes were also rehashed against the receipt's source hash. This is a receipt-based source-provenance check; no source hash was inferred from the `.olean` header. [Full coverage evidence](rebuild-x20/round10/coverage.json) records every source, expected hash, root index, object hash, receipt attempt/command, receipt digest, reuse record, and source comparison.

| Check | Count per final path |
|---|---:|
| Landed refine modules inventoried | 1,492 |
| Non-exception modules | 1,485 |
| Non-exception FIRST objects source-matched | 1,485 |
| Recorded tooling exclusions | 4 |
| Recorded unbound-context exceptions | 3 |
| All FIRST objects source-matched, including excluded AspisRefineEnv | 1,486 |
| No object, all within recorded exceptions | 6 |
| FIRST source-hash mismatches | 0 |
| Objects without successful compile-receipt provenance | 0 |
| Modules with any later object on the final path | 0 |
| Shadowed stale modules / objects | 0 / 0 |

The first objects are 5 in `round8/out`, 69 in `round7/bound/out`, and 1,412 in `round6/bound/out`. The remaining ten final path roots contain no objects for these landed module names. Thus there are 1,486 total resolved copies, each source-matched and receipt-backed, and no later duplicate copies at all for this inventory.

The four tooling exceptions remain `AspisR33ConstantWalk`, `AspisRefineEnv`, `BindImpactAudit`, and `P0EnvAudit`. Only `AspisRefineEnv` has an object on these paths; it source-matches but remains excluded tooling. The three unbound-context exceptions remain `AspisDigGuard`, `AspisSemanticPublicEquation`, and `AspisSemanticPublicFinding`; all three have no object on the final paths. No unbound context was added to a bound overlay.

For `contracts.CoreArraySliceOps_sliceArrayEq`, the explicit cutover expectation is the renamed candidate SHA-256 `1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56`, independently checked against this branch's committed source. Its FIRST object is `W/p0/rebuild-x20/round6/bound/out/contracts/CoreArraySliceOps_sliceArrayEq.olean`, object SHA-256 `1682a0809edcadeb240bf5f033f45c0456db46de3c7ae7828266fdd6ce9d11bd`; its successful receipt records the renamed source hash, so it passes. Upstream still has `5bfdb2099f893a989372e82aa5a3e44f8a0db54f8a07c7e851b42db91a9674af`; the cutover must land the approved rename. No other expected source hash was substituted.

### Full shadow list

**Empty: zero modules, zero stale later objects.** Every landed module's entire ordered root search is included in the coverage evidence, including the seven exceptions. This statement is limited to landed `lean/refine` module names on the three final paths; it is not an inventory of unrelated support modules or roots outside those paths.

### Validation and handoff

The final compile-free checker exited 0 at `2026-11-17T05:04:43.969584+00:00`; wall time was 17.700 seconds locally, including committed-source enumeration/hashing and SSH, with 0.973 seconds for the host checks. Peak RSS/swap were not instrumented for these small filesystem checks; no compile resource or axiom result is newly claimed. Prior round-7/8 replay and round-9 smoke/axiom evidence is reused unchanged. The initial checker preflight corrected the historical tooling source-layout mapping and added the round-5 delta receipt trace; neither exposed a source/object mismatch. A receipt-loader list/dictionary format error was corrected before the final exit-0 check.

HOLD was read before and after the final host check: SHA-256 `dddca02f3fe04be089107c67517b30c69d07c895a03e352aed7d5cd643b7eb5d`, unchanged and retained. No theorem, hypothesis, Rust, emitted Lean, model, library, or host path file was edited. No assumptions were added or discharged. This closes the requested path-diff and FIRST-resolution provenance checks under the named exceptions and renamed-contract cutover expectation. The other lead's cutover, including that rename and the recorded exception dispositions, remains the next deliverable; source-to-model and release-security obligations remain open.

Status: target not yet established.


## Round 11 (unbound path)

PASS for the separate, historical unbound environment. This is an environment/provenance repair and focused replay, not a new refinement or security result. No Rust, emitted Lean, library, model, theorem statement, or hypothesis changed. No assumptions were added or discharged.

Merged `origin/future-version` at `df4ac4ce2bfd65c5d43457e42eec960cb408fdf6` (including cutover `e5c6d4de07d`) first; source revision for all checks and recompiles: `2741f9b25b2515460daf4297bc3c8e9a1760645c`. HOLD was absent immediately before each compile admission. The ordinary host admission mechanism was used; the three scopes never overlapped.

### Hard links and exact path

`W=/home/dombarker/project-offloads/future-version-20261111`. Created `W/p0/rebuild-x20/final/unbound-out` with 1,634 hard-linked files: 1,429 entries previously reached through symlinks, and 205 other regular files. All targets passed the same-filesystem preflight before linking. Every destination is a regular file with target-equal device, inode, size, and SHA-256; the complete per-file inventory is in [preflight.json](rebuild-x20/round11/preflight.json). The original `round5/unbound/out` names, symlink texts, target inodes, sizes and hashes were checked unchanged, including after the recompiles. Nothing was moved, deleted, copied into an object tree, or unlinked. Recompile output went to separate `round11/out`, outside the published path.

All four round-5 unbound path files were byte-identical, SHA-256 `1b01752ec4b282649955d6475548f132d3cc182a026ed27c0366188dbfdb1453`. The final path replaces exactly one occurrence of `round5/unbound/out` with `final/unbound-out`; all other bytes, root order, and newline are unchanged. Final file: `W/p0/rebuild-x20/final/lean_path_unbound.txt`, SHA-256 `3b092fc908938e232a7e3ec50ce8e67a57eed3de8c1ff8ea47bede0b3f22eb8c`. Its literal content (also [standalone](rebuild-x20/round11/lean_path_unbound.txt)) is:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/final/unbound-out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

Every existing root, descendant entry and root ancestor was checked for symlinks: zero across 12 path entries and 124,972 descendant entries. The unchanged `Cli/.lake/build/lib/lean` root does not exist and has no symlink ancestor; it contributes zero objects. The first preflight stopped at an overly strict directory-existence assertion after creating the links; the checker was corrected to preserve and explicitly record the absent entry, then resumed with inode/hash checks of existing links. Local landing-record schema parsing was also corrected before any compile launch. These were checker issues, not compile failures; no compile was repeated.

### FIRST-RESOLUTION

Source hashes below come from committed bytes at `2741f9b25b2515460daf4297bc3c8e9a1760645c`; no hash is inferred from an olean header. Each first object was matched by object SHA-256 to its successful round-5 unbound compile receipt, whose retained source bytes were independently hashed. All ordered roots were searched. Each module has exactly one object, at root 0 in `final/unbound-out`; there are no later duplicate objects, unknown-provenance objects, or shadowed stale copies. Complete original receipt/provenance is retained in preflight.json.

| Module | Committed source SHA-256 |
|---|---|
| `AspisDigGuard` | `eb2440fa860c7168afb3fa04fc69a33737f1bf2bfcd0614d1e8c42622a937369` |
| `AspisSemanticPublicFinding` | `838d1b2c72a6bf2de0d5783d06aac1bc486a54139343b1a10aca9d4413937339` |
| `AspisSemanticPublicEquation` | `8c7926b8d8539c650909970a2f55d4f5154d2080c32f1e2cdec1368ab9757fc4` |

### Focused replay and landing axiom comparison

[replay.json](rebuild-x20/round11/replay.json) retains the exact target, command, source revision/hash, explicit LEAN_PATH, HOLD check, admission, scope limits/events, wall/RSS/swap, exit, full stdout/stderr, and per-declaration landing record pointer/hash/attempt. [prepare.py](rebuild-x20/round11/prepare.py) and [replay.py](rebuild-x20/round11/replay.py) are the check and replay procedures; [complete.json](rebuild-x20/round11/complete.json) confirms the postcompile original/published inode and hash check.

Every compile used `FV_CAP_G=8 bash W/fv_slot.sh <fresh-attempt> 600` with Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false -R W/p0/rebuild-x20/round11/src -o W/p0/rebuild-x20/round11/out/<module>.olean <committed-source>`. LEAN_PATH was exactly the final unbound file content, without an added overlay. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Each attempt was admitted; all memory events were zero. No package replay or unrelated suite ran.

| Target | Exit | Wall | Peak RSS KiB | Swap | Axiom sets |
|---|---:|---:|---:|---:|---:|
| `AspisDigGuard` | 0 | 0:02.39 | 4384560 | 0 | 5 equal |
| `AspisSemanticPublicFinding` | 0 | 0:01.82 | 3421028 | 0 | 4 equal |
| `AspisSemanticPublicEquation` | 0 | 0:08.02 | 3946704 | 0 | 4 equal |

All 13 printed sets equal the source-hash-matched original landing records (DIG round 13, P2-SEM initial/round 2). Every set is exactly `{propext, Classical.choice, Quot.sound}`; no emitted external axiom occurs, so no new external trust-row disposition is needed. The old round-5 successful objects and landing records are reused as provenance/comparison baselines, while these three compiles and prints are new. Existing linter warnings are retained in stdout.

### Statements, hypotheses and limits

The complete unchanged statements, definitions and proofs are retained as committed-byte source snapshots beside this record. The following inventory points to their original source lines; all 13 were printed and compared. No new theorem was introduced.

- [AspisDigGuard complete source](rebuild-x20/round11/AspisDigGuard.lean.txt): `msgsOf_schedule_shape` (line 16), `transcript_schedule` (line 30), `transcript_not_fields_of_public_oversized` (line 48), `transcript_not_guard_of_public_oversized` (line 65), `oversized_public_domain_nonempty` (line 76).
- [AspisSemanticPublicFinding complete source](rebuild-x20/round11/AspisSemanticPublicFinding.lean.txt): `public_oversized_rejected` (line 11), `public_binding_suffix_rejected` (line 22), `canonical_public_binding_mismatch` (line 32), `public_binding_mismatch_satisfiable` (line 43).
- [AspisSemanticPublicEquation complete source](rebuild-x20/round11/AspisSemanticPublicEquation.lean.txt): `public_transfer_model_bytes` (line 25), `public_withdrawal_model_bytes` (line 88), `transferByteList_length` (line 135), `withdrawalByteList_length` (line 140).

DigGuard is a model transcript/guard result: its decoder, extractor, public frame, bytes, parsed state and state function are arbitrary parameters; the schedule-shape index premise is `i < 33`. Its rejection results assume `1455 < pub.pubBytes.length`; the existential domain witness has no hypothesis. These are the explicit size/index domains of the original finding, not new caller refinements.

PublicFinding is a model parser/domain finding. `public_oversized_rejected` assumes payload length greater than 1455. `public_binding_suffix_rejected` assumes suffix length at least 65. `canonical_public_binding_mismatch` additionally assumes canonical shape of the model public wire; its satisfiability theorem supplies a concrete canonical witness with no hypothesis. These retain the original parser/domain obstruction; they do not identify the binding-corrected public carrier.

PublicEquation is the existing local emitted serializer-to-model-byte equation, including all binding bytes, for transfer and withdrawal. It assumes `hc` (canonical M31 values at the listed public fields) and `ht : CanonTransitionBytes t` (canonical transition bytes). The two byte-list length helpers have only their public/transition parameters. These explicit input-domain premises justify the canonical byte equations, remain undischarged for callers, and make no parsePublic or whole-verifier claim. The full field lists and definitions are in the unchanged source snapshot and original landing records. No PlatformWord64 or external contract hypothesis was added.

The separate path is only for the three historical unbound-context modules. It must not be prepended to the bound environment or used to import their pre-binding carriers into ordinary soundness lanes. Next deliverable: the other lead lands the narrowly scoped fourth path file, SHA256SUMS entry, and appended CUTOVER-X20 section from the prepared records branch. The source-to-model and release-security obligations remain open.

Status: target not yet established.
