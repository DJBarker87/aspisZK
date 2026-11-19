Consumer: the **Closed hypotheses of BORROW-FIX's relative deposit witness**, defined in `AspisDepositClosedGoals12.lean` and consumed by `load_relative13`. This round supplies computation results and domain corrections for that consumer. The environment part remains with BORROW-FIX.

| Target | Status | Evidence |
|---|---|---|
| `PermutationGoal12` | Proved; accepted round 1 reused | Round-1 receipts |
| `HashFieldsGoal12` | Proved conditionally on **ADOPTED** `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`, owner decision 18 November item 11 | Round-2 receipts; `adopted_hash_targets3` |
| `NoteCommitmentGoal12` | Proved conditionally on the same **ADOPTED** iterator proposition | Round-2 receipts; `adopted_hash_targets3` |
| `TreeParentGoal12` | Proved; accepted round 2 reused | `tree_parent_success` |
| `SingleOutputGoal12` | Proved; accepted round 2 reused | `single_output_success` |
| `DepositLaneGoal12` | Proved; accepted round 2 reused | `deposit_lane_success` |
| `EmptyRootsGoal12` | Proved; accepted round 2 reused | `empty_roots_success` |
| `DigestEncodingGoal12` | Proved; accepted round 2 reused | `digest_encoding_success` |
| `RootAppendBytesGoal12` | Proved; accepted round 2 reused | `root_append_bytes_success` |
| `RootLocationGoal12` | Proved; accepted round 2 reused | `root_location_success` |
| `TreeAppendGoal12` | False: canonical input at index `524287`, with the incoherent table below | `unrestricted_tree_append_false3` |
| `PrepareAppendGoal12` | Proved; unchanged goal, no extra row or table premise | `prepare_append3` |
| `LaneEncodingGoal12` | False under adopted `poolSliceArrayNe`, on the same input and master `[1,0,...,0]` | `unrestricted_lane_encoding_false3` |
| `EntryLaneCodecGoal12` | Proved conditionally on `poolSliceArrayNe`; unchanged goal | `entry_lane_codec3` |
| `MasterCodecGoal12` | Proved conditionally on `poolSliceArrayNe`; unchanged goal | `master_codec3` |
| `RequestCodecGoal12` | False under its adopted comparison row: amount `1073741824`; accepted round-2 counterexample reused | `request_goal_false2` |
| `PageImageDecodesGoal13` | Proved conditionally on `poolSliceArrayNe`, `poolDeposit10`, and `poolPubkeyEq`; unchanged goal | `page_image_decodes3` |
| `RequestCodecGoal14` | Proved conditionally on `poolSliceArrayNe`, on `0 < amount < 2^30` | `request_codec14` |

The full target definitions and every new theorem's declared type and source location appear in [STATEMENTS.md](POOL-HASH-ROUND3-20261118-evidence/STATEMENTS.md). [COMPILES.json](POOL-HASH-ROUND3-20261118-evidence/COMPILES.json) records the source digest, revision, attempt, exit, wall time, peak RSS, swap, cap, ordered `LEAN_PATH`, path-list digest, and printed axioms. [AXIOMS.md](POOL-HASH-ROUND3-20261118-evidence/AXIOMS.md) selects the final target audits. The accepted [round-1 receipts](POOL-HASH-ROUND1-20261118-evidence/COMPILES.json) and [round-2 receipts](POOL-HASH-ROUND2-20261118-evidence/COMPILES.json) are reused.

## Append reconstruction and validation

The missing join was equality between reconstruction starting at the carry's stopping level and validation's reconstruction starting at level zero. Round 2's carry invariant retained canonical frontier/carry values and a level bound. Its reconstruction invariant retained canonicality and termination. Neither invariant retained the reset prefix, untouched suffix, stopping-bit facts, or a relation between adjacent empty roots.

`CarryShape3` records the reset prefix and preserved suffix together with the low one bits of the old index. `carry_shape_loop3` proves this invariant by a decreasing level measure. `trailing_increment3` supplies the next index's low zero bits, stopping one bit, and unchanged higher bits. These establish the next frontier shape, including the full-tree endpoint, without reducing a level loop.

An explicit sufficient relation for the uniform reconstruction join is the new predicate:

```lean
def EmptyChain3 (empty : EmptyRoots12) : Prop :=
  ∀ i : Fin 20, aspis_statement.pool_v1.format.pool_v1_tree_parent
    (emptyAt3 empty i.val) (emptyAt3 empty i.val) =
      .ok (emptyAt3 empty (i.val+1))
```

`reconstruction_prefix3` composes named loop-body steps across the low zero prefix. `reconstruction_join3` then equates the two emitted wrappers. `append_coherent3` proves the new `TreeAppendCoherentGoal3`, preserving all original canonicality, shape, index, metadata and validation conclusions with this additional, explicit input premise. The full-tree branch validates directly and does not use the recurrence premise.

`append_shape3` proves successful computation, index/append metadata, canonical outputs, and the next frontier shape on the whole original canonical domain without `EmptyChain3`. For positive nonfull results, `append_validation_cases3` proves that level-zero reconstruction succeeds and validation returns success exactly in the equal-root branch, and `RootMismatch` in the unequal-root branch. `validate_full3` covers the full endpoint. Thus the additional recurrence premise is a uniform sufficient condition for the validation conclusion; the other append conclusions already hold on the original domain.

## The unrestricted input

The compiled-cell counterexample uses `n = 524287 = 2^19 - 1`, zero old root, and zero leaf. Let `h₀` be the zero digest and let each `hᵢ₊₁` be the checked result of the emitted tree-parent on `(hᵢ,hᵢ)`. Its frontier and empty array are:

```text
frontier = [h₀, h₁, ..., h₁₈, 0]
empty    = [h₀, h₁, ..., h₁₈, 0, 0]
```

All entries are canonical, and `FrontierShape12 n frontier empty` holds. The carry stops at level 19 with `h₁₉`; the next index is `524288` and the next frontier is `[h₀,...,h₁₉]`. Append reconstructs from level 19 and returns `parent(h₁₉,0)`. Validation reconstructs from zero and obtains `h₂₀`. Their first words are respectively `270331837` and `19381883`, so the actual validator returns `RootMismatch`.

`bad_carry_trace3`, `bad_append_root_loop3` and `bad_validation_root_loop3` use symbolic finite-prefix lemmas and named parent cells. No tree loop is normalized into twenty concrete iterations. `bad_append3` fixes the actual successful append output; `bad_validation3` fixes its actual rejection. `unrestricted_tree_append_false3` closes the counterexample with all cell premises discharged. It proves `¬TreeAppendGoal12` with only P, C and Q.

For the lane target use the same input with master bytes `[1,0,...,0]`, lane ID zero and bump zero. The tree encoder propagates `RootMismatch`; the lane encoder returns `Tree RootMismatch`. `unrestricted_lane_encoding_false3` proves `poolSliceArrayNe → ¬LaneEncodingGoal12`, with every computational cell premise discharged. The new `LaneEncodingCoherentGoal3` explicitly adds `EmptyChain3 empty` and is proved by `lane_encoding_coherent3` under the original comparison row.

## The fixed table and prepare

The X21 emission stores the base empty roots as literal data; its pair helper reads base entries 1 through 20 and appends a literal final digest. Bounded source-data observations connect these entries to the certified chain. The pair helper's binds are discharged through named read lemmas, and its list is assembled through `root_prefix_extend3`.

`root_constructs3` proves each recurrence result by induction; `table_constructs3` proves the accumulating table construction by induction. Each successor consumes its named checked parent cell. The generator's [manifest](POOL-HASH-ROUND3-20261118-evidence/CHAIN-MANIFEST.json) identifies all 21 chain cells and the separate exceptional mixed-input cell. It divides arithmetic into bounded matrix, external-linear, internal-linear, sbox, and flow modules. Flow theorems compose named round/body/phase cells into each actual tree-parent equation. The generator validates the exact emission digest before producing a manifest.

`fixed_table_constructed3` supplies the actual emitted pair table, its successful inductive construction, canonicality, and `EmptyChain3`. `fixed_pair_empty_chain3` packages its source/table facts. `prepare_append3` proves the unchanged prepare target. The exact `PrepareAppendGoal12` then uses this emitted table, the coherent append theorem, and the emitted lane encoder. Its final theorem has no additional row, table, totality, successful-append, or validation hypothesis.

These are facts about the emitted computation and its fixed table. Mathematical identification with Poseidon2, collision resistance, and the separate known-answer comparison remain outside this round.

## Codecs and rows

| Result | Adopted predicates used | Return clause beyond the statement's predicates |
|---|---|---|
| Corrected coherent lane encoding and decoding | `poolSliceArrayNe` | None |
| `EntryLaneCodecGoal12` | `poolSliceArrayNe` | None |
| `MasterCodecGoal12` | `poolSliceArrayNe` | None |
| `PageImageDecodesGoal13` | `poolSliceArrayNe`, `poolDeposit10`, `poolPubkeyEq` | None; the Pubkey-constructor and two digest-encoder observations are already in the goal |
| `RequestCodecGoal14` | `poolSliceArrayNe` | None |

The adopted `poolSliceArrayNe`, `poolPubkeyEq` and `poolResultOk` are already total. `poolIsOkAnd` and `poolDeposit10` are total relative to the caller's closure or Default instance. `poolAsRef10` remains conditional on `to_bytes` returning; the new codec results do not use that predicate. No adoption of a further return clause is inferred from owner decision 18 November item 11.

Entry uses the actually computed first append and writes its returned root/frontier into the lane image. Master encoding and decoding use symbolic identity, policy, sequence, and padding lemmas. Page decoding follows the header and two encoded roots; its retained-root result is for sequence one in the specified two-entry page. The request theorem states the corrected new proposition, leaving the old proposition unchanged. The complementary rejection on amount zero or at least `2^30` is reused from round 2.

All newly added input assumptions are either the statements' original bounds, canonicality and byte-binding premises, their exact adopted rows, the observations explicitly named by the page goal, or the new corrected append/lane propositions' explicit recurrence premise. Generic induction, frame and scalar lemmas have their full hypotheses in the statement index; the final fixed-table consumer discharges their computational cell premises. No platform-width premise is added: the Usize reasoning is width-generic.

## Axioms and scope

P, C and Q mean `propext`, `Classical.choice` and `Quot.sound`. The tree computations, table, prepare, and arithmetic cells use only these standard axioms. The row-relative codecs additionally print the pinned emission externals listed below.

| Printed external | Trust row |
|---|---|
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps, HM-D |
| `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | SdkTypeModels |
| `core.option.Option.unwrap_or_default`, `core.result.Result.and_then`, `core.result.Result.is_err` | CoreOptionResultCombinators; the `poolDeposit10` contract |
| `core.slice.Slice.chunks`, `core.slice.iter.Chunks`, `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` in the reused hash and note results | CoreSliceIteratorModel, HM-B; **ADOPTED** `poolChunksM31_12` |

A printed `AspisX2.` qualification follows the declaration's program namespace; the trust-row assignment in the table applies to that spelling as well. The trust-row map is the Pool externals map at research `3dbb6b35d88`. The full printed names for every theorem are retained in the receipts. These are local emitted-source success, byte-image roundtrip, arithmetic and rejection theorems. They do not discharge the environment assumptions of the deposit witness or establish the complete source-to-model security result.

Out of scope: the deposit witness's environment part (BORROW-FIX); `MintParserRowGoal12`, `TokenParserRowGoal12`, and `PageCodecRowGoal12`; identification of the emitted hash with a mathematical Poseidon2; collision resistance; the later separate known-answer comparison.

## Consumer handoff

The original universal append/lane prerequisites and the original request domain need explicit replacement at the consumer. Callers using arbitrary empty arrays must supply the corrected propositions' recurrence premise; prepare discharges it for the emitted fixed table. The request caller must use `RequestCodecGoal14`. The original propositions remain unchanged.

## Validation and resources

Environment: X21, pin `25693841f3e`. Pool emission digests are Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The lane has its own fresh `objs-x21` overlay, followed by the BORROW-FIX overlay read-only and the ordered reference roots in [LEAN-PATH.txt](POOL-HASH-ROUND3-20261118-evidence/LEAN-PATH.txt). Sources and objects of the pinned emission and model libraries remain read-only.

Each compile uses an eight-GiB capped slot, six-GiB MemoryHigh, and zero swap allowance. Only one lane scope runs at a time. Focused generic lemmas preceded the affected generated chunks and their parent bridge. The full frozen manifest reuses the clean focused packets and compiles the remaining packets once. Its immediate consumer is `checked_chain_cells3`, followed by `fixed_table_constructed3` and `prepare_append3`. Generator validation, exceptional packet checks, cap confirmation, and aggregate reservation admission preceded the full build.

The earlier broad linear attempt `PHASH3-linear-cell-05` exited 1 after 13.72 seconds at 6,315,764 KiB RSS. Its replacement, `PHASH3-linear-cell-10`, uses bounded symbolic scalar/matrix cells and exits 0 after 7.05 seconds at 4,673,792 KiB RSS. `PHASH3-mat-exact-03` was stopped after 46.49 seconds at 5,151,032 KiB RSS; removing pure lifts before the symbolic proof produced `PHASH3-mat-exact-04`, which exits 0 after 3.17 seconds at 4,644,492 KiB RSS. The generated arithmetic representation also changed from redundant modular words to canonical literals after heartbeat failures. The data source changed, so its constant-read dependency was checked again. No memory cap was raised.

The frozen 135-module certificate manifest is complete: the 15 focused/shared modules were reused and the remaining 120 modules each passed their first full-build attempt. The bridge and final targets then passed in separate slots. Every one of the 206 new Lean sources has a clean, source-hash-matching exit-zero receipt; all 5,237 new theorem declarations have printed axioms in those receipts. The final combined audit is `PHASH3-closed-audit-01`: exit 0, wall 1.48 seconds, peak RSS 4,726,656 KiB, swap zero, with the stated eight-GiB cap. Its source digest and exact revision are in the compile ledger. Generator manifest validation exits 0. The lane footprint was 536,928 KiB during the build, below its three-GB allocation. Accepted round-1 and round-2 compiles were reused. No unchanged full compile was replayed.

landing check exits 0.

Status: target not yet established.
