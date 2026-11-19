Consumer: Layer 2, through `deposit_layer2_plug11`; withdrawal's existing consumer is `withdraw_layer2_with_debit18`.
not decided — the next unjoined site is `pair_forest.prepare_terminal_marker_v1` → `plan_pair_forest_spend_layout_v1` → `validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page)`. The missing positive composition is `SamePageLayoutBoundary19` for this same loaded tuple, followed by `PrepareBoundary19`.

# Round 19 — retained checkpoint and common withdrawal load

19 November 2026. Status: target not yet established.

The retained checkpoint is joined to the same request, master, entry lane and stored-bump CREATE. The complete emitted **load** succeeds relative to named plain computation targets and explicitly enumerated primitive observations. An independent finite consistency proof covers exactly those load observations. This is a partial round: the remaining handler stages, whole `WithdrawAntecedent18`, and whole-handler observation check are unproved. No withdrawal Layer 1 clause or suspension lift is claimed.

[Short receipts](BORROW-FIX-ROUND19-20261118-evidence/COMPILES.json), [complete sources/statements and declaration locations](BORROW-FIX-ROUND19-20261118-evidence/STATEMENTS.md), [individual axiom mapping](BORROW-FIX-ROUND19-20261118-evidence/AXIOMS.md), [ordered search path](BORROW-FIX-ROUND19-20261118-evidence/LEAN-PATH.txt).

The round-18 proposition and consumer plugs are reused with their exact accepted evidence in [round-18 COMPILES.json](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json): `BFIX18-withdraw-statement-01`, `BFIX18-withdraw-plug-01`, `BFIX18-consumer-01`, and `BFIX18-sequence-plug-02`. Their statement-level status is unchanged. Round 18 already supplies the deposit METAS correction and derived `WritePhysicalAdmission16` through `relative_whole_and_consistent17m`; that accepted result is reused, not recompiled or relabelled as a withdrawal witness.

The new relative result is [`relative_load_and_consistent19`](../lean/refine/AspisWithdrawRelativeLoad19.lean#L19). Its complete quantified statement is in STATEMENTS.md. It selects compatible key representations before Closed and Obs, then selects request/master/checkpoint/lane images, proves `ObsLoadConsistent19`, and returns the actual `load_terminal_inputs_v1` success implication for those SAME values. It does not conclude handler success.

## Tuple and checkpoint

`Accounts19` preserves the supplied 17 keys, data and lamport handles and rent epochs, with explicit selected-branch owners and flags. Roles remain exactly round 18: master 0, retained Pool checkpoint 1, lane 2, current page 3, marker 4, payer 5, System 6, registry 7, entry 8, verifier 9, proof 10, mint 11, vault 12, destination 13, authority 14, Token 15, verifier checkpoint 16. `Entry18` retains all 17 infos.

The request is a one-unit Withdrawal with asset one, anchor sequence one, canonical zero anchor/nullifier/change digests, the selected master/deployment/destination bindings, and selected profile/release/program bindings. Its image is the actual 320-byte request encoder output. HintSplitGoal18 selects the 324-byte wire by appending the four hint bytes. Its result is not an independently chosen request image.

`CheckpointValue19` has the same master and deployment binding, sequence one, the same request anchor root and a typed eight-element lane-sequence array of ones. Its 192-byte image is selected from the actual checkpoint encoder by CheckpointCodecGoal18. `checkpoint_request_bindings19` proves all four bindings and the lane capacities. `checkpoint_from_image19` proves the emitted retained checkpoint and box helpers from that decoder result plus four primitive observations. Its seeds are exactly `[CHECKPOINT_SEED, masterBytes, le64(checkpoint_sequence), [checkpoint.bump]]`; the required CREATE returns account 1's key.

The master is the same 384-byte MasterValue12 image used in the proven POOL-HASH codec. The lane is a 768-byte `laneBytes3` image of the POOL-HASH first append, with counter one, canonical root/frontier, the emitted empty table and its zero-bit frontier shape. Its output lane is computed from the SAME request nullifier. No root or hash recurrence is evaluated. `initial_tree19` reuses first_append3, first_frontier_shape3, reconstruct_root_irrelevant3 and validate_reconstructed3.

The terminal lane decoder differs from the deposit decoder. `invariant_lane_image19` proves its header, byte, scalar and root parsing from POOL-HASH's lane_parts3/tree_parts3, with the new plain frontier-loop target named explicitly. `terminal_lane_boundary19` joins that parse to the same two successful borrows, guard/release/image and stored-bump CREATE. `request_accounts19` proves all source request/master/checkpoint/lane binding checks and the initialized-lane mask. `load_relative19` composes these results in source order.

`LoadImages19` takes an arbitrary supplied background image family for the other fourteen roles; it replaces only 0, 1 and 2. Thus the prefix does not force page, marker, registry or Token images to be empty. `Cells18` interprets every supplied data handle using this complete image family, and `cells_at18` is reused to prove every value. A physical withdrawal root, EntryLamports/EntryOwner identification and the one-unit Token debit trace have not yet been constructed jointly here.

## Closed targets and hypotheses

`ClosedLoad19` contains exactly four named targets, never an account/helper success:

| Target | Opaque declarations reached | Status |
|---|---|---|
| WithdrawalRequestBoundedGoal18 | Slice-array `ne`, under explicit poolSliceArrayNe | Reused open plain codec target with anchor capacity; false wider WithdrawalRequestGoal18 is excluded |
| HintSplitGoal18 | None | Reused open 320-plus-four-byte split target |
| CheckpointCodecGoal18 | Slice-array `ne`, under explicit poolSliceArrayNe | Reused open plain checkpoint codec target |
| InvariantFrontierGoal19 | None | New open plain frontier-reading loop target on treeImage3, canonical frontier and FrontierShape12, using the actual emitted empty table |

The master codec and first-append facts are already POOL-HASH theorems; no additional master/hash/append success target is assumed. Relevant accepted evidence is [POOL-HASH round 3](POOL-HASH-ROUND3-20261118-evidence/COMPILES.json) and `BFIX15-relative-witness-01` for closed_targets15. The invariant target's full statement and printed dependencies are in the new statement index and receipt. It has only tree/field/byte-array inputs, a successful emitted fixed-table equation, canonicality and zero-bit shape. The target asks the different terminal frontier loop to return that frontier and failure code zero. It contains no AccountInfo, Pubkey, runtime, whole decoder or handler equation.

Every hypothesis of the final relative-load theorem is explicit:

- `Fixed10`: unchanged adopted argument-determined predicates; the row quotations and all eleven members are in the round-10 and round-14 records. Only their exact equations/projections are used. No new return clause is inserted.
- `total : PubkeyBytesTotality14`: candidate A, retained separately to select key bytes independently of Obs. No adoption is inferred.
- Injective supplied keys: unchanged selected no-alias domain. Injective supplied data handles and Ref guards: candidate-B shape, stated independently of key distinctness. Distinct keys alone do not imply distinct opaque handles.
- The displayed twelve nonzero byte bindings: the explicit successful-codec/request domain, imposed after key-table selection. Asset/amount/anchor capacities are proved for one. No PlatformWord64 premise is used.
- The four ClosedLoad19 targets above: expressly relative computation prerequisites. Their proof is not supplied by compiling the witness.
- The primitive ObsLoad19 equations below: selected SDK observations, used conditionally after the independent check. No successful Aspis helper is inserted in Obs.

Other parameters are supplied keys, handles, callbacks, byte arrays, bumps, hints or background images. Local helper hypotheses such as a plain decoder equation, canonicality, range, ownership or byte observation are derived by the final load construction from these inputs/targets/Obs before their use. Their complete binders are reproduced in STATEMENTS.md.

No rows beyond the adopted ones and candidate A/B are proposed. The new plain loop target is a computation obligation, not a trust row. The positive SamePage layout and marker-preparation definitions are expressly excluded from Closed and are not hypotheses of a purported handler witness.

## Finite observations and independent check

ObsLoad19 expands to the following finite set. Repeated lane reads reuse the entire borrow result, including release callback. Repeated master byte/as_ref observations use the same selected representation.

| Site | Primitive argument/result | Adopted row |
|---|---|---|
| master decode | borrow info 0 → guard/release 0; dereference guard 0 → actual master image | S2TrustedSdkBorrow: “data-borrow and RefCell guard semantics” |
| master binding | to_bytes key 0 → master.identity.pool | SdkTypeModels: faithful pinned key methods |
| master stored bump | CREATE MasterSeeds12 mint/master.bump, Pool → key 0 | SdkAddressDerivation: stated bytes with off-curve rule |
| retained checkpoint | borrow info 1 → guard/release 1; dereference guard 1 → actual checkpoint image | S2TrustedSdkBorrow |
| checkpoint binding | to_bytes key 0 → checkpoint.master, the SAME bytes | SdkTypeModels |
| checkpoint stored bump | CREATE CheckpointSeeds19 checkpoint.master/sequence/bump, Pool → key 1 | SdkAddressDerivation |
| lane bump and whole lane parse | borrow info 2 → guard/release 2, repeated identically; dereference guard 2 → SAME lane image | S2TrustedSdkBorrow |
| lane address and request-account recheck | CREATE LaneSeeds13 lane.master/laneId/bump, Pool → key 2, repeated identically | SdkAddressDerivation |
| request program | to_bytes Pool program → request.pool_program | SdkTypeModels |
| checkpoint-key nonzero check | to_bytes key 1 → selected checkpoint key bytes | SdkTypeModels |

as_ref is derived from the already adopted conditional poolAsRef10 equation and those byte observations. Key equality, slice comparisons and combinators use the unchanged Fixed10 predicates. The row quotations are those of the accepted round-14 observation table, with address and S2 boundary text also in round-12 EXTERNAL-SITES.md.

`select_key_table19` chooses representations for the 17 supplied keys plus the Pool program, before Obs is assumed. It proves equal keys have equal byte results, equal bytes have equal inverse-constructor results, and as_ref uses those SAME bytes. Its finite key lists include every key argument of ObsLoad19, its repeated master observations and the inverse bindings used by the witness. Potential aliases between Pool and a supplied key are permitted only with identical representations.

`load_create_seeds_injective19` distinguishes the three CREATE families by their actual first literal seed bytes, including checkpoint/lane lists of the same length. `load_observations_consistent19` proves each finite assignment family functional, checks own-carried-cell agreement and returns the shared master/mint/checkpoint/lane bindings. Borrow/deref/cell lists are exactly `[0,1,2,2]`; all equal arguments have equal complete results. Key, inverse and as_ref cross-call laws are checked independently. There is no FIND site in this prefix and no assumed FIND/CREATE relation to hide.

This proves consistency only of ObsLoad19. It does not prove existence of the actual deployed observations, global SDK fidelity, or ObsConsistent for the eventual whole handler. The marker SHA/UTF8/address, registry authentication, verifier return-data, signed Token copy, four writes, metadata and stack observations are not yet joined or independently checked as one final set. No Token before/after borrow contradiction is claimed.

## Exact remaining obligation and continuation

The handler success member of WithdrawAntecedent18 remains unmet:

```lean
pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) wire slot rent runtime =
  .ok (.Ok (),runtimeOut)
```

`preparation_requires_layout19` proves successful marker preparation needs a successful actual layout plan. With this load's counter one, `layout_requires_page19` proves that success needs exactly:

```lean
∃ header, pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true
  (some inputs.hints.current_page) = .ok (.Ok header)
```

`locations_one_two19` fixes both locations from the accepted POOL-HASH location theorem; the branch is SamePage. The first missing **positive composition lemma** is SamePageLayoutBoundary19, stated in AspisWithdrawRelativeLoad19.lean, applied to the SAME returned inputs and tuple. The missing argument construction is the 8256-byte current page, its role-3 borrow/read and lane-key representation, stored-hint page CREATE and its selected header/retained root, plus the 17-key uniqueness and then_some layout assembly. Existing POOL-HASH page-codec results are available, but that terminal bumped-address/tuple composition is not proved here. It cannot be inferred from the master/checkpoint/lane load or its prefix observation check.

Next is PrepareBoundary19: that layout, the marker SHA/seed/UTF8/address and zero-image validation, withdrawal mint/vault/destination plan, payer/System and rent checks must share those arguments. Registry/entry and verifier-checkpoint transport, result authentication, settlement, four writes and final return remain after it. `handler_from_stages18` remains the accepted sufficient source-sequencing lemma; its later stages are not replaced by new contract hypotheses. The withdrawal Token frame remains the METAS-form unpassed clause already in AtSuccessfulSites18. This round supplies no successful Token occurrence on which to instantiate it, and does not substitute the older infos form.

No false theorem or equal-argument/different-required-result conflict was established. The wider request counterexample from round 18 and POOL-HASH's earlier domain findings are reused with their corrections, not rerun. The whole-handler verdict is **not decided**, not UNSATISFIABLE. Neither Statement18 nor its entire antecedent is proved by the new load result.

## Validation and resources

Merged origin/future-version first; merge `651cb24df8d` brought only unrelated RR files. X21 pin remains `25693841f3e`. Rechecked installed Pool Funs/Types digests as `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The reused runner and reference links use the lane overlay first, then read-only POOL-HASH, state-rekey, rekey, vault, vcons, sraw and ordered X21 joint roots. No object tree is copied or rebuilt.

The committed path-list SHA256 is `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`. Every receipt gives its exact ordered relative LEAN_PATH. Raw logs remain under the lane’s `receipts/BFIX19-.../` on the build host.

| Final source | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisWithdrawCheckpoint19.lean | BFIX19-checkpoint-01 | 0 | 0:01.68 | 4746264 |
| AspisWithdrawLane19.lean | BFIX19-lane-05 | 0 | 0:02.19 | 4760748 |
| AspisWithdrawLoad19.lean | BFIX19-load-05 | 0 | 0:02.89 | 4775844 |
| AspisWithdrawLoadConsistency19.lean | BFIX19-consistency-02 | 0 | 0:01.92 | 4759072 |
| AspisWithdrawNextBoundary19.lean | BFIX19-next-boundary-03 | 0 | 0:03.01 | 4775924 |
| AspisWithdrawRelativeLoad19.lean | BFIX19-joint-load-02 | 0 | 0:01.62 | 4746140 |

Every swap value is zero. Each launch checked HOLD absent and ran alone in the reused eight-GiB capped slot, MemoryHigh six GiB, MemoryMax eight GiB, MemorySwapMax zero. Smallest changed module preceded dependent targets. Every final current source has a clean X21 receipt and every new theorem has printed axioms. No limit is raised. The plain target dependencies and individual external-row mapping are in AXIOMS.md; no non-emission axiom occurs in a final clean result.

Unsuccessful attempts were local elaboration failures: implicit comparison-row width inference, pair-profile versus ordinary tree-depth constant, delayed symbolic reserved-byte/nonzero rewrites, registry namespace shadowing, projection/domain normalization, marker enum spelling and necessary-condition residual simplification. Their recovery outputs are retained as unsuccessful evidence only. Changes preceded every retry. No failed elaboration is labelled a counterexample, and no unchanged successful compile was rerun. The load and final joint module were recompiled only after exposing a shared lane binding or retaining arbitrary background images in their statements. No memory-pressure retry, full manifest, cold dependency build, hash/tree evaluation, Rust/SBF/Aeneas build or unrelated regression ran.

Mac free space was checked before every merge/commit and remained above 160 GiB. The lane footprint was below 0.1 GiB before final evidence collection. Proof/evidence files are additions; the explicitly requested Round 19 append is the sole earlier-record edit. No Rust, model, emitted source, library, wallet, account key, balance or authority was changed.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted. A complete withdrawal Layer 1 theorem and its joint satisfier still require lead review.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND19-20261118-evidence/LANDING.json).
