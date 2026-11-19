Consumer: Layer 2, through `deposit_layer2_plug11`; withdrawal's existing consumer is `withdraw_layer2_with_debit18`.
not decided — the next unmet positive composition is `MarkerConsumptionBoundary20`, at `prepare_terminal_marker_v1` → `plan_pair_forest_nullifier_marker_consumption_v1` → `pool_v1_pair_forest_nullifier_marker_address`, on the SAME corrected tuple. Its exact open statement is below.

# Round 20 — current-page layout and corrected System metadata

19 November 2026. Status: target not yet established.

This is a partial round. `relative_layout_and_consistent20` reuses `relative_load_and_consistent19` unchanged, preserves its checkpoint/request bindings, transports its load to corrected entry metadata, and joins actual current-page validation and the complete SamePage layout. It independently proves `ObsLoadConsistent19` and `ObsLayoutConsistent20` before assuming `ObsLayout20`. The whole withdrawal handler, whole `WithdrawAntecedent18`, and full-handler observation set remain unproved. No withdrawal Layer 1 clause is claimed.

[Short receipts](BORROW-FIX-ROUND20-20261118-evidence/COMPILES.json), [all full statements, proof bodies and declaration locations](BORROW-FIX-ROUND20-20261118-evidence/STATEMENTS.md), [individual axiom mapping](BORROW-FIX-ROUND20-20261118-evidence/AXIOMS.md), [ordered search path](BORROW-FIX-ROUND20-20261118-evidence/LEAN-PATH.txt).

The deposit request in the lane title already has accepted evidence: `write_physical_admission17m` derives `WritePhysicalAdmission16` from the adopted METAS occurrence frame, and `relative_whole_and_consistent17m` returns the joint `Antecedent16`, `TokenFrame17m` and derived admission, on the same independently checked deposit witness. Reused exact-source receipts are `BFIX18-metas-admission-03` (source SHA256 `6b1cb5c64bf003cb224369012707b2562aedf08a80a2109e99a6b25e18b4d6d8`) and `BFIX18-deposit-joint-06` (`316a0acd2cf995e54ccaf2378b6b2121544a0f4984402e5198a54ed5f9c65b2b`), in [round-18 receipts](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json). Those unchanged compiles are not rerun or attributed to withdrawal.

## Common tuple and ordered result

The final common tuple is `Accounts20 pool token loader system nativeLoader raw`. It retains all 17 supplied keys, data/lamport handles and rent epochs. Roles remain master 0, retained checkpoint 1, lane 2, current page 3, marker 4, payer 5, System 6, registry 7, entry 8, verifier 9, proof 10, mint 11, vault 12, destination 13, authority 14, Token 15, verifier checkpoint 16. The only metadata differences from `Accounts19` are System executable owner `nativeLoader` and payer owner `system`.

The retained checkpoint remains the actual 192-byte encoder result, with the SAME master/deployment binding, sequence one and request anchor root, and its stored-bump CREATE still returns account 1. The actual master/lane/request images and 324-byte wire come from unchanged round 19. `load_local20` proves that the load observes only entry positions 0, 1 and 2; `corrected_load20` therefore transports the accepted load without replacing it with a fresh successful-helper assumption. The corrected tuple retains a 17-account entry slice. The other background images remain supplied; no complete real-width registry, entry, proof or Token-image family is claimed yet.

`load_root_canonical20` derives entry-root canonicality from the successful invariant parser. Its predecessors prove canonicality for a successful four-byte word, eight-word digest, invariant lane and terminal lane decode. They evaluate no tree or hash. This exposes a necessary property of the existing load result without changing its theorem statement.

`Page20` is the existing `PageImage13`: 8256 bytes, filled two, zero first digest, the loaded lane root at retained slot one, and a symbolic zero suffix. Both root encodings are actual emitted encoder outputs. `page_boundary20` reuses POOL-HASH `page_image_decodes3`, `digest_encoder_returns` and round-19 location facts. It proves the terminal bumped current-page validator with exactly `[ROOT_PAGE_SEED, bytes(key 2), le64(0), [hints.current_page]]` and CREATE returning key 3. It does not substitute the deposit's FIND branch.

`unique_seventeen20` proves the actual source uniqueness scan for the supplied 17 distinct keys. The bounded comparison scan is split into one symbolic row per left position. `layout_from_page20` proves source-order layout assembly: page validation, next-page hint zero, the exact then_some site, count 17 and the uniqueness scan. All Usize additions and the checked token-suffix endpoint are width-generic.

`relative_layout_and_consistent20` first chooses compatible key bytes through the unchanged candidate A, then the request/master/checkpoint/lane images through `ClosedLoad19`. It constructs the page from that SAME returned lane. After the independent checks it proves, in order, actual load, current-page validation, actual layout with `Layout18` and `SamePageLayoutBoundary19`. The entry's changing metadata is corrected by an equality theorem about the source load, not an unproved runtime equivalence.

## Conditional metadata finding and continuation

`shared_loader_no_joint20` proves a conditional incompatibility of round 19's metadata choice. `payer_native_owner20` extracts from the actual payer/System precheck that the System executable owner is the observed native-loader key. `native_loader_unsupported20` proves the actual supported-loader helper returns false on that key, under the three observed BPF-loader constants and the explicit native-versus-BPF inequalities. Because `Accounts19` assigns one loader owner to both account 6 and account 15, its payer/System and Token prechecks cannot both succeed on that domain.

The diagnostic's hypotheses are explicit: adopted Pubkey equality; the observed native, BPF, upgradeable and v4 constants; and native-loader inequality with each BPF loader. This is a conditional contradiction for the old supplied metadata, not a closed derivation of those SDK constants' bytes, and not an UNSATISFIABLE theorem for every withdrawal tuple. It is not the brief's two-sites/equal-arguments/different-required-results certificate. No deployed SDK identity is inferred from arbitrary opaque inhabitants.

The corrected form is `Accounts20`. Work continued after the finding: key/data preservation and load transport compile; the final common layout witness uses that corrected tuple; `payer_corrected20` proves its actual payer/System precheck from the two primitive constant observations and `(raw 6).key = system`. `marker_zero20` proves the actual marker classifier for a supplied 208-byte zero image through the existing symbolic zero-scan theorem. These last two helpers remain local: their observations and marker image are not yet appended to `ObsLayout20` or its joint result.

## Closed and observation inventory

No new Closed target is introduced. The final joint theorem retains exactly `ClosedLoad19`:

| Named target | Opaque declarations reached | Justification/status |
|---|---|---|
| `WithdrawalRequestBoundedGoal18` | Slice-array `ne`, under explicit `poolSliceArrayNe` | Named corrected plain request-codec target; anchor cap retained |
| `HintSplitGoal18` | None | Named plain 320-plus-four-byte split target |
| `CheckpointCodecGoal18` | Slice-array `ne`, under explicit `poolSliceArrayNe` | Named plain checkpoint encoder/decoder target |
| `InvariantFrontierGoal19` | None | Named plain invariant-frontier-loop target with fixed emitted empty table |

The master, digest and page codecs, first append and root location are reused POOL-HASH results. No account/helper success is packaged as Closed. `MarkerEncodingGoal18` and `MarkerPackGoal18` already name plain next-stage computation targets; neither is an assumption of the new joint layout theorem. Their future use must retain their stated validation/ASCII conditions.

The finite `ObsLayout20` set is exactly the unchanged `ObsLoad19` plus four page equations and one core equation:

| Call site | Argument and result | Adopted row |
|---|---|---|
| master read | borrow a0 → g0/release0; deref g0 → actual 384-byte master | S2TrustedSdkBorrow |
| master binding/CREATE | to_bytes key0 → master.identity.pool; MasterSeeds12/Pool CREATE → key0 | SdkTypeModels; SdkAddressDerivation |
| retained checkpoint | borrow a1 → g1/release1; deref g1 → actual 192-byte checkpoint; to_bytes key0 → checkpoint.master; CheckpointSeeds19/Pool CREATE → key1 | S2TrustedSdkBorrow; SdkTypeModels; SdkAddressDerivation |
| stored lane bump/full lane | borrow a2 → the SAME g2/release2 at both reads; deref g2 → SAME 768-byte lane; LaneSeeds13/Pool CREATE → key2, repeated at request-account recheck | Same three rows |
| request program/checkpoint key | to_bytes Pool → bytes17; to_bytes key1 → bytes1 | SdkTypeModels |
| current page | borrow a3 → g3/release3; deref g3 → Page20; to_bytes key2 → bytes2; PageSeeds20/Pool CREATE → key3 | Same three rows |
| layout checkpoint index | `core.bool.Bool.then_some true (16#usize)` → `.ok (some (16#usize))` | CoreOptionResultCombinators (HM-C), ONE primitive site |

The S2 row is the adopted carried-cell read contract. SdkTypeModels is the faithful pinned key-method row; SdkAddressDerivation describes the stated seed bytes and off-curve rule; the core row is the pinned Rust core/alloc semantics. Their full adopted quotations are in the reused round-10/14 records and round-12 EXTERNAL-SITES. The then_some observation is one instance of that existing row, not a new universal totality predicate. No further row is proposed or silently adopted. Candidate C from round 18 remains with the lead and is not used here.

`ObsLayoutConsistent20` is proved without assuming Obs. It covers complete borrow tuples at `[0,1,2,2,3]`, dereferences, own carried-cell assignments, the selected byte/as_ref families, inverse constructors including the zero-key construction needed by uniqueness, all key-byte inverse relations, and all four CREATE families including the repeated lane assignment. It checks zero-key compatibility at every selected role. The four first literal seeds differ; there is no FIND site and hence no new FIND/CREATE pair in this prefix. then_some is a separate singleton table. The final result also independently rebuilds `ObsLoadConsistent19` over the SAME corrected tuple and completed page image. This is a prefix check, not full-handler ObsConsistent.

Every final joint hypothesis is retained explicitly: `Fixed10` (unchanged adopted argument-only rows); `PubkeyBytesTotality14` (candidate A, byte-table selection); injective supplied keys (selected domain); injective data handles and Ref guards (candidate-B shape, not derived from key distinctness); the displayed twelve nonzero byte bindings (codec/request domain); the four Closed targets above; `hints.next_page = 0` (the exact selected SamePage source guard); and conditional primitive `ObsLayout20`. Other arguments are supplied handles, release functions, bumps, plain bindings and background images. No PlatformWord64 premise, physical frame, handler success or source-helper success is inserted into that antecedent.

All helper statements, including each local success, metadata, canonicality or range premise, are reproduced in STATEMENTS.md with their source line and proof. The canonicality helpers are local emitted-source facts; the page/layout results are local source-helper refinements; the final theorem is a relative prefix witness. None is a complete source-to-model or composed security theorem.

## Exact remaining hypothesis and next deliverable

For the SAME `inputs` returned by the final theorem, with `pub := WithdrawalValue19 (bytes 0) deployment (bytes 13)`, the first missing positive environment composition, called `MarkerConsumptionBoundary20` here, is:

```lean
∃ marker : nullifier.PlannedPairForestNullifierMarkerV1,
  marker.preparation = nullifier.NullifierMarkerPreparationV1.PopulateProgramOwnedZeroed ∧
  nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
    (MarkerValue20 (bytes 0) inputs pub) = .ok (.Ok marker)
```

`preparation_requires_marker20` compiles the necessary source-stage requirement after the now-proved layout and payer check. `marker_plan_requires_address20` compiles the address frontier within that plan. The unmet address composition must derive the actual call on the marker's canonical nullifier bytes through: SHA input `[MARKER_DOMAIN, master-key bytes, canonical nullifier bytes]`; hashv and Hash.to_bytes; the plain packed seed from that digest; UTF8 of that SAME seed; create_with_seed with the SAME master/program; and equality with key 4. The marker encoding must use this SAME request/checkpoint/master data and the program-owned zero image must be joined to role 4.

Why it is unmet: `ClosedLoad19` has only request/split/checkpoint/frontier computations, and `ObsLayout20` contains none of those SHA/Hash/UTF8/create_with_seed/marker-read observations. No positive marker plan is derivable merely from the completed layout or the classifier helper. Adding a successful Aspis address/plan call as an SDK observation would not discharge it. The missing lemma must compose the plain encoding/packing targets with separately listed primitive observations, then extend the independent cross-call check to those same values.

After it remain the withdrawal Token plan, marker rent/recheck completion, registry/entry authentication and verifier-checkpoint transport, verifier return authentication, signed Token copy/delta, four writes and final return. No new withdrawal Token occurrence is constructed here. The required Token frame remains the METAS-form unpassed clause in `AtSuccessfulSites18`; the older infos form is not substituted. `handler_from_stages18` remains the sufficient full source-stage theorem. Its prepare, verify, settle, writes and returned members are still not jointly supplied, so the HandlerSuccess member of `WithdrawAntecedent18` remains unmet. Full-handler observation consistency likewise remains open.

## Validation and resources

Merged origin/future-version first, merge `3d8a735e8f4`. The new final source hashes have individual clean X21 receipts. The installed pin remains `25693841f3e`; Pool Funs/Types were rechecked as `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The reused runner and reference links put the lane overlay first, then read-only POOL-HASH, state-rekey, rekey, vault, vcons, sraw and ordered X21 roots. No object tree is copied or rebuilt.

All 24 attempts are retained in the short receipts. Every launch checked HOLD absent and used a fresh attempt name, one scope at a time, MemoryHigh six GiB, MemoryMax eight GiB, MemorySwapMax zero; every measured swap value is zero. The committed path-list SHA256 is `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`. Raw logs remain under the lane's `receipts/BFIX20-.../` on the build host.

| Final source | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisWithdrawAccountMetadata20.lean | BFIX20-metadata-02 | 0 | 0:02.71 | 4762432 |
| AspisWithdrawCanonical20.lean | BFIX20-canonical-03 | 0 | 0:01.92 | 4768392 |
| AspisWithdrawLayout20.lean | BFIX20-layout-01 | 0 | 0:01.99 | 4777760 |
| AspisWithdrawLayoutConsistency20.lean | BFIX20-layout-consistency-03 | 0 | 0:02.29 | 4769704 |
| AspisWithdrawLoadFields20.lean | BFIX20-load-fields-01 | 0 | 0:01.92 | 4767180 |
| AspisWithdrawLoadRoot20.lean | BFIX20-load-root-01 | 0 | 0:03.45 | 4784708 |
| AspisWithdrawPage20.lean | BFIX20-page-02 | 0 | 0:01.69 | 4750868 |
| AspisWithdrawPreparationFrontier20.lean | BFIX20-preparation-frontier-05 | 0 | 0:02.35 | 4766728 |
| AspisWithdrawRelativeLayout20.lean | BFIX20-joint-layout-02 | 0 | 0:01.77 | 4769452 |
| AspisWithdrawUnique20.lean | BFIX20-unique-04 | 0 | 1:42.72 | 5051592 |

All ten current sources have matching exit-zero evidence and all 40 theorem declarations have printed axioms; the two additional outputs audit inherited open statements. Final closures contain only the three permitted logical axioms and the individually mapped pinned external declarations. Failed elaboration outputs are historical diagnostics only.

The original uniqueness proof reached its heartbeat budget. Its replacement splits the bounded symbolic comparison scan into eighteen row lemmas. The two longest declarations use `set_option maxHeartbeats 400000 in`, each with a source reason; there is no file-level raised limit, hash/tree reduction or memory-cap increase. Other unsuccessful attempts concerned local Result projections, fixed-width carriers, tuple projections, reserved identifiers, proof-dependent boolean rewriting or residual branches. Source changes precede retries. The final consistency source was strengthened to include zero-key inverse compatibility at every role. No unchanged successful compile is rerun.

Read the governing instructions, the required lead reviews and source/record context. Reused the accepted round-19 load and POOL-HASH codecs, the round-18 deposit admission/joint evidence, and the earlier primitive-row interfaces. No full manifest, cold build, Rust/SBF/Aeneas gate, recurrence evaluation, runtime regression, wallet/key operation or transaction ran. The lane footprint is 73,236 KiB. Mac free space was checked before each merge/commit and remained above 160 GiB. All proof and evidence files are additions; the explicitly requested Round 20 append is the earlier-record change.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted. Lead review of a COMPLETE Layer 1 theorem plus its joint satisfier is still required.

Status: target not yet established.

The final lead merge `63245bc4f88` brought only unrelated RR sources/records; none of this round's proved dependency closure changed, so its focused evidence is reused.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND20-20261118-evidence/LANDING.json).
