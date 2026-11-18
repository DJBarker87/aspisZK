# STATE-RAW round 9 — F6 admission and authenticated address join

18 November 2026. Branch `aspis/state-raw-20261118`. **F6 established conditionally. Status: target not yet established.**

One deliverable: F6 from round 1's map. The primary same-frame theorem is `AspisRefine.State.RawAdmission9.f6_same_frame9`, [AspisStateRawScope9.lean:13](../lean/refine/AspisStateRawScope9.lean#L13). Its authenticated equal-nullifier address consequence is `equal_authenticated_withdrawals9`, [AspisStateRawAuthenticated9.lean:67](../lean/refine/AspisStateRawAuthenticated9.lean#L67). No F7 traversal or sequence induction is claimed. First read the repository AGENTS and prior lane/STATE/NULLIFIER/VAULT records, fetched origin, then fast-forward merged `origin/future-version`: `b8f4efc23f3` → `8fb18d5dfae9680dacee76f3145513ecf5ceef92`.

[STATEMENTS](STATE-RAW-ROUND9-STATEMENTS.md) contains all 12 complete elaborated theorem statements, the expanded output predicates, exact proofs, file:line ledger and literal axiom audits. [COMPILES](STATE-RAW-ROUND9-COMPILES.json) retains every distinct launched snapshot and full receipts. [FINAL](STATE-RAW-ROUND9-FINAL.json) selects exact final source hashes and metrics. No existing Lean source or contract was edited. All files are additions except the explicitly requested Round 9 append to STATE-RAW-20261118.md.

## Exact claim

The SAME complete raw root is `Execution21.call ix accounts signers before after true body`, with its actual Pool program, actual ASQ8 first four bytes and actual accounts slice. `f6_same_frame9` derives:

1. `exec ix before = some after` on this raw complete trace.
2. The actual successful loader, layout, selected AccountInfo, native request nullifier and index-zero master witnesses. Their existence comes from successful pinned processor execution via round 4's `RuntimePoolOutcome3` and round 8's actual byte-dispatch inversion, rather than a supplied handler-success or loaded-input premise.
3. The SAME selected marker is **not Occupied on entry**, is address-authenticated as described below, and is `Recorded1 pool after account.key nf` on exit.
4. Case analysis on that actual loaded public request yields either its private-transfer branch or its withdrawal branch with the complete `Withdrawal1` witnesses. Hence every successful ASQ8 withdrawal, including amount zero, is selected; ASQ8 alone is not incorrectly treated as withdrawal-only.
5. Every tuple satisfying `Withdrawal1` on this raw frame has that entry admission, endpoint record and source address provenance. Equality of deterministic loader/planner/index/nullifier results identifies the tuples; independently supplied existential witnesses are not silently conflated.

`Recorded1` is unchanged: Pool owner, emitted `page_bytes_are_zero = .ok false`, **exactly 208** physical bytes, successful emitted marker decode and **`payload.nullifier = request nullifier`**. The endpoint is the same raw `after`. It comes from accepted round-8 `RawPool8.f5_same_frame8`, AspisStateRawPoolScope8.lean:16. Its `new_endpoint8` applies P1-ACC `MarkerOwner35.root_marker_size` (owner **AND** 208), matches the SAME final source-log record, applies the checked last WRITE at its actual predecessor, then uses the emitted decoder/nonzero roundtrip. This round does not assume any of those outputs or repeat their proofs/gates.

`terminal_selection9` reuses STATE r1 `terminal_admission`, including `classifier_excludes_occupied`, on the actual terminal execution obtained by the logging simulation. Adopted `EntryOwner` supplies the entry owner equation through STATE r11's unchanged bridge. Admission concerns this entry, not an arbitrary later predecessor.

## Authenticated scope and seeds

`Address9` is an OUTPUT predicate: there exist the actual canonical encoding, seed and seed text, with

```lean
encode_digest_canonical nf = .ok encoding ∧
pool_v1_pair_forest_nullifier_marker_address program master encoding = .ok (.Ok (key,seed)) ∧
Pubkey.create_with_seed master text program = .ok (.Ok key)
```

It is derived by inversion of the actual marker planner/preparation, not adopted as a runtime contract or included as a final root hypothesis. The planner's key comparison is converted to equality by the existing SDK Pubkey equality theorem. The actual preparation converts index-zero master's key to payload Pool bytes and back; the existing `poolPubkeyBytes` inverse identifies its signing/address base with that actual master. `marker_address_is_seeded9` supplies the reused seeded provenance. Equal nullifiers produce equal canonical encodings, and deterministic successful address results produce equal keys. No address injectivity or hash collision assumption is needed in this direction.

`authenticated_scope9` explicitly reuses `terminal_load_calls`, `withdrawal_request_master` and `terminal_master_data`. For the actual loaded withdrawal it derives the index-zero master, `to_bytes master.key = .ok pub.pool`, `inputs.master.identity.pool = pub.pool`, `pub.deployment_domain = inputs.master.identity.deployment_domain`, physical entry-byte master decode, AccountInfo owner = Pool, and the emitted `master_address_matches ... = .ok true` PDA check. These retain the actual planner/loader's Pool/deployment bytes. EntryOwner can additionally identify its physical owner; the helper does not silently claim that from byte borrowing alone.

`public_scope_master9` turns equality of public Pool/deployment fields into equality of the actual master keys and parsed deployment domains using those authenticated facts and the SDK bytes inverse. `equal_authenticated_withdrawals9` then proves: **two actual successful raw withdrawal calls, under the same program and authenticated public Pool/deployment scope, with equal request nullifiers, select the SAME marker key**. The source-only stronger `equal_withdrawals9` needs only equality of the authenticated index-zero master keys. Loader/request equations in the public-field wrapper are observations on those same raw inputs; the primary theorem already derives the loader and Withdrawal1 witnesses from raw success.

The marker itself is `create_with_seed`-derived from the authenticated master PDA. It is not asserted off-curve or incapable of signing. Deployment is authenticated in the payload/request, but the emitted address function's inputs are program, master and canonical nullifier encoding; deployment is not an extra seed input. The source law is therefore stronger than same-deployment determinism. No global nullifier uniqueness across different Pool masters/programs is claimed.

## Theorem classification and limits

| File / declarations | Establishes | Does not establish |
| --- | --- | --- |
| AspisStateRawAddress9: `same_address9`, `planned_address9`, `prepare_address9` | Deterministic key equality, actual planner canonical-nullifier/seed provenance and actual master-base recovery | Off-curve property, injectivity, physical endpoint or admission |
| AspisStateRawAdmission9: `terminal_selection9`, `raw_selection9` | Same-source admission/address selection, then extraction from the successful raw call's compiler instance | Physical endpoint or inter-root persistence |
| AspisStateRawWithdrawal9: `loaded_withdrawal9`, `withdrawal_selection9`, `equal_withdrawals9` | Actual request branch gives Withdrawal1; every Withdrawal1 tuple has same-source admission/address; two same-master raw withdrawals with equal nf have equal key | Two successful positions cannot occur, until persistence/induction is composed |
| AspisStateRawScope9: `f6_same_frame9` | F6 scope conjunction, with same-account entry admission and endpoint Recorded1/decoded request nullifier | Foreign raw traversal, sequence uniqueness, model/public-nullifier join |
| AspisStateRawAuthenticated9: `authenticated_scope9`, `public_scope_master9`, `equal_authenticated_withdrawals9` | Physical master decode/PDA/request scope binding; public same-scope form of marker-key equality | Deployment instantiation, same-note extraction/binding or probability bound |
| AspisStateRawAudit9 | New integration import, 12 full statements/axiom inventories and expanded target predicates | Replay/discharge of imported accepted gates or physical runtime rows |

These are local emitted-source helpers and a conditional source/runtime scope refinement. No composed security/release theorem, nonempty-sequence MarkerSafety1, note-reuse probability bound or deployment observation follows.

## Every hypothesis

The complete exact typed signatures are in STATEMENTS. Arbitrary keys, AccountInfos, slices, source records, raw instructions/signers/body, physical states, primitive functions, SDK execution interpretations and verifier predicate/response are data parameters. No data structure carries a new invariant or desired conclusion.

The primary root theorem retains **all of round 8's assertion hypotheses unchanged**, plus the existing SDK bytes row and actual ASQ8 selection:

| Binders | Justification / content |
| --- | --- |
| `program`, `tag` | Selected raw Pool call and actual ASQ8 prefix, the brief's domain; not source-success hypotheses |
| `complete` | `RUNTIME_CUSTODY21.traceComplete6 writes exec root root`, one raw carrier |
| `outcome` | Round-4 `RuntimePoolOutcome3` on THIS root, an adopted compiler/translation-class instance; supplies actual emitted processor success/log |
| `faithful` | Adopted `RuntimeFaithfulPool6` on THIS root/accounts/data and the SAME u/s/v/w; round 8 derives its terminal RuntimeFaithful31 instance |
| `entryOwner`, `borrow` | Adopted EntryOwner at THIS entry; successful try_borrow_data/deref equal THIS before-state bytes; STATE r11 supplies opposite-orientation compatibility |
| `eqRow`, `bytesRow`, `clone` | Existing adopted SdkTypeModels Pubkey value equality; Pubkey bytes inverse; successful AccountInfo clone identity. `bytesRow` is reused from contracts/SdkTypeModels_poolPubkeyBytes.lean, not a new contract |
| `builders`, `metas`, `createMeta`, `allocateMeta`, `assignMeta`, `transfer` | Existing adopted SDK writable-set constructors, unchanged from F5 |
| `createBoundary`, `createFrame`, `createVisible` | Existing signed-copy-one boundary/frame/copy-state visibility with the same createExecute and s |
| `ur`, `sr`, `ownerFrame`, `ownerVisible`, `unsignedCopy` | Existing unsigned/signed invocation and owner-copy/unsigned-copy frame/visibility rows with same u/s |
| `verifierBoundary`, `verifierFrame` | Existing return-data boundary/frame for verifierInvocation VerifierAccepts response and same v |
| `tokenBoundary`, `tokenFrame` | Existing signed-copy-two boundary/frame with tokenExecute and same s |
| `writeBoundary` | Adopted checked AccountWriteBoundary.poolWriteData w; F3/F4 and P1-ACC derive bounds/targets/size rather than assuming them here |
| `sliceEq`, `sliceNe` | Existing CoreArraySliceOps Pool byte slice-array equality/inequality contracts, for actual dispatch and codec |
| `systemBuilders`, `foreign` | Unchanged Handlers12.SystemBuilders12 and adopted RUNTIME_CUSTODY21.poolForeign12 u s |
| `unsignedReadonly`, `signedReadonly`, `verifierReadonly` | Existing adopted readonly16 at u, every seed-specialized s, and v |
| `systemId`, `poolDistinct` | Existing selected SDK System identity and accepted F2 precondition `pool ≠ system`; no fresh deployment inequality or Pool/Token inequality |

`poolPubkeyBytes` is exactly `(∀ key bytes, to_bytes key = ok bytes → new_from_array bytes = ok key) ∧ (∀ bytes, ∃ key, new_from_array bytes = ok key ∧ to_bytes key = ok bytes)`, existing SdkTypeModels row for solana-pubkey 2.4.0. Only the first inverse is needed by the new proofs. Its X21 source/object fingerprints are inherited in REUSE at `W/p0/rekey/{src,objs-x21}/contracts/SdkTypeModels_poolPubkeyBytes.*`; no contract was compiled or modified.

Source helpers' `h`, `load`, `plan`, `index`, `request` etc. are actual successful emitted equations/branch observations with the displayed arguments. They are derived in the primary raw theorem. `owners` is the compatibility projection of adopted EntryOwner. Address helper `a`/`b` are already-proved address outputs in a deterministic computation lemma, never root/runtime assumptions. Withdrawal helpers' `withdrawal` is exactly the selected-event predicate Withdrawal1. The equality theorems' shared `nf`, same `pool`, `scope` (same master) or `samePool`/`sameDeployment` are the brief's same-request-nullifier/same-authenticated-scope preconditions. They do not contain marker-key equality, admission or persistence. The authenticated wrapper's loader/request equations identify which public fields are being compared, and authenticate them using the actual accepted loader. No amount-positive premise is used.

RuntimeAtomic6, System funding-owner and RuntimeOwnerChange8 remain ADOPTED and reused by citation; this successful-scope/source item does not unnecessarily assume them anew. SPL-LEGACY-EXEC21 and NULLIFIER-BIND-1 remain adopted; no new runtime/cryptographic trust kind, axiom, PlatformWord64, model modification or second execution carrier is introduced.

## Reused receipts and validation

Cite unchanged STATE r1 `terminal_admission`/classifier, r2 `terminal_marker_last_write`, r6 RuntimeFaithfulPool6/RuntimeAtomic6/failed preservation, r7 verifier fold, r9 `marker_address_is_seeded9`/terminal WRITE bounds, r10 `AspisStateSystemFundingGap10` (funding clause now ADOPTED), r11 payer/vault exclusions and EntryOwner bridges. Their X21 evidence is STATE-REKEY-X21-20261117 and REKEY-X21-20261117-round2, retained via ROUND8-REUSE. Original STATE-ROUND1..11 and STATE-ROUND11-STATEMENTS remain the authoritative statements; stale pending statuses are superseded by the owner adoption.

Round 8: `STATE-RAW-r8-AspisStateRawPoolScope8-1794999653038033000`, ROUND8-COMPILES/FINAL; endpoint codec and marker-account join retained there. P1-ACC: `AspisMarkerOwner35X21`, `MarkerOwner35.root_marker_size`, `P1-ACC-r36-marker-x21-1` / P1-ACC-ROUND36-COMPILES.json, owner **AND 208**. SDK bytes and authentication helpers retain the REKEY-X21 round6 receipt chain and inherited source/object hashes. NULLIFIER rounds 1–3 / `PublishedNullifier.returned_nullifier_model` are cited, not redone or silently promoted to F9. VAULT-CONS rounds 13–17 / AspisVaultSequenceSolvency17 / `VAULT-CONS-r17-sequence-01` supply the accepted raw/endpoint method and unchanged solvency result, not a marker invariant premise.

The newer VAULT-CONS record's “Compiler-class evidence: R3A measurement LANDED” supersedes round 8's historical “owed” caveat: lane F2-R3A reports 354/354 agreement at pin 25693841f3e, ELF 9bfa408a…, comprising 327 head80 inputs, 9 checkpoints and 18 withdrawals. This measurement is cited, not rerun or treated as universal formal equivalence. Deployment instantiation remains out of scope.

Six final exact-source modules compile exit 0 in X21; all 13 distinct launched snapshots are retained. Final integration audit has 12 theorem audits and 72 mapped pinned externals, with no forbidden/unmapped axiom. Accepted logical axioms are propext, Classical.choice and Quot.sound; each emitted external's trust row is individually listed in AXIOMS. No final warnings/errors, no new global axioms, no raised limits. The initial address comparison proof was replaced by the already-proved `key_eq_of_ne_false`; no external behavior was inferred without its contract. An initial source inversion selected the adjacent withdrawal planner equation; it was corrected to use the actual marker planner equation. Reserved-name and request-case elaboration errors are retained as distinct failed snapshots; none is credited. The final audit was extended for the added explicit authentication helper, so its second launch has changed source, not an unchanged rerun.

Every launch checked HOLD immediately beforehand and used a unique serial `FV_CAP_G=8 bash W/fv_slot.sh ... 60 env LEAN_PATH=... lean -j1 -M7000 -DElab.async=false` scope: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Full commands, source revision, hashes, stdout/axioms, wall/RSS/swaps and cap evidence are in COMPILES. F6 itself: exit 0, wall **0:02.40**, peak **4,716,604 KiB**, **0 swaps**. FINAL lists all other exact metrics. No memory kill, limit increase, scope overlap, package replay, Aeneas/SBF/Rust build, or unchanged-source gate ran.

REUSE rechecks 1,481 inherited fingerprints, including X21 emission bytes and accepted round-8 objects, and hashes the six new objects. Required path order: W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : W/p0/sraw/objs-x21 : env/x21/lean_path_joint.txt. Pin **25693841f3e**, Pool emission **4d5140e0925**. No retired emitted/model object roots, copied object tree or write to another lane. The inherited Aeneas library root x20/aeneas-objs is part of the binding X21 path, not a retired Pool/model overlay. Focused cached validation is not a coherent release replay.

Landing review is run on the committed proof landing and retained in ROUND9-LANDING. Pool-dependent credit requires and has exact X21 receipts. No wallet/key operation, key cleanup, Rust/emission/model change, deployment or external messaging occurred.

## Handoff

F6 has no remaining composition blocker under the listed adopted boundaries and accepted F2 precondition. Ran six final X21 module checks/12 axiom audits; reused accepted gates and hash-matching caches, zero unchanged-source launches. Next deliverable: **F7**, foreign raw-tree traversal with nested-Pool outcome handling on the same complete trace. F8 sequence induction and F9 request/public/model nullifier join remain. **Out of scope: RR; privacy; the deployment observation. Status: target not yet established.**

Landing review on proof commit **c046bee495c** completed **exit 0**. [ROUND9-LANDING](STATE-RAW-ROUND9-LANDING.txt) reports conflict-free trial merge, allowed paths only, the requested lane-record append as the sole non-add change, no unsound constructs or raised limits, six of six exact-source clean compile receipts, and six of six X21 credits. Historical failed-snapshot sorryAx output is retained in COMPILES and absent from every final source/audit. The subsequent evidence-only commit adds this note and the landing output; no Lean source or proof changed after the reviewed commit.
