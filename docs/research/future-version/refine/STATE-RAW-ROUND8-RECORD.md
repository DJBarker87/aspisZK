# STATE-RAW round 8 — F5, one raw Pool scope

18 November 2026. Branch `aspis/state-raw-20261118`. **F5 is established conditionally. Status: target not yet established.**

The one deliverable is `AspisRefine.State.RawPool8.f5_same_frame8`, [AspisStateRawPoolScope8.lean:16](../lean/refine/AspisStateRawPoolScope8.lean#L16). It uses the round-1 `Recorded1` unchanged. All source files and evidence files are additions; the requested Round 8 append to STATE-RAW-20261118.md is the only existing-file edit. No Rust, model, emission, Aeneas library or existing contract was modified. First fetched origin, then fast-forward merged `origin/future-version`, `d65d02495fc` → `41c8f2015b83f7f3f663235abe7ec389d3fd6837`.

## Exact scope and statement

[STATEMENTS](STATE-RAW-ROUND8-STATEMENTS.md) contains every complete elaborated signature, every source proof and file:line ledger. In particular the final signature is printed without ellipses. [COMPILES](STATE-RAW-ROUND8-COMPILES.json) retains every launched snapshot, hash, revision, command, literal LEAN_PATH, exit, timing, RSS, swap, cgroup evidence and audit output. [FINAL](STATE-RAW-ROUND8-FINAL.json) selects the byte-matching final sources.

For the SAME raw constructor

```lean
root = Execution21.call ix accounts signers before after true body
```

with `ix.program_id = pool`, the theorem concludes:

1. `exec ix before = some after` from completeness of this same raw tree.
2. `∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf`.
3. If this instruction's actual first four bytes are ASQ8 `[65,83,81,56]`, there **exist** the actual loader inputs, spend-layout plan, accounts-slice marker AccountInfo and request nullifier, with all four emitted equations and `Recorded1 pool after account.key nf`. Moreover **every** tuple satisfying those same source-selection equations has that endpoint record. The existential prevents omitted-selection vacuity; the universal prevents substituting a different account or nullifier. Private-transfer and withdrawal branches, including zero-amount withdrawals, are covered.

`Recorded1` means Pool owner, emitted zero test = false, exactly 208 physical bytes, and successful emitted marker decoding with the SAME native request nullifier. It does not claim lamports equality. No source success, handler-success witness, computed log, marker-preservation field, prefix invariant, new-marker size or codec-correctness premise is supplied to the final theorem. Those are outputs of the proof. All handler source equations are derived from this raw frame's adopted outcome instance.

This is a conditional source-to-runtime scope composition, not a sequence, nullifier-uniqueness, note-binding, campaign or release theorem. It does not assert that the source-computed CPI log equals the raw child list. The Pool scope is summarized **once** by `RuntimeFaithfulPool6` on its own physical endpoint; `body` is never recursively inspected. All primitive interpretations `u/s/v/w` stay identical through the source folds and endpoint. The ASQ8 `RuntimeFaithful31` instance needed by the unchanged P1-ACC theorem is **derived** from the same endpoint and determinism of that exact successful `run`, rather than taken as another endpoint/observation assumption.

## Composition and theorem ledger

The full 55-theorem ledger in STATEMENTS includes complete statements and source line numbers. The following classification applies to every declaration in each group; none of the helper groups alone asserts F5.

| New source / declarations | Establishes | Does not establish alone |
| --- | --- | --- |
| `AspisStateRawCpiSource8`: `append_good8`, seven `invoke_*good8` primitives, `safe_create_pda8` | Source-log preservation of builder provenance or non-writability of one key; actual logging appends retained, including returned errors | Physical fields, emitted success or complete-handler preservation |
| `AspisStateRawCpiHelpers8`: eight `safe_*` helpers | The same source property through unseeded/seeded creation and preparation helpers, including all eight initialization lanes | Physical effects, funding balances or final marker state |
| `AspisStateRawCpiInitialize8`: two `safe_*` helpers | Exact AS8I vault initializer writable footprint and assembly with the creation log | Vault exclusion from an arbitrary unvalidated account; physical effect |
| `AspisStateRawCpiShapes8`: nine shape/append/map results plus deposit-settlement helper | AS8I/AS8C/AS8D source CPI shapes; deposit's actual accepted transfer planner excludes old markers via STATE r9 | Source-log/raw-child correspondence or a whole-root invariant as a premise |
| `AspisStateRawCpiTerminal8`: `scope_of_good8`, `scope_append8`, `scope_pool8`, `scope_root8`, `terminal_scope8` | ASQ8 preparation, actual readonly verifier, actual optional settlement and required WRITEs; source withdrawal writable exclusion from r9 | Physical preservation without the primitive rows and checked bounds |
| `RuntimeCpi_poolReadonly8`: `readonly8_of_existing16` | Logical adapter from unchanged adopted `RuntimeCpi.readonly16` on unsigned and seed-indexed signed interpretations | Any emitted success, source exclusion or whole-handler result |
| `AspisStateRawPoolFields8`: `all_source_scope8`, `system_program_ne_pool8`, `cpi_fields8`, `fold_fields8`, `recorded_of_fields8` | Derives every actual handler's shape; System builder identities; primitive owner/data preservation; inductive source-fold preservation; exact Recorded1 transport | Raw endpoint linkage, new marker or sequence induction |
| `AspisStateRawPoolOld8`: `old_same_frame8` | F3/F4 plus that fold on one successful raw Pool scope, preserving every old Recorded1 | New marker or histories between scopes |
| `AspisStateRawDispatch8`: `terminal_dispatch8` | Actual ASQ8 byte prefix selects the actual terminal `run` on the SAME data/accounts/log | A fabricated handler-success premise or physical endpoint |
| `AspisStateRawMarkerWire8`: `encode_validated8`, `validated_digests8`, `encode_wire8` | Successful emitted marker encoder validates its input and writes the symbolic fixed-block wire layout; canonical digests are derived | Physical write/ownership or model-nullifier equality |
| `AspisStateRawMarkerCodec8`: `decode_wire8`, `wire_nonzero8`, `marker_codec8` | Emitted decoder roundtrip and nonzero output for every successful emitted marker encoding | Physical endpoint, marker address identity or cross-Pool uniqueness |
| `AspisStateRawMarkerSource8`: `source_image8`, `run_image8`, `same_last8`, `writes_last8`, `source_last8` | Actual loader/layout/encoded-image provenance AND actual final source-log WRITE, with request nullifier coherence | Raw-child matching or a separately assumed physical size |
| `AspisStateRawMarkerEndpoint8`: `new_endpoint8` | P1-ACC's owner/208 result joined by equality of the final record in the SAME computed log, STATE's last-write result and emitted codec; selected marker records exact request nullifier | Sequence persistence or same-note binding |
| `AspisStateRawPoolScope8`: `f5_same_frame8` | The ONE requested F5 conjunction, on one complete raw Pool scope | F6 address identity, F7 foreign traversal, F8 sequence induction, F9 model join or release security |
| `AspisStateRawPoolAudit8` | Integration import, all 55 full signatures/axiom audits and printed target/contract definitions | A replay of imported accepted sources or their physical instantiation |

The source shape predicates `SafeIx8`, `GoodLog8`, `GoodEntries8`, `GoodScope8` contain builder/non-writable facts, not AccountCopy/Recorded1 preservation. They are helper conclusions derived by monadic inversion. The final theorem takes none of them as a hypothesis. Its direct-WRITE bounds and exclusions are **reused F3/F4 outputs**, including both root-page append WRITEs and ASQ8's own REQUIRED last marker WRITE. Its System handling needs only owner/data, so the already adopted `poolForeign12` projection suffices; payer lamports may change. There is no inferred whole-AccountCopy equality for such CPIs.

`source_last8` reuses STATE r2 `terminal_marker_last_write` for the SAME loader/request nullifier provenance. It additionally derives the layout planner and exact last log record, which the old theorem's statement deliberately did not expose. Equality of the final records identifies the same account and marker image as P1-ACC; no inference from coincident account names or independent existential witnesses is made. The actual immediate predecessor's 208 length comes from P1-ACC, and `marker_last_write` applies at that predecessor. Neither an endpoint size nor a decoder result is assumed.

## Every final-theorem assertion hypothesis

Data arguments are arbitrary typed values: raw instruction/accounts/signers/body, physical states, primitive interpretations, raw write/exec interpretations, SDK execution functions, verifier acceptance predicate/response and selected Pool/System keys. `VerifierAccepts` is the existing P1-ACC verifier-invocation parameter, not a marker or acceptance assertion. No PlatformWord64 premise is added.

| Binder(s) | Exact boundary / justification |
| --- | --- |
| `program` | `ix.program_id = pool`, selecting the raw Pool scope; source input is `accounts` and `ix.data.slice` FROM that constructor |
| `complete` | Unchanged `RUNTIME_CUSTODY21.traceComplete6 writes exec root root`; same raw tree on both sides, no observation transport |
| `outcome` | Unchanged round-4 `RuntimePoolOutcome3 pool root`, adopted compiler/translation-class instance: raw successful Pool execution supplies emitted processor success and computed source log on those same inputs |
| `faithful` | Unchanged adopted `RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w root`; source success/log and endpoint all share this raw scope |
| `entryOwner` | Unchanged ADOPTED `EntryOwner accounts root`; applied only at actual indexed entry accounts. STATE r11's bridge supplies the old orientation |
| `borrow` | Unchanged `S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref)` at this scope's entry; no second/stage snapshot is imposed |
| `eqRow`, `clone` | Existing SDK Pubkey byte equality and successful AccountInfo clone identity rows |
| `builders`, `metas`, `createMeta`, `allocateMeta`, `assignMeta`, `transfer` | Existing SDK instruction writable-set constructors; exact definitions inherited through F3/F4 |
| `createExecute`, `createBoundary`, `createFrame`, `createVisible` | Existing signed-copy-one execution, wrapper equality, non-writable frame and copied-state visibility, on this same `s` |
| `ur`, `sr`, `ownerFrame`, `ownerVisible`, `unsignedCopy` | Existing raw invoke and owner/unsigned-copy-wrapper frames and returned-copy visibility; retained unchanged from F3 |
| `verifierBoundary`, `verifierFrame` | Existing return-data and readonly form-6 boundary for `verifierInvocation VerifierAccepts response`, with the same `v`; P1-ACC's existing parameterization |
| `tokenExecute`, `tokenBoundary`, `tokenFrame` | Existing signed-copy-two execution/wrapper equality/non-writable frame on the same `s` |
| `writeBoundary` | Existing `AccountWriteBoundary.poolWriteData w`; F3 supplies each actual predecessor's success/range/length bounds, F4 the old-marker key exclusion |
| `systemBuilders` | Unchanged `Handlers12.SystemBuilders12`: seven System builder program-identity rows plus the existing System/legacy-Token distinct SDK row. No account/marker property occurs in it |
| `foreign` | Unchanged ADOPTED `RUNTIME_CUSTODY21.poolForeign12 u s`, from VAULT-CONFIG r12: an instruction whose executing program differs from the selected account owner preserves its owner/full data, including rejected invocation effects |
| `unsignedReadonly`, `signedReadonly`, `verifierReadonly` | Unchanged ADOPTED `RuntimeCpi.readonly16` (VAULT-CONS r16) at `u`, every seed-specialized `s`, and `v`: non-writable accounts are untouched, including rejected calls. `poolReadonly8` is derived by `readonly8_of_existing16`; it is NOT an additional final hypothesis or trust kind |
| `systemId`, `poolDistinct` | Existing F2 domain: `system_program.id = .ok system` and `pool ≠ system`. The latter remains the explicit selected-program precondition accepted in round 4; it is not inferred from token ≠ system or a nonexistent Pool declare-id. No Pool/Token inequality is assumed |
| `sliceEq`, `sliceNe` | Existing CoreArraySliceOps/HM-D byte slice/array contracts. The new Eq file is the Pool-qualified instance parallel to the existing Pool Ne / verifier Eq files: `eq s a = ok (decide (s.val = a.val))`. It supplies byte equality ONLY, not ASQ8 dispatch. Ne is unchanged; the emitted marker decoder consumes it |

These are adopted runtime/compiler/SDK boundaries and the brief's named F2 precondition, not a new whole-handler trust assumption. The two new contract files introduce no global axiom. The `poolReadonly8` adapter is logically discharged from existing `readonly16` instances. Pool slice Eq is the existing standard-library row's exact Pool namespace instance; its source contract is Rust nightly-2026-09-17 `library/core/src/array/equality.rs:43–67`, as cited in the parallel existing contract files. It is required because emitted Pool dispatch uses opaque `eq`, while its marker decoder uses opaque `ne`.

RuntimeAtomic6, System funding-owner and RuntimeOwnerChange8 retain their OWNER-ADOPTED statuses. They are available and cited, not assumed/reproved unnecessarily by this successful Pool-scope item: no failed transaction, foreign raw atom induction or lamports/payer exclusion is needed here. SPL-LEGACY-EXEC21 and NULLIFIER-BIND-1 are unchanged. No SPL size-projection contract was introduced: actual source Token writable exclusions proved sufficient.

The compiler-class evidence caveat from round 4 remains: the measured Pool-ELF agreement is the d634ff96a62 result, 327/327. The R3A Pool ELF `9bfa408a…` remeasurement at pin `25693841f3e` is owed as the lead's separate deployment item. F5 does not instantiate that observation or present the old measurement as a measurement of the new ELF.

## Reused claims and receipts

No unchanged accepted gate was rerun.

- STATE-RAW round 4 outcome/F2: `STATE-RAW-ROUND4-COMPILES.json`, AXIOMS and REUSE. Round 6 F3: `STATE-RAW-ROUND6-COMPILES.json`/FINAL, `RawBounds6.f3_same_frame6`. Round 7 F4: `STATE-RAW-ROUND7-COMPILES.json`/FINAL, `RawTargets7.f4_same_frame7` and its accepted lead review.
- STATE r1 `terminal_admission`; r2 `terminal_marker_last_write`; r6 RuntimeFaithfulPool6/RuntimeAtomic6 and failed-transaction preservation; r7 `verifyTrace_fold7`; r9 `marker_address_is_seeded9`, `terminal_computed_write_bounds9` and parsed Token writable exclusions; r10 `AspisStateSystemFundingGap10` funding clause (ADOPTED); r11 payer exclusion, AS8I vault exclusion and EntryOwner bridges. Original STATE round 1–11 records and `STATE-ROUND11-STATEMENTS.md` retain their exact scope. Historical pending labels are superseded by the 18 November owner adoptions. Cite `STATE-REKEY-X21-20261117` and `REKEY-X21-20261117-round2` for their accepted X21 receipts.
- P1-ACC `AspisRefine.State.MarkerOwner35.root_marker_size`, `AspisMarkerOwner35X21.lean`, **`P1-ACC-r36-marker-x21-1`**, `P1-ACC-ROUND36-COMPILES.json`: root exit Pool ownership **AND** 208 length, plus immediate final-WRITE predecessor length. This theorem is directly applied by `new_endpoint8`.
- NULLIFIER rounds 1–3: same-note/nullifier direction under adopted NULLIFIER-BIND-1 and `PublishedNullifier.returned_nullifier_model`. These do not by themselves link the Pool's current request to a model extraction or prove sequence uniqueness; no such claim is made here.
- VAULT-CONS rounds 13–17: same raw complete trace and endpoint-cut method; `AspisVaultSequenceSolvency17`, `Sequence17.committed_sequence_solvency17`, receipt **`VAULT-CONS-r17-sequence-01`**. Its solvency result and operational domain are unchanged; no amount theorem was rerun or used as a marker-preservation premise.

[REUSE](STATE-RAW-ROUND8-REUSE.json) verifies 1,465 unchanged fingerprints. It includes all accepted round-7 fingerprints/direct objects and two newly needed references. The archived `AspisStateRawDesign1.olean` was found in the lane quarantine with SHA256 `91a02976…`, exactly the original `STATE-RAW-ROUND1-REUSE.json` design-02 hash; it is linked into the current overlay without recompilation. P1-ACC's owner/208 object is linked by reference from `W/p0/acc/objs-x21`, with matching r36 source SHA256 `b32e3ea4…` and object SHA256 `d88aa740…`. No object tree was copied and no existing source/object was edited or deleted.

## Validation, resource evidence and failed attempts

16 final exact-source modules compile exit 0 in X21; the new final audit imports the complete new closure. 55 new theorem axiom audits use only `propext`, `Classical.choice`, `Quot.sound` and 72 individually mapped pinned emission externals. AXIOMS maps each external to its existing trust row. No final admission, unknown axiom, new global axiom, raised proof limit or unchecked/native decision appears. Final outputs contain 65 non-fatal unused-tactic/unused-simp linter warnings, preserved rather than described as warning-free.

The final F5 attempt is `STATE-RAW-r8-AspisStateRawPoolScope8-1794999653038033000`: **exit 0, wall 0:02.47, peak RSS 4,715,948 KiB, swaps 0**. The integration/55-axiom audit is `STATE-RAW-r8-AspisStateRawPoolAudit8-1794999714230909000`: exit 0, wall 0:02.55, peak RSS 4,706,712 KiB, swaps 0. FINAL records every other target/hash/measurement; COMPILES includes its expanded command and source revision `41c8f2015b8…` plus exact source bytes. The largest final peak is 4,844,068 KiB, below the 8 GiB cap. Lane footprint is 269,172 KiB, below 3 GB.

Every launched compile checked HOLD and used `FV_CAP_G=8 bash W/fv_slot.sh <unique-attempt> 60 env LEAN_PATH=… lean -j1 -M7000 -DElab.async=false`; receipts record MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. The required path order is unchanged: `W/state-rekey/objs-x21`, `W/p0/rekey/objs-x21`, `W/p0/vault/objs-x21`, `W/p0/vcons/objs-x21`, `W/p0/sraw/objs-x21`, then `env/x21/lean_path_joint.txt` (`x21env/joint/out` before dependencies). No retired Lean object environment is used. Pin `25693841f3e`, Pool emission `4d5140e0925`, exact X21 Pool Funs/Types and verifier hashes are rechecked in REUSE.

All 37 launched distinct snapshots are retained, including failed local elaborations/imports. Zero duplicate `(target, source hash)` launches; zero unchanged-source gates. A broad initial encoder simplification hit the default recursion depth and was replaced by symbolic block splices with zero-list expansion disabled, without raising a limit. One intermediate validation-inversion tactic printed a native tactic `index out of bounds` diagnostic despite exit 0 and a three-logical-axiom kernel audit. It was replaced by explicit bind/Boolean inversion; the final source has no diagnostic/stderr and was compiled once. Decoder tag cases were split explicitly, with validation reused on the reconstructed payload. No memory kill or larger-cap retry occurred. A final one-line whitespace cleanup received its own byte-matching leaf compile; the unchanged integration/axiom audit was reused because the declarations and proofs were unchanged.

Two local SSH requests reset before remote preparation/launch. I issued the second request before the first request had reported completion; checking the host established that neither requested snapshot had created its round8 attempt directory, receipt or running Lean process. Thus **no capped scopes overlapped**. After the required wait, the not-yet-launched codec snapshot was submitted once successfully; the marker-source snapshot was improved before its later launch. This corrects the provisional progress message about recovering interrupted compile receipts: there were no launched compiles to recover. Sorted `scope_wall` intervals for all 37 actual scopes confirm zero overlapping pairs. Subsequent launches were strictly serial. These connection failures are not counted as compile attempts or hidden as successful receipts.

There was no package/manifest replay, Aeneas or SBF rebuild, Rust gate, deployment, wallet/key operation, key cleanup or external messaging. This is focused cached X21 validation, not a coherent release replay. `review_landing.py` is run on the committed landing below; Pool-dependent credit has byte-matching X21 receipts.

## Remaining work and handoff

F5 has no remaining composition blocker under the stated adopted boundaries and F2 precondition. F6's authenticated same-scope equal-nullifier/marker-address join and admission transport, F7's foreign raw-tree traversal, F8's ordered root/transaction/sequence invariant and F9's request/public/model nullifier join remain. The sequence and overall security target have not been established. **Out of scope: RR; privacy; the deployment observation.**

Handoff: proved all-handler old Recorded1 preservation and ASQ8 newly selected Recorded1 at one raw Pool scope endpoint, with the exact request nullifier. No whole-handler invariant was assumed. Ran 16 focused X21 compiles and 55 final audits; retained 37 distinct launched snapshots and reused 1,465 accepted fingerprints. Retained adopted runtime/compiler/SDK rows and explicit F2 Pool/System distinction; no new cryptographic or whole-scope trust assumption. Next deliverable is the remaining F6 raw marker admission/address join. Status: target not yet established.

Landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`, on proof commit `04a98641012`, **exit 0**. [LANDING](STATE-RAW-ROUND8-LANDING.txt) records a conflict-free trial merge, permitted paths only, the requested record append as the sole non-add change, no unsound constructs/raised limits, all 16 exact-source clean exit-0 receipts and all 16 credited in X21. The subsequent commit only retains this review output and this record note; no Lean source, proof, compiled artifact or hypothesis changes after the reviewed proof commit. Historical failed-snapshot admissions are retained in COMPILES and are absent from every final source/audit.
