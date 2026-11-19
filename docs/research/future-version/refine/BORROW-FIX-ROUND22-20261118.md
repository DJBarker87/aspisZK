Consumer: Layer 2, through `deposit_layer2_plug11`; withdrawal consumer `withdraw_layer2_with_debit22`.
withdrawal handler success holds relative to Closed and Obs, and Obs is consistent

# Round 22

The final deliverable is `AspisRefine.BorrowFix22.relative_whole_and_consistent22c`, [AspisWithdrawCoherentWitness22.lean:25](../lean/refine/AspisWithdrawCoherentWitness22.lean). It chooses one common 17-account tuple and all plain computation outputs before Obs, proves `ObsConsistent21 ∧ AllocationConsistent22` independently of Obs, and then derives actual handler success, all source stages, the WHOLE `WithdrawAntecedent18`, and checkpoint stored-bump CREATE returning account1 from the finite `Obs22`. Closed is precisely `Closed22c`, the thirteen computation targets listed below. This is a relative source-helper witness, not unconditional execution existence or a complete Layer 1 security theorem.

`WithdrawLayer1Statement22` preserves Statement18's antecedent and every old conclusion, and adds the exact registered verifier, instruction, readonly metas, call outcome, once-read return program and bytes, allocation and decode connection for the same source snapshots. `statement22_to18` and `withdraw_layer2_with_debit22` compile. Statement22 itself remains an unproved proposition. The separate verifier execution and its Layer 1 proof are not inferred from the bytes returned to this Pool invocation. No suspension is lifted.

## One tuple and ordered stages

`Accounts22` retains all supplied keys, data/lamport handles and rent epochs. It normalizes branch owners/flags, including registry7/entry8 owned by the chosen registry program, and verifier-checkpoint16 owned by verifier9. Keys remain distinct by the supplied domain. `FullImages22` supplies master384, checkpoint192, lane768, page8256, zero marker208, registry128, entry192, mint82, vault/destination165; authority14 is empty and other images retain supplied backgrounds. Request image320 plus four bump hints is the actual wire. Result image792 and next-lane768 are outputs of the named plain computations.

The same request is Withdrawal with profile/release/Pool bindings, master0, deployment and destination13. The master identity, checkpoint master/deployment/sequence1/anchor root, lane master/counter1, and root page's lane/root all agree. The checkpoint encoder's SAME image is decoded in load, and its SAME stored bump, master and sequence are used by CREATE to account1. The final theorem exposes that CREATE equation explicitly. No request/checkpoint binding is selected after Obs.

| Stage | Compiled theorem(s) | Exact result |
|---|---|---|
| load and provenance | `load_relative22`, `relative_prefix22` | actual load, bounded lane/output route, canonical root/frontier and lane counter image; same request/master/checkpoint images |
| layout | reused corrected `page_boundary20`, layout/selection results | SamePage, current page3, next-page hint0, actual page validation/retained root |
| marker and Token plan | reused `marker_address21`, `marker_relative21`, `token_plan21` | actual nullifier hash/seed/address, valid marker encoder and checked one-unit withdrawal instruction on roles11–15 |
| prepare | `relative_prefix22` using `prepare_from_plan21` | program-owned zero208 marker, sufficient rent/balance, payer/System precheck; actual preparation returns the selected marker/plan, unchanged runtime |
| registry and dispatch | `registry_auth21`, `dispatch22` | same registry128 and entry192, PDA/FIND/CREATE bindings, profile/release/binding; dispatch selects registered verifier9 and encoded request320 |
| verifier call and decode | `verifier_invoke22` | seven readonly metas, eight clone infos, ONE combined invoke/read observation returning verifier9 and exact result bytes; allocation and plain decoder tied to those bytes |
| terminal continuation | `continuation_values_final22c`, `verify_from_calls22` | plain result validation against SAME statement, afterstate index2, next-lane result and encodings, actual `verify_terminal_v1` success |
| settlement | reused `settle21` | signed Token call with SAME instruction, seeds, clones/copy indices0/2; vault1→0 and destination0→1; actual emitted delta validation |
| four writes | reused `writes21` | lane2 `[0,768)`, page3 root `[128,160)`, page3 filled `[56,58)` 2→3, marker4 `[0,208)` |
| handler | `handler_from_stages22`, `complete_observed22` | those stages in source order, SAME final return bytes, actual `process_pair_forest_terminal_with_runtime_v1` success |
| occurrence rows and whole antecedent | `witness_sites22`, `witness_runtime22`, `antecedent_from_source22` | exact reached successful root; readonly verifier frame; signed copy-data/amount and METAS unpassed Token frame; all four write rows; EntryData/Lamports/Owner, metadata, stack observations and complete `WithdrawAntecedent18` |

`WitnessRoot22` keeps arbitrary background physical state outside these accounts. Its first child is the readonly verifier call with pre=post, then the signed Token occurrence changes only vault12/destination13, then four exact splices. Source-site uniqueness identifies the displayed dispatch, plan, images and append with this SAME source execution. This does not require a supplied successful handler equation or an unproved physical-security conclusion.

## Counterexample, correction and continuation

The inherited `AuthenticatedLaneEncodingGoal18` is false on its own positive-index input domain. It allowed canonical frontier nodes without requiring inactive nodes to equal the fixed empty table. `BadLane22` has nonzero master, lane0, index2, canonical zero root and canonical frontier, with level0 chosen canonical but different from the actual empty node. The very first loop step returns false; the wrapper returns `StateHistoryMismatch`. No remaining nineteen frontier cells or hash recurrence is reduced.

`authenticated_lane_encoding_goal_false22` compiles the negation of the old target, using `bad_node22`, `bad_frontier_canonical22`, `bad_frontier_rejects22` and `bad_lane_rejects22`. Receipt `BFIX22-encoding-correction-03` exits0. This is a false computation target, not a two-site observation conflict or universal UNSATISFIABLE handler finding.

Work continued with the explicit corrected `AuthenticatedLanePositiveGoal22`: positive counter, canonical root/nodes, capacity and lane bounds, and `FrontierShape12` against the actual empty table. It remains a named computation target. The selected result uses index2 and the fixed empty frontier; `empty_frontier22` proves its canonicality and shape, and the next-lane computation preserves that shape. Thus `relative_whole_and_consistent22c` replaces the refuted premise without silently weakening it. The zero-index branch is outside this corrected target; its required root condition is not claimed discharged here.

The earlier `relative_whole_and_consistent22`, `continuation_values_final22`, `Closed22`, `ClosedValues22` and `ClosedContinuation22` are superseded diagnostic artifacts containing the old target. Their successful compiles are not positive witness evidence. `InvariantCanonicalGoal22` and its success-direction diagnostic helpers are also excluded from the final Closed package. The final proof uses provenance from `load_relative22` before Obs instead.

## Closed computations and all hypotheses

[Closed targets](BORROW-FIX-ROUND22-20261118-evidence/CLOSED-TARGETS.md) lists the opaque declarations reached by each exact target, audited individually in `BFIX22-audit-01`:

1. `WithdrawalRequestBoundedGoal18`;
2. `HintSplitGoal18`;
3. `CheckpointCodecGoal18`;
4. `InvariantFrontierGoal19`;
5. `MarkerEncodingGoal18`;
6. `MarkerPackGoal18`;
7. `RegistryImagesGoal21`;
8. `WithdrawalResultValidationGoal22`;
9. `NextLaneRowGoal18`;
10. `AuthenticatedLanePositiveGoal22`;
11. `ResultEncodingGoal18`;
12. `TerminalResultCodecGoal18`;
13. `WithdrawalWireTagGoal22`.

The first six are the accepted load/marker package, registry is the earlier plain codec target now consumed jointly, and the new continuation targets contain plain values/computations only. No successful Aspis runtime/helper or physical conclusion is a target member. The validator and next-lane targets explicitly take adopted Option-U64 equality; the row-relative codecs explicitly take adopted slice comparison. These thirteen targets remain open, so no unconditional satisfier is claimed.

POOL-HASH round2/3 facts are applied, with accepted receipts reused: master codec, corrected entry-lane codec and request domain, fixed empty table, initial tree, digest encoding, page image decoder, append bytes and root location. In particular the corrected POOL-HASH domain findings are preserved. No unchanged computation proof is replayed.

Every final joint hypothesis is visible in [STATEMENTS.md](BORROW-FIX-ROUND22-20261118-evidence/STATEMENTS.md). Full statements, all premises and proof bodies for all 35 new theorems are reproduced there; [THEOREMS.md](BORROW-FIX-ROUND22-20261118-evidence/THEOREMS.md) gives each file:line, scope and limits.

| Hypothesis family | Justification |
|---|---|
| `Fixed10` | unchanged adopted Pubkey equality/bytes/as_ref, slice equality, AccountMeta builders, Option/Result combinators, FIND/CREATE relation and U8 iterator projection; no universal SDK success inferred |
| `total : PubkeyBytesTotality14` | ADOPTED owner item12: turning an address into its32bytes never fails; selects the common key representations before Closed/Obs |
| `candidateC : poolOptionU64Eq18` | ADOPTED owner item14: optional whole-number equality never fails and gives the right answer; both reached sites compare some2 with some2 |
| injective supplied keys, data handles and guards | explicit supplied tuple/no-alias domain; owner item13 adopts distinct-address data and borrow separation, while the theorem keeps the supplied handle shape explicit |
| Pool≠Token; verifier9≠Pool and≠Token | selected separate-program execution domain for the root and its two child calls |
| raw6=System, raw15=Token | fixed role/program domain, retained by normalization |
| fourteen nonzero bindings | selected bytes for Pool/master/mint/Token/checkpoint/destination/lane/verifier plus deployment/registry/authority/binding/profile/release; exact list in final theorem |
| `hints.next_page = 0` | SamePage branch domain; current-page, authority and vault hints retain their exact stored-bump occurrences |
| thirteen Closed targets | explicitly authorized named computation boundary; no claim of their discharge |
| carried cell and clone rows | S2TrustedSdkBorrow, one interpretation for this Pool invocation, after cells are constructed |
| finite `Obs22` | one primitive SDK/runtime equation at each listed call site, detailed separately below |

All other parameters are plain bytes, bumps, supplied opaque handles and release/back functions, Rent/runtime, hash/digest observation values, slot, lamport interpretation, base account and background bank. No opaque inhabitant is fabricated and no `PlatformWord64` premise is used. Local helper equations in intermediate theorem signatures are precursors discharged by the final composition, not additional final witness assumptions.

The latest lead merge includes [owner decisions12–14](../OWNER-DECISIONS-20261118.md), adopting former candidates A, B and C. No further candidate row is needed or proposed. None of these adoptions asserts arbitrary allocation, hash, PDA or CPI success.

## Obs and independent consistency

[OBSERVATIONS.md](BORROW-FIX-ROUND22-20261118-evidence/OBSERVATIONS.md) explicitly lists every finite site family, arguments/results and adopted row. It includes the full borrow/deref and clone occurrence lists, constants/metadata, all FIND/CREATE pairs, marker SHA/UTF8/address/rent, ONE verifier invoke/read, separate allocation, signed Token settlement, four writes, root depth and Pool final return. The Token occurrence uses the adopted METAS-form `unpassedAccountsAt18`.

The final theorem proves the reused full `ObsConsistent21` table on the completed tuple and output values, plus allocation functionality/byte preservation, BEFORE assuming Obs. Equal arguments require equal full results, including backwards functions. The check covers own-cell assignments, all key aliases and inverse/zero relations, exact bump extension, ASCII identity, same returned bytes, both Option answers, metadata and singleton runtime tables. It is not the circular implication Obs→functionality. No compiled equal-arguments/different-required-results conflict is found for this supplied domain.

## Exact verifier observation and consumer

The registered verifier is read from entry8's SAME borrowed image and decoded entry. `VerifierConclusion22` exposes `dispatch.selected_verifier = a9.key`, its32bytes equal to `entry.verifier_program`, instruction program equal to that selected key, instruction data equal to the encoded dispatch request, and the full ordered seven readonly metas `[10,0,1,2,7,8,16]`. The supplied info list also includes executable verifier9.

ONE `invoke_for_return_data_v1` equation records outcome `ok (Ok (some (reported,returnedBytes)))`; `reported = dispatch.selected_verifier` is part of the conclusion. The wrapper's return-data read is taken once at that occurrence. Separate allocation returns the exact bytes that the Pool decodes, and the statement exposes both equations. There is no second read and no assertion about why the verifier returned those bytes.

`WithdrawLayer1Statement22` leaves the old proposition untouched. `statement22_to18` projects its unchanged conclusions; `withdraw_layer2_with_debit22` reuses the old withdrawal consumer with all transaction preprocessing, sole-root census, commitment, threading and receipt assembly premises explicit. It concludes the same PhysicalTransaction, Layer2 inequality and strict debit, CONDITIONALLY on Statement22. Joining the Pool and verifier executions through RuntimeCpi/RuntimeReturnData remains a Layer2 premise per payment; this round does not establish that join.

Deposit `WritePhysicalAdmission16` and the complete deposit joint witness remain the accepted round18 results `write_physical_admission17m` and `relative_whole_and_consistent17m`. Receipts `BFIX18-metas-admission-03` (source `6b1cb5c64bf003cb224369012707b2562aedf08a80a2109e99a6b25e18b4d6d8`) and `BFIX18-deposit-joint-06` (`316a0acd2cf995e54ccaf2378b6b2121544a0f4984402e5198a54ed5f9c65b2b`) are reused from [round18 COMPILES.json](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json). Their closures are printed together with the corrected withdrawal witness and new consumer in the one final audit; their unchanged sources are not recompiled.

## Validation and remaining work

Merged origin/future-version first at `2e288eb4214`, and then lead updates in `65b68c51542`. The later merge changes unrelated RR records/modules, owner adoptions and public receipt artifacts, not this compiled dependency closure. X21 pin `25693841f3e`; installed Pool Funs SHA256 `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8` rechecked. The existing runner and reference links were reused. The ordered relative [LEAN-PATH.txt](BORROW-FIX-ROUND22-20261118-evidence/LEAN-PATH.txt) starts with this lane's X21 overlay, then read-only overlays and X21 roots; SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`.

[COMPILES.json](BORROW-FIX-ROUND22-20261118-evidence/COMPILES.json) contains 49 short attempt receipts. All 20 final exact source hashes have clean exit-zero evidence. All 35 new theorems have printed axioms; the 62 printed audits include the final joint consumer/target audit. [AXIOMS.md](BORROW-FIX-ROUND22-20261118-evidence/AXIOMS.md) maps every printed external individually. Final closures contain only permitted logical axioms and pinned emitted externals. Historical unsuccessful elaborations are not proofs.

| Final module | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisWithdrawAntecedent22.lean | BFIX22-antecedent-05 | 0 | 0:01.76 | 4762580 |
| AspisWithdrawAudit22.lean | BFIX22-audit-01 | 0 | 0:01.50 | 4744752 |
| AspisWithdrawCoherentValues22.lean | BFIX22-coherent-values-01 | 0 | 0:01.61 | 4757368 |
| AspisWithdrawCoherentWitness22.lean | BFIX22-coherent-joint-01 | 0 | 0:16.81 | 5041364 |
| AspisWithdrawComplete22.lean | BFIX22-complete-03 | 0 | 0:02.13 | 4782540 |
| AspisWithdrawContinuationGoals22.lean | BFIX22-continuation-values-01 | 0 | 0:01.78 | 4758488 |
| AspisWithdrawDispatch22.lean | BFIX22-dispatch-04 | 0 | 0:01.78 | 4762648 |
| AspisWithdrawEncodingCorrection22.lean | BFIX22-encoding-correction-03 | 0 | 0:01.88 | 4767860 |
| AspisWithdrawLayer1Statement22.lean | BFIX22-statement-02 | 0 | 0:01.78 | 4761232 |
| AspisWithdrawLayer2Plug22.lean | BFIX22-plug-02 | 0 | 0:01.59 | 4748708 |
| AspisWithdrawLoad22.lean | BFIX22-load-01 | 0 | 0:02.43 | 4783232 |
| AspisWithdrawLoadFacts22.lean | BFIX22-load-facts-03 | 0 | 0:03.69 | 4807320 |
| AspisWithdrawObservations22.lean | BFIX22-observations-01 | 0 | 0:01.54 | 4754128 |
| AspisWithdrawPhysical22.lean | BFIX22-physical-04 | 0 | 0:01.77 | 4765480 |
| AspisWithdrawPureValues22.lean | BFIX22-pure-values-02 | 0 | 0:01.57 | 4757812 |
| AspisWithdrawRelativePrefix22.lean | BFIX22-prefix-02 | 0 | 0:02.54 | 4799280 |
| AspisWithdrawRelativeWitness22.lean | BFIX22-joint-03 | 0 | 0:16.38 | 5047684 |
| AspisWithdrawRoot22.lean | BFIX22-root-02 | 0 | 0:01.67 | 4767524 |
| AspisWithdrawVerifierInvoke22.lean | BFIX22-invoke-04 | 0 | 0:01.87 | 4761272 |
| AspisWithdrawVerify22.lean | BFIX22-verify-04 | 0 | 0:02.22 | 4766280 |

Every launch checked HOLD absent and used a fresh attempt name, one capped scope at a time: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0; all reported swap values are zero. The final corrected joint witness exits0 in 16.81 seconds at 5,041,364 KiB peak RSS; the combined audit exits0 in 1.50 seconds at 4,744,752 KiB. Raw logs remain on the build host under the lane's `receipts/<attempt>/`. No unchanged successful compile or package/full-manifest regression was repeated. Local failures were elaboration/rewrite issues followed by source changes; no memory kill or reboot-interrupted attempt is classified as a failed proof.

The two joint composition declarations each have a declaration-scoped maxHeartbeats 400000 setting, with the source reason that they compose thirteen symbolic targets and 17-account tables without concrete hash/tree/recurrence reduction. Their transparency options are also scoped to those declarations. The first joint attempt's heartbeat exhaustion was followed by the scoped source change; no memory cap was raised. No file-level raised resource limit is used.

Read the governing AGENTS instructions, the requested round10–21 lead reviews, round10–14 records and Lean sources, all three POOL-HASH reviews/round3 and round12 EXTERNAL-SITES. No Rust, emitted source, Aeneas/library or old Lean source was edited. All proof/evidence files are additions; the expressly requested Round22 append is the only earlier-record edit. Mac free space was checked before every merge and commit and remained above 160 GiB. No wallet/key, balance or authority operation ran; no deployment, runtime or heavy arithmetic regression ran.

Remaining work: discharge the thirteen named Closed computations, prove the complete withdrawal Layer1 proposition clause by clause, and join with the verifier's separate Layer1 through the explicit per-payment runtime premise. The relative joint satisfier and exact observation conclusion are available for that review. The old false canonical-only target must not be reused.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted; only lead review of a COMPLETE Layer1 theorem plus its joint satisfier can lift it.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND22-20261118-evidence/LANDING.json).
