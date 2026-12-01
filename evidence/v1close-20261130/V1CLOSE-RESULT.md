Added modules 184; clean replay 184 of 184 green; audit baseline_public, simulator, two-witness, 100-bit and fixed payment green; generic axioms propext, Classical.choice, Quot.sound; fixed payment adds named translated-library constants; tip: HEAD.

## v1close5: clean replay and landing audit complete

The official closure check of `V1LandingAudit.lean` at 956e2bdcac0 returned:

```text
commit 956e2bdcac0: roots 1, closure modules found 4581
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 4
```

The four existing archival collisions are BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy; the existing selected bindings remain LEAD TO CONFIRM. Manifest and ledger contain the same 184 path/hash pairs, all successful; maximum replay RSS 4,903,600 KiB, all swap-out counts zero.

The clean audit `V1LandingAudit.lean` exited 0 in 5.59 seconds, peak RSS 4,887,376 KiB, swap-out count 0, source revision 4c586815264; `AUDIT-LEDGER.tsv` records its source hash. All five printed statements and their exact axioms are in FOR-THE-LANDING-LEAD.md. Generic declarations use propext, Classical.choice and Quot.sound; the pinned instance also uses the explicitly listed translated-library constants. The three inherited platform/library propositions remain explicit. The audit uses the same clean objects, published selection objects and pinned external roots as the replay.

## v1close5: clean replay collected

All 184 entries in LEDGER-REPLAY.tsv exited 0 at source revision 4c586815264; the DONE marker is present. The clean landing audit is the next step. The audit runner now reads the replacement ledger, copies the hash-checked audit source into the existing source root and uses turn.sh admission without the superseded reservation gate.

## v1close4: clean replay restarted

The lead's 02:40 UTC update supersedes the old reservation gate. The waiting controller was stopped; its ledger and object directory were empty. The replacement `tools/clean_delta_parallel.py` schedules up to three dependency-ready targets, each admitted through `turn.sh` with 5G high, 6G max and swap disabled; it pauses for disk below 64 GiB. It uses the same fresh object directory, frozen source revision `4c586815264`, selection objects and pinned external libraries only. Controller revision `c46b0fd935f`. At the first snapshot, four modules had completed successfully, with further work in flight. `DONE` marks complete success; `FAILED-copy` marks failure.

The first replacement tried three modules and exited 1 before elaboration because Lean resolved source symlinks outside its root. The failures are recorded in `REPLAY-RUNNER-FAILURES.tsv`. The corrected runner copies hash-checked source files into a new source root, without copying any objects; all three affected modules subsequently exited 0. The failed ledger remains on the host, separate from `LEDGER-REPLAY.tsv`. No memory or timeout failure was retried.

On collection, use `LEDGER-REPLAY.tsv`, not the old failed `LEDGER.tsv`. The existing landing-audit script assumes the old ledger and symlink root and retains the superseded admission gate: correct those runner issues before running the audit, preserve the same object and selected/external paths, and do not repeat a failed compile unchanged. The audit source and five printed statements remain pending.

## v1close3 continuation round 1 (current status)

The original controller is still alive at its first admission gate. Its latest waiting receipt records 54,760,833,024 bytes of aggregate reservations and 223,238,754,304 bytes free disk; previously recorded physical RAM is 66,698,653,696 bytes. The replay ledger and object directory remain empty; no Lean invocation has started. The required 6 GiB reservation and 12 GiB OS/control reserve remain enforced. No duplicate controller was started. The clean audit and landing statements depend on the replay; follow CONTINUE-V1CLOSE2.md.

## v1close3 continuation (current status)

The existing controller remains alive at its first admission gate. Its latest waiting receipt records 67,645,734,912 bytes of aggregate reservations and 223,274,713,088 bytes free disk; physical RAM previously recorded is 66,698,653,696 bytes. The replay ledger is empty and no Lean invocation has started. The required 6 GiB reservation and 12 GiB OS/control reserve remain enforced. No duplicate controller was started. The clean audit and landing statements await the replay; follow CONTINUE-V1CLOSE2.md.

## v1close2 continuation round 3 (current status)

The original controller is alive at its first admission gate. Its latest waiting receipt records 89,120,571,392 bytes of aggregate reservations and 224,160,948,224 bytes free disk; the prior recorded physical RAM is 66,698,653,696 bytes. The replay ledger and fresh object directory remain empty, so no Lean compilation has started. The admission log records a transient process-disappearance message from the shared turn script; the controller remains alive. Keep the 6 GiB admission gate and 12 GiB OS/control reserve intact; do not launch a duplicate or act on other lanes. Follow CONTINUE-V1CLOSE2.md to collect the replay and run the clean audit when resources permit.

## v1close2 continuation round 2 (current status)

The original controller remains alive at its first admission gate. Its latest receipt reports 84,825,604,096 bytes of aggregate reservations against 66,698,653,696 bytes of physical RAM, with 224,058,728,448 bytes free disk at that receipt. The clean replay ledger and object directory remain empty; no Lean invocation has started. The 6 GiB scope cannot be admitted while preserving the required 12 GiB OS/control reserve. No duplicate controller was launched and the gate remains intact. Follow CONTINUE-V1CLOSE2.md and inspect the existing controller and receipts before taking the next step.

## v1close2 continuation round 1 (current status)

The existing controller is alive and remains at its first resource admission gate; the replay ledger has no completed rows and no Lean invocation has started. Its latest recorded aggregate scope reservation is 89,120,571,392 bytes against 66,698,653,696 bytes of physical RAM; free disk is 224,090,169,344 bytes. The required 6 GiB reservation cannot safely be admitted while leaving 12 GiB for the OS and control path. No duplicate controller was started, no other lane was touched, and the gate remains intact. Continue by checking the existing controller and its receipts as described in CONTINUE-V1CLOSE2.md.

## v1close2 initial handoff

The lead authorized a separate selection-relative replay. MANIFEST-ADD-V1-66.tsv contains 184 modules in the previous closure order: 142 authored, 39 carried, and three earlier audit modules. SELECTION-CONFLICTS.tsv has no rows; all selected closure hashes match the published selection. IMPORT-FIXES.tsv has no rows. The new audit source uses fully qualified names and no `open`; it has not yet been compiled.

At source revision 4c586815264, all 184 manifest hashes passed host preflight. The clean-v1close2-r1 controller uses a fresh objects directory, the published unified objects, and pinned external libraries, without lane objects. It is waiting before its first Lean invocation because aggregate host reservations were 78,383,153,152 bytes against 66,698,653,696 bytes physical RAM. Its gate requires the requested 6 GiB reservation to leave 12 GiB for the OS and control path; free disk was 224,117,223,424 bytes. The controller remains running and will proceed only when safe. No replay compilation or clean audit is claimed. CONTINUE-V1CLOSE2.md records the remaining work.

The historical report below predates this ruling; its pending-budget language is superseded by the authorization and status above.


## Current result and sole unfinished step

Round 6 completes A–D. All 142 current authored Lean files have matching successful source-hash receipts, and the 39 carried ms-carriers files match their pinned provenance/reused receipts. The three requested original-record headlines are in V1PrivacyHeadlines. The fixed full-publication payment instance is in V1PinnedPrivacy, with full native/simulator decoding and both old leak controls checked at the new boundary. V1Round6Axioms audits all final declarations.

E is the sole unfinished deliverable. The selected import-closed source manifest contains 4609 modules. Its source hashes pass locally and on the build host; no clean-replay object directory or Lean process has been started. The final replay requires 4609 additional module compilations, while only 14 remain under the literal 300-compilation job cap. LEAD RULING REQUIRED: confirm whether the 300 cap covers focused attempts, with the final clean replay counted separately, or provide a larger total cap. This question was sent during the round; no reply has been received. A cached replay would not meet E and is not being substituted. This is a real budget ruling, not a mathematical blocker or context-length handoff.

The manifest, staged sources, hash preflight and replay driver are ready. No proof target needs another focused compilation. The next action after the budget ruling is ONE replay from the frozen sources in a fresh empty object directory, with safe resource admission. CONTINUE.md records the exact command and resource conditions.

## A: dependency finding

DEPENDENCY.md was committed before the first compile. At the unrestricted interface, sourceGates32/gates42 reads s.arith4.extraMaskOk, and render32 preserves its refusal/publication decision. Setting it to `fun _ => !secret` gives the smallest surviving private-closure read. V1Dependency contains the pure rendering control; the audit's AuditRetryHeadline retains an application of all twenty old headline premises with the secret-capturing guard. This refutes the unrestricted public-only sentence. It is not a counterexample to the pinned Payment guards.

The second accepted control uses publish0 closing over a secret bit. This is an external argument, not a call-record field. A common fixed protocol function excludes changing that closure between witnesses. No pinned-protocol leaking execution is asserted. The earlier noRole/oneRole control illustrates the role-cover issue but is not itself an Aspis execution.

## B: proved public simulator and baseline equality

PublicView contains publicInput, public call variant, and the separately named WalletLocalState (availability, initial store and history). WalletLocalState is call-start wallet data, not on-chain public information. The view has no witness bytes, pre columns, private coins, callbacks, role cover or witness-derived address set.

simAttemptExpect and simLaw take only that view, fixed field/protocol data and guards, fresh PC50, the public anchor answer, publish0 and the observation test. They retain terminal tags, retry exhaustion, successful attempt index, full publication and replay. Raw publication outputs need not have a Fintype instance. simLawOnPublicOracle uses PublicAddress over publicI52 and ALL finite column arrays. Zero columns merely witness the anchor's membership; publicAnchor_value proves its bytes are the public input bytes.

The main completed chain is:

| Result | Exact scope |
| --- | --- |
| installed_arithmetic_success | One consistent Hash reaches the full arithmetic boundary, preserving selected padding/material, a passing length-ten alpha and distinct circle samples. Helper, clear-boundary/terminal, width, freshness and room conditions are discharged from original facts. |
| arithmetic_success_opening_material / opening_success_path | Recover material from the actual arithmetic trace, then use a syntactic opening PPath only for occurrence coverage. No successful Hash opening, Stage27, Glob38 or final guard acceptance is assumed. |
| installed_replayTC_coverage / installed_TR_coverage | Every decoder coordinate, all 115 transcript coordinates, and every full publication/replay coordinate. Query bounds include scanner exhaustion/default reads; roots, salts, paths, parents, precommit and source bindings are covered. |
| installed_fullPublication_law / visible_kernel_public | The complete publisher law and joint control/publication kernel use public tapes, preserving correlations and repeated coordinates. |
| expect_attemptLaw_decoded / finite_attempt_public | Decode the source finite image before arbitrary raw observation tests. The inverse is justified only on actual publisher outputs with k<8. |
| covered_attempt_simulator / installed_attempt_public | Exact attempt expectation against simAttemptExpect. The latter has no coverage or passing-guard premise: guard_pass_or_refuses exhausts both branches. |
| finite_retry_public / installed_call_public | Compose all eight attempts with unchanged retry behavior and full observation mapping. |
| baseline_public_at_anchor | Exact baselineInput62 = simLaw at the public anchor, including initial entropy/reservation terminal cases. Original instance binding, guard, witness facts and allocation totality are explicit. |
| original_anchor_public / baseline_public | The source restriction's anchor is the public union anchor; baseline equals simLawOnPublicOracle on a witness-independent oracle. The event can use the whole common oracle. |

No coverage, sampler-success, symbolic-path, freshness, successful-opening or additional guard-acceptance premise survives in baseline_public. HYPOTHESES.md expands the original witness bundle and identifies its model discharges. The raw scalar baseline theorem handles arbitrary total allocation callbacks; total_weights_fixed and total_evaluation_fixed prove they equal the callbacks used by the common wrapper.

The common carrier retains fixed append-index and R0P variant parameters. In the pinned payment these are 0 and privateTransfer (SatCall:99), tied to the public transition next_pair_index and semanticPublic.variant by semantic_index and the SatClose bindings. They are shared public/protocol inputs, not varying payment secrets in this family. The scalar simLaw itself has neither parameter. Broader families varying those public inputs must reindex the public carrier accordingly.

The new public-tape proofs do not normalize concrete trees or sampler streams. Two opening-path attempts hit the same memory cap; generic record_program_path, salts_record_path and folded_tree_path with abstract counts replaced them. Finite-law normalization required explicit enumeration independence (push_uniform_enumeration), not reduction of huge source-carrier enumerations. Retry normalization keeps callExpectation opaque. ATTEMPTS.md records each failure and replacement.

## C: original-record privacy and two witnesses

V1PrivacyHeadlines proves and prints axioms for:

- `V1Close.privacy_one_spend_simulated`: the original real call versus `simAcceptanceProbability P v publish0 d mu`, with the published bound unchanged.
- `V1Close.privacy_one_spend_two_witness`: two original records with equal `pubView`, each satisfying its own original premises, at most twice that bound.
- `V1Close.privacy_one_spend_two_witness_100`: at most `2 * ((Q1 + Q2 + 1) / 2^100)`, under the original epsilon arithmetic condition.

The bound is `Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190`. The three declarations use only propext, Classical.choice and Quot.sound. They were first checked at j282 (source 54a5ed71c83) and included in the final axioms audit.

The input is arbitrary `AspisData`, including the original `s`, witness columns, attempt data, and allocation callbacks. `original_reconstruct` / `original_binding` identify the entire input record exactly with `dataFamily` using its original instance-binding and allocation-totality premises. `originalRealAcceptance` uses that exact representation of the native call; no original witness bytes or initial attempt data are replaced by canonical zero bytes on the real side.

`OriginalHypotheses` expands sixteen original premise bundles; `PublicProtocol` carries terminalShape/hfacts/hcode, and the original KeysProduct55 law is the twentieth. Both witnesses have independent proofs of their own sixteen bundles. They share one fixed protocol, one publication function, ONE wallet law mu/nu, and an arbitrary retained observer state R. Public-view equality includes the explicitly named wallet-local availability, store and history. All hypotheses and the fixed-payment discharges are expanded in HYPOTHESES.md. No second valid payment is constructed by the generic theorem.

`PublicOracleAddress P v` ranges over all finite column arrays and depends only on the fixed protocol and view. `dataOracleEquiv` preserves literal address bytes. `reindexObserver` retains all before/after queries, including addresses outside the selected source carrier; `oracleMean_equiv` transports the uniform oracle without altering the wallet law. `privacy_raw_union` uses arbitrary RAW observation events, avoiding the witness-dependent source observation encoder entirely. Its lower approximation is `approxInputRawV1`, derived from extended_approxW62. No extra baseline-public, coverage, Hit, successful guard, or sampler premise remains.

The probability simulator averages `simulatedAcceptance`, hence simLaw, over the same public oracle and fresh wallet randomness. It takes only P, v, publish0, the observer and the shared wallet distribution; there is no selected pre, source record, private callback, or witness-derived carrier argument. The fresh random coins are sampled, not copied from the original record.

The 39 reused carrier modules are exact copies from ms-carriers revision dff381da44e41208eabe0432e2ded72d174e8add. CARRIERS-PROVENANCE.tsv records source hashes; CARRIERS-REUSED-LEDGER.json records matching successful predecessor receipts. Their unchanged compiled objects were reused by reference during focused work. All source files are included in the final manifest.

## D: pinned protocol and full publication

`V1Close.PinnedPayment.protocol` fixes Native.g, base/words/ext/tower, Native geometry, index 0/privateTransfer, Payment.terminal and all three Payment guards, plus Native shape/family/code. `record` is the actual Payment.call, Payment.pre/data/publicInput, initialStore and initialHistory. `original_hypotheses` supplies all sixteen source bundles directly from privacy_one_spend_inhabited; the wallet law is the pinned walletMu/walletNu. FIXED-PROTOCOL.md cites the effective definitions.

`PinnedPayment.real_payment_full_simulated` and `PinnedPayment.real_payment_privacy_100` have no free g, terminal, guard or publication argument. They use `publicFullPublish protocol view`, retaining the entire Publication and raw replay. The finite support covers ALL canonical column arrays and all public simulator tapes/field outputs, so it is public-view dependent rather than selected-witness dependent. `simulator_publication_decodes` proves recovery on every simulator publisher value. `data_native_publication_decodes` proves recovery on native outputs with arbitrary original attempt data, using exact native normalization and byte-preserving recoding. No Fintype for unrestricted Publication is fabricated.

`V1HeadlineControls` rejects both accepted old controls at the NEW boundary (2 of 2): guardControlRecord uses the exact old auditCall/auditEarly pair and cannot satisfy both fixed-protocol equalities; the two leakPublish closures cannot both be one shared postprocessing of the fixed full publisher. PublicView equality alone still does not constrain arbitrary callbacks, as the unchanged regression records; the explicit fixed protocol/shared publisher is essential.

The three inherited explicit premises remain I1.PlatformWord64, I2.StdRangeInclusiveContains and I3.StdU16TrailingZerosAdopted16Nov. The pinned declarations retain the already-named translated-library constants listed below. No Rust execution correspondence, runtime entropy-law proof, C1 closure or all-payments satisfier theorem is claimed.

## E: frozen source manifest and pending clean replay

Final Lean-source revision: ca6a6c9edfd14de66156e8c6760e0ba9676ca396. Root: evidence/v1close-20261130/lean/V1Round6Axioms.lean.

CLOSURE.tsv / REPLAY-ORDER.tsv select 4609 project modules, totaling 36,526,924 source bytes: MISSING 0; AMBIGUOUS on selected compiler path 0; stale selection hashes 0. This manifest also includes authored diagnostic/helper files outside the final root's transitive closure. Source import closure excludes only pinned standard toolchain/package/Aeneas libraries, as explicitly resolved by tools/clean_replay.py; no project object cache is permitted in that replay.

The official checker at the same source revision and final root returned exit 3: closure modules found 4580, MISSING 0, AMBIGUOUS 4. The four pre-existing archival collisions are BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy. The selected path uses the first pair from evidence/aspis-extraction-20261112/x6-ported-src and the second from evidence/pv-i1-20261117/lean. LEAD TO CONFIRM the existing selected binding; it is used consistently and was not changed. No selected or archival source was edited.

SOURCE-PREFLIGHT.json records the host source-hash validation at replay revision 75130f0de9a. That revision contains the exact frozen Lean bytes, manifest and replay script. All 4609 source hashes match; preflight launches zero Lean invocations and creates no replay objects. tools/clean_replay.py requires an explicit authorized --compile-budget before it can create a fresh replay directory. It uses only the fresh project object directory and pinned external package roots, and rejects external caches containing any project manifest module. It waits for safe aggregate reservation and disk conditions before every module. It stops on the first compilation failure for isolation, rather than retrying unchanged.

The clean replay has NOT run; build mode of the prepared replay driver has not yet executed. The pending budget ruling above is required before launching 4609 module compilations. Focused cached compiles and source-hash checks are not represented as E completion.

## Compiles, axioms and resources

LEDGER.tsv records 286 actual Lean invocations: 143 successes, 127 elaboration/heartbeat failures, 12 wall-timeouts and four memory-limit exits. j058 failed preflight without launching Lean and is not charged. Round 6 used 53 invocations: 28 successes, 20 elaboration failures and five timeouts. Every one of the 142 current authored files has a matching successful source-hash receipt. AXIOMS.tsv records 328 distinct audited declarations. Next focused label, only if a new source change actually needs it, is j288; 14 compiles remain under the current cap.

j287, V1Round6Axioms at ca6a6c9edfd: exit 0, wall 9.89 seconds, peak RSS 4,875,948 KiB, swap 0. It audits 29 final/transport declarations. All generic/new privacy declarations use only standard axioms. The pinned satisfier additionally retains: alloc.collections.TryReserveError; alloc.vec.Vec.dedup/reserve/try_reserve_exact; core.num.U16.count_ones/trailing_zeros; core.num.U32.reverse_bits; core.ops.range.RangeInclusive.contains; core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual; core.option.Option.Insts.CoreOpsTry_traitTry.branch; core.slice.Slice.sort_unstable. These are not runtime proofs. No authored source introduces sorry, native_decide or an axiom.

All Lean invocations used the dedicated BUILD_USER@BUILD_HOST lane project-offloads/codex-pv-v1close/, turn.sh admission, MemoryHigh=5G, MemoryMax=6G and MemorySwapMax=0, with at most two lane build scopes. Exact target, exit, wall time, peak RSS, swap, source revision and hash are in LEDGER.tsv. Round-six peak RSS was 4,897,320 KiB; cumulative peak remains 5,121,964 KiB. All reported swap is zero. No cap was raised, no unchanged successful target was recompiled, and no full manifest replay has been attempted.

A final host snapshot found aggregate build MemoryMax reservations of 93,415,538,688 bytes against 66,698,653,696 bytes of physical RAM (available RAM 54,793,932,800). The shared turn.sh allows this overcommit; it is not sufficient for the repository's aggregate-reservation rule. All lane jobs had completed by the time a pending-audit pause was attempted; no process was paused or killed. Further builds are withheld until safe. host_probe.py now rejects unsafe aggregate reservations, and clean_replay.py waits until the sum including its 6 GiB cap leaves 12 GiB for OS/control. This corrects the launcher gate without changing any Lean proof or repeating any completed compile.

No lane build remains running. No selected source, emission, program, wallet or key changed; no push occurred. The external report is mirrored byte for byte.
