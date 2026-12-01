A: law reads a private field yes (secret-capturing s.arith4.extraMaskOk at the unrestricted interface); B baseline_public proved; C original-record simulator/two-witness/100-bit proved; D full-publication support proved, fixed-payment new-headline integration residual, shared-binding controls rejected 2 of 2; E manifest refresh and clean replay pending; compiles completed through j282 (281/300), j283 submitted; tip: HEAD, round-six work in progress.


C milestone: V1PrivacyHeadlines compiled at j282, source revision 54a5ed71c83, exit 0, 11.28 seconds, peak RSS 4,598,004 KiB, swap 0. All three requested original-record headlines use only propext, Classical.choice and Quot.sound. V1OriginalBinding reconstructs the original record exactly; V1DataPrivacy preserves its arbitrary attempt data. The fixed-payment new-headline instance is now the first unfinished proof step.

## Round-six live progress (supersedes round-five status below)

V1PublicFamilyPrivacy compiles all three canonical public-family privacy bounds against the public-only simulator, for arbitrary raw two-phase observers with every query retained. V1RawPrivacy removes the witness-dependent observation encoder from the comparison. V1DataSimulator now compiles baseline factorization for arbitrary original attempt data, and V1DataOracle proves a byte-preserving equivalence to the public oracle. V1FullPublicSupport compiles full-publication decoding on both public-family observations and simulator output. General original-record probability transport and the pinned new payment instance are still unfinished. No new headline is claimed for arbitrary records yet.

## Current result and first unfinished step

Round 5 proves the missing baseline factorization. V1BaselineCommon.baseline_public identifies baselineInput62, after restricting a witness-independent public oracle to the source addresses, with simLawOnPublicOracle on the public view. The event may inspect the ENTIRE common oracle. V1BaselinePublic.baseline_public_at_anchor handles the original arbitrary allocation callbacks under their existing totality premises; the common-carrier wrapper fixes them to the extensionally equal constant-true protocol callbacks.

V1 is not yet closed end to end. The first unfinished step is C: transport the published real-call distance theorem to arbitrary TwoPhase observers on the common address/observation carriers, then substitute baseline_public. Preserve observer queries outside the individual source carrier and their answers. The simulator-form headline, two-witness headline and 100-bit corollary are absent; no conditional triangle has been renamed as one of these theorems. The common full-publication/observation encoding also needs its lossless transport. CONTINUE.md gives the entry points. This is a context-length handoff, not a six-attempt mathematical blocker or a request for a lead ruling.

All 114 current authored Lean files have matching successful source-hash receipts. The round-five audit covers 63 new declarations, all with standard axioms only. No successful unchanged target or full regression was rerun.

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

## C: remaining privacy headlines

The requested privacy_one_spend_simulated, privacy_one_spend_two_witness and full 100-bit corollary are not yet declared. The existing V1TwoWitnessCore is only the numerical triangle for two bounds against one common baseline.

Next prove the original real-call distance statement for arbitrary common-carrier TwoPhase observers, including source-external oracle queries and a lossless common observation/publication encoding. Then use baseline_public and one SHARED wallet law for both witnesses. Independent product/min-entropy premises alone do not identify two wallet distributions. Carry both original twenty-premise lists explicitly where required, and audit the final three declarations.

For reuse, the ms-carriers branch was read at dff381da44e41208eabe0432e2ded72d174e8add. AdaptiveAspisPublicProof still assumes BaselinePublic; CarrierTransport, CarrierProjection, ObserverHitTransport, AdaptiveAspisProof and related sources may supply the transport pieces. None of that branch's new source or object files was imported this round. Its finite-family carrier cannot simply be called PublicView-only without an appropriate public family/envelope.

## D: fixed protocol and controls

V1FullPublication.real_payment_full_privacy and real_payment_full_privacy_100 fix Native.g, Payment.terminal, the three Payment guards, geometry, allocation model, wallet law and fixed call. fullPublish retains the full semantic Publication with compiled decoding on actual modeled support, including native observations. These existing theorems still compare with baselineInput62. Their support belongs to ONE fixed payment; it is not yet the common full-publication support required for C.

FIXED-PROTOCOL.md cites the bindings. V1FixedControls rejects both exact old leak controls at shared-function bindings: two differing guards/publication functions cannot equal one fixed protocol function. equal_view_does_not_fix_guard explains why PublicView equality alone is insufficient. These controls remain compiled and unchanged. Integration with the requested new privacy headlines remains unfinished. The three inherited platform/library premises remain I1.PlatformWord64, I2.StdRangeInclusiveContains and I3.StdU16TrailingZerosAdopted16Nov. C1/runtime refinement is not closed.

## E: source manifest, replay still pending

At final Lean-source revision efe85e817cd, CLOSURE.tsv and dependency-first REPLAY-ORDER.tsv report:

    Selected import closure: 4542 modules
    MISSING: 0
    AMBIGUOUS on selected module path: 0; stale selection hashes: 0

Root evidence/v1close-20261130/lean/V1Round5Axioms.lean imports the earlier audit roots and every new round-five chain. The official checker command was `python3 /Users/dominic/aspis-streamb-infra/closure-check.py efe85e817cd evidence/v1close-20261130/lean/V1Round5Axioms.lean`. Exit 3:

    commit efe85e817cd: roots 1, closure modules found 4514
    MISSING from the commit: 0
    AMBIGUOUS (more than one copy): 4

The four pre-existing archival collisions are BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy. The selected compiler path uses the first pair from evidence/aspis-extraction-20261112/x6-ported-src and the second pair from evidence/pv-i1-20261117/lean. Namespaced R0P.EmptyRoots/R0P.Occupancy are distinct modules. No archival/selected source was edited. LEAD TO CONFIRM the existing published SELECTION.tsv binding; work continues under the binding the compiler uses.

The empty-project-object replay has NOT been launched because C and final D integration are not green. tools/clean_replay.py is prepared, Python-syntax checked, runtime untested. After final focused targets pass, archive every manifest source and run ONE clean replay with no project cache objects. Cached focused compiles and source closure do not satisfy E.

## Compiles, axioms and resources

LEDGER.tsv records 233 actual Lean invocations: 115 successes, 107 elaboration/heartbeat failures, seven wall-timeout exits and four memory-limit exits. Round 5 used 79 invocations: 39 successes and 40 failures. Its 39 current new files comprise 38 source modules and the audit root. All 114 current Lean files match successful source-hash receipts. j058 failed preflight before Lean and is not charged. Next label is j235; 67 compiles remain in the 300-compile budget.

j234, V1Round5Axioms at efe85e817cd: exit 0, wall 8.84 seconds, peak RSS 4,852,716 KiB, swap 0. Its 63 new audited declarations use only propext, Classical.choice and Quot.sound, or subsets. AXIOMS.tsv now records 276 declarations. The absent C headlines have no claimed axioms audit. No authored source adds sorry, native_decide or an axiom.

The older fixed-payment results retain their already named translated-library constants: alloc.collections.TryReserveError; alloc.vec.Vec.dedup/reserve/try_reserve_exact; core.num.U16.count_ones/trailing_zeros; core.num.U32.reverse_bits; core.ops.range.RangeInclusive.contains; core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual; core.option.Option.Insts.CoreOpsTry_traitTry.branch; core.slice.Slice.sort_unstable. These do not prove runtime behavior.

All compiles ran on BUILD_USER@BUILD_HOST in project-offloads/codex-pv-v1close/, with turn.sh admission, a 64 GiB disk floor, MemoryHigh=5G, MemoryMax=6G and MemorySwapMax=0. At most two lane scopes ran simultaneously. Ordered LEAN_PATH reused lane/audit/unified objects, pinned package roots and pinned Aeneas objects. Exact target, exit, time, RSS, swap, revision and hash are in LEDGER.tsv. host_probe.py records the command template: lake env env LEAN_PATH=<ordered roots> lean --root=<revision evidence lean> -j1 -M5000 -DElab.async=false -o <lane object> <target>, under /usr/bin/time and a 120-second timeout.

Round-five peak RSS was 5,120,848 KiB; cumulative peak remains 5,121,964 KiB. Reported swap is zero. No cap was raised and no failed heavy target was rerun unchanged. No scope remains running. No selected source, emission, program, wallet or key was changed; no push occurred. The external report is a byte-for-byte mirror.
