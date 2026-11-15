# R2I source round 2i — verifier return data

Status: target not yet established

Session zk-73. This is a source/tool record, not a proof. Base is
`677d4b17d78c19f2841d8f564bea8f485e5591d4`; final source is
`f75314f33946a170d44430cc4575102a6a034b53`, on `aspis/r2i-returndata-20261115`.
Earlier own commits: `6d34780d5d0`, `21257e92f27a0c80791fe0d48db14b3c2d2b42da`,
`7f9d3f9205bddf0f01ea44f544bc7f3d1c389b1d`. The final commit adds only native
public proof fixtures/tests; all three final ELFs are byte-identical to the
7f9d3f9205b builds. Decision B was read at research `82900be03b2`.
Neither aspis-next nor future-version was changed or pushed.

## Source changes

The deployed verifier returns output values through stage2, stage2_owned,
emit_result and process to the entry. Process uses `Option<Vec<u8>>`: None
means do not set; Some(empty) means set empty. The entry makes the sole call
to inline-never `set_return_data_v1`, whose body is exactly the SDK set call
with its argument (form 5). The non-one-tx implementations remain unchanged.
The Pool runtime combines clear/invoke/get into one method that forwards to
inline-never account_write::invoke_for_return_data_v1 (form 6). The boundary
clears, invokes with unchanged error propagation, then returns get_return_data.
The Pool still checks None, selected verifier, length and decode in that order.

`source-line-changes.tsv` lists every added/removed/replaced line against the
base, including verbatim relocated test references. `source-line-map.tsv`
aligns every base line with its final location or removal; repeated identical
lines make this a textual alignment rather than a unique semantic relocation.
`source-inputs.tsv` hashes all nine changed paths. No other source paths change.

## Behaviour differences and limits

Successful stage2 sets change from [empty, encoded792] to [encoded792]; final
return data is unchanged. Failures after stage2's length/magic gate omit the
old clear. Earlier failures make no set on either side. Failed instructions
and failed CPIs abort the transaction. The loader may log nonempty return data
before a failure; on these paths the buffer was already empty at instruction
initialization, and no nested call refills it. At this pin all successful one-tx stage2 branches
reach emit_result; there is no successful no-emit branch. Explicit empty output
and no-set entry cases are tested separately. Error codes and check order are
unchanged by inspection and tested cases. emit_result adds encoded.to_vec(),
one allocation/copy. These finite tests do not prove equivalence on every input.

There is no new verifier CPI or return-data read. The Pool's own output sites
processor.rs base lines 1092/1113 and pair_forest.rs base line 2158 are unchanged;
they remain output effect contracts, not modelled by this round. Raw LiteSVM
logs differ only in consumed-CU lines in the counts below.

## Tests and runtime gates

Local deployed Pool: 110 original tests passed; added differential test passed
(six cases). Local verifier cargo test stops at LLVM's existing Mach-O rejection
of .rodata.aspis_pool_program_id; cargo check --tests passes, including the final
aspis,no-entrypoint native fixture configuration. Initial sparse-manifest and
Cargo PATH failures are retained in the logs/receipts, not counted as passes.

Host focused differential tests: 2400 handler fixtures/mutants (2340 failures
omit the old clear), six positive encoding fixtures, five no-set entry cases,
and an explicit empty boundary set. The six encoding fixtures are not accepted
proof verification. Final real native proof test: 258 actual proof inputs/mutants,
46 accepted, 212 errors, with native verifier computation and exact old/new set
sequences. It uses aspis,no-entrypoint and actual deployed IDs; no-entrypoint
omits only the SDK entry macro. Pool differential covers valid, None, wrong
program, wrong length, bad decode and invoke error, comparing result, calls,
instruction and account list. Recording assertions are challenged with changed
results, changed output bytes and missing-clear plants before real comparisons.

R2I-round-final-1 (source 7f9d3f9205b, final identical ELFs) passed: exit 0,
wall 10:11.78, peak RSS 1764200 KiB. The two-transaction configuration was kept.
107 deployed tests retain the same 25 historical failures; zero changed base
outcomes, two intended omissions, 20 added tests passing. Library 79; core 294
(two ignored); statement 296; client configuration 15; Pool 111; nine integration
binaries passed. The retained two-transaction configuration ran 105 tests, all
passing. Mutant observed output
has 156706 lines, byte-identical to frozen; deployed verdicts also identical.
The prior 21257 gate passed but is superseded for changed verifier ELFs.

Final heaviest CU: 1264023 vs head 1264035 (-12; -0.000949%) and frozen
1262410 (+1613; +0.12777%). No threshold crossed: +1% heaviest against head,
+2% cumulative against frozen, +5% measured verifier invocation/Pool own part.
Measured verifier invocation changes range from -0.002801% to -0.002775%;
Pool own part changes from +0.028190% to +0.044490%. Internal Rust helpers are
not separately metered. All 28 worst-case pair runs,
proof hashes and account state comparisons are in compute-final.tsv; every
numeric compute field collected is in all-compute-final.tsv. Four threshold
plants are rejected before the real check. Exact tables are authoritative.

Final settlement replay: 81 R2F/Stream C concrete cases, zero outcome/account/
return-data/non-CU-log differences; 11 raw log differences solely consumed-CU.
Final F3: 15 Stream C scenarios at two budgets, 30 comparisons, zero such
differences; four raw-log CU differences. Final scripts substitute real final
ELFs into public input specifications; no return bytes are injected. Five
comparator plants precede each real comparison. F3 duplicate/instrumented slots
are not counted as independent cases.

258-step deposit sequence: zero failures and equal full account state, final
return data and raw logs at every step; four comparator plants rejected. This
reuses R2I-sequence-1 because the Pool ELF is identical to final and the sequence
makes no verifier call. It uses F3's raised 40M budget, not a claim of real-budget
availability. Together: 369 base/round comparisons. Harness originals and lane
instrumentation are retained under host/.

## Emission and check changes

Lane copy W/r2i/x7/bin, final fresh run W/r2i/x7/runs/f75314f3394. Charon/Aeneas
cap 6 GiB; native Lean and post (which contains native Lean tests) cap 8 GiB.
The driver uses --no-sbf because the three explicit final builds already exist.
The two new boundaries are opaque. Grammar forms 5/6 reject changed argument
and changed-error plants before accepting the real boundaries.

Opaque Lean bodies contain no SDK calls. The new single-site check therefore
pairs cfg-aware source SDK-site counts with emitted boundary-call counts:
exactly one verifier set in its source boundary and one emitted boundary call;
no verifier invoke/invoke_signed/get; exactly one Pool get in its source
boundary and one emitted combined-boundary call. Planted second source and
emitted sites and direct emitted SDK calls are rejected first. This is not a
claim that an opaque Lean body literally contains an SDK call.

First emission at 21257 passed translation/native compilation but its post
checks exposed Result.map's opaque error propagation and missing combined-CPI
registration. Explicit ? replaces map in source 7f9d3f9205b. The lane write-order
checker registers the new method without changing frozen reference sequences;
a negative removes registration and must lose the frozen selected-verifier CALL.
The account-sensitive checker also registers it, forked with return-data results,
not an AccountCopy. Its negative restores the missing registration; writable
owner reads must fail while readonly/not-passed owner and immutable key cases
retain their exemptions. A coverage check also requires an actual combined-CPI
inventory row. Its negative deletes matching inventory lines and asserts that
none remain; it does not run a validator rejecting the altered inventory. Final verdicts are recorded below.

Lane-only trust-map copies replace the disappearing SDK rows with named boundary
rows under the lead's chosen classes. These are retained effect assumptions,
not discharged contracts or an update to the official research maps. EFX's
original duplicate function is reused unchanged with explicit classification
of the new combined boundary and a planted duplicate boundary first.

## Resource and evidence handling

Every host job uses fv_slot with a unique R2I attempt, own outputs/targets and
recorded cap. Commands, exits, wall, peak RSS and scope data are in results/receipts/;
source/build inputs are hashed. Script versions, including failed ones, are
retained under host/history. Long jobs launch with nohup, one waiter polls at
60-second intervals. No unrelated process is signalled or modified.

Completed compiler caches only were removed after jobs exited. The 35 GiB X7
disk admission was not lowered. Redundant historical results were pruned with
possible keys retained (legacy-prune.tsv). Later inactive source trees and
obsolete emission artifacts were archived, byte-verified and pruned with
possible keys retained in place (archive-*.tsv); active source support results
were likewise archived, without changing its pinned crates/programs/tools.
Completed public traces/source archives were losslessly compressed with hash
ledgers. Retained possible-key files and archive copies were restricted to owner-only
permissions (R2I-secure-retained-1). No wallet key was generated or destroyed,
no refund was attempted,
and no chain transaction or deployment was performed. This round contains no
proof work. The target remains not yet established; independent review/merge
and the retained effect contracts remain outside this lane.

## Final artifacts and declaration comparison

Final SBF SHA-256:

| Artifact | SHA-256 |
|---|---|
| Measurement verifier | 79cf2a10ee17440c901408e6c3807e7f69f71d3bc22a4c45201389faf1e035db |
| Deployable verifier | 691f463a62fec366f12a9e1af37e48823c14c6260fb5cedae5dcac3da1caa47f |
| Pool | ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e |

All intermediate/base/frozen hashes are in results/elf-hashes.tsv. Build
commands, environment, source tree hashes and versions are under results/out/;
source archive/tree pins are under results/src-f75314f3394/.

| Final raw Lean | Funs.lean SHA-256 | Types.lean SHA-256 |
|---|---|---|
| Verifier | 45677b729c66f9a593eae09031dc886765ac55fd2528fd17efce2f1c2cd98bce | 83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40 |
| Pool | af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13 | dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35 |

All four raw files per program on both sides are retained under
results/emission-inputs/{head,round}; hashes in lean-hashes-final.tsv.
The unchanged bodycmp tool ignores documentation and collapses whitespace.
The five changed verifier Funs bodies are process_r1_cost_probe_instruction,
r1_pool_adapter.emit_result, r1_pool_adapter.process, owned.stage2 and
owned.stage2_owned. Raw Funs also has shifted source-span documentation. Its new external is set_return_data_v1 and the SDK set
external disappears; 1624 declarations compare identical. Verifier Types
bodies are identical; its raw hash changes only for source-span comments on
emit_result.closure, emit_result.closure_1 and close_checkpoint.closure.

Pool Funs differs in invoke_pair_forest_terminal_with_runtime_v1 and the runtime
trait instance. The old clear/invoke/get implementations disappear; the new
invoke_for_return_data_v1 implementation appears. Its external is the new
account_write boundary in place of the SDK get external; the runtime trait
type changes accordingly. 1029 declarations compare identical. Exact names,
spans and classifications are in *-body-diff-final.tsv.

The existing SBF stack comparator reports all 34 verifier and all 28 Pool
warning functions with unchanged offsets against head; no new/larger warnings.
This is a compiler-message/name comparison, not a stack-safety proof.

The measurement verifier build pins Pool
37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt; the deployable build and
fresh verifier emission pin Pool 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1.
Both use registry 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q.
The existing text-only Pool write-order diagnostic exits 1 on both head and
round and remains under info/, as in the consolidated driver; it is not the
selected sequence gate, which passes on both final programs. Its output is
retained, rather than counted as a passing check.

## Final gate result and receipts

Fresh consolidated driver exit 0. R2I-f75314f3394-emit-1: exit 0, 5:18.02,
RSS 2808472 KiB; native-1: exit 0, 1:04.78, RSS 3388348 KiB; post-1: exit 0,
23:03.05, RSS 2711328 KiB. Both native programs compile without errors.
All 41 pass verdicts in the selected 45-line summary pass (four lines are
labels, not verdicts). The exact summary is
[results/emission-final/gates.txt](results/emission-final/gates.txt);
[gate-lines-final.tsv](results/gate-lines-final.tsv) retains all 194 gate lines
from the raw reports, including expected negative and legacy informational
FAIL lines. The manifest pins the final source, tool binaries, configs, script
hashes, commands, features, IDs and all emitted raw hashes.

Forms 5 and 6 pass after their wrong-argument/changed-error plants fail. The
source second-site, emitted second-site and direct SDK-call plants all fail,
then both real site checks pass. The new method's missing-CPI registration
plant fails the unchanged frozen CALL sequence, then the real Pool sequence
passes. The account-sensitive missing-registration plant exposes the unsafe
writable-owner read, while the three legitimate exemption controls remain.
The actual account-sensitive analysis has 190 post-call reads and zero without
a reason; its call inventory includes exactly one new-method site. The coverage negative removes
that row and confirms no matching row remains; it does not demonstrate rejection
of an altered inventory by a separate validator. Existing Y1 teeth: 24/24 expected;
write-order teeth: 12/12 expected. All other selected gate lines remain passing.
Borrow confinement still lists one Pool accessor and two verifier accessors
for review (create_pair_forest_nullifier_marker_if_needed_v1 and
close_checkpoint); this lane does not discharge those review obligations.

R2I-duplicate-final-1: exit 0, 0:01.19, RSS 22704 KiB. EFX's unmodified bounded
syntactic scan detects the one uncompiled duplicate-boundary text plant first,
then reports zero duplicate flags for verifier and Pool. This is not alias,
path-equivalence or effect-contract proof.

[host-attempts.tsv](results/host-attempts.tsv) records all 47 host attempts,
with exact argv, exit, elapsed wall, peak RSS, cgroup peak, swaps and limits.
All receipts are copied under results/receipts/. The only nonzero outer exits:
R2I-native-1 (127: missing Cargo PATH, before compilation),
R2I-stop-old-post-1 (1: exact argv check rejected /usr/bin/bash, no action), and
R2I-21257e92f27-post-1 (143: deliberately stopped after the obsolete Result.map/CPI
registration failures were identified). Its time.log's inner exit field is 0;
the authoritative outer receipt exit is 143. The second stop attempt verifies
its own receipt/ancestry/cgroup and stops only its own obsolete timeout. The
preliminary failing sequence reports and step table are in results/preliminary212/.
The final driver and runtime gates were not stopped. Completed final compiler
cache reclamation is recorded by R2I-reclaim-emission-1; all emitted outputs,
ELFs, scripts, tables and receipts remain. Script-version hashes are in
results/host-script-hashes.tsv.

No proofs, admission/axiom discharge, independent review, official trust-map
update, deployment, transaction submission, lead-branch merge or key cleanup
were performed. All-input/resource equivalence and individual internal helper
CU bounds were not established by these finite tests. The retained boundary
contracts, Pool output-effect limitation and independent review remain for
the lead. Status: target not yet established.

## R2I-B follow-up

Status: target not yet established. The fixed-array follow-up, ordered checks,
review-requested tests and retained evidence are recorded in [b/README.md](b/README.md).
The earlier round's results above remain historical results for `f75314f3394`.
