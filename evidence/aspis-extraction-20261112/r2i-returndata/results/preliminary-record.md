# R2I return-data source round

Status: target not yet established

Session zk-73. This is a source and tool record, not a proof. Base
677d4b17d78c19f2841d8f564bea8f485e5591d4; source commits 6d34780d5d0 and
21257e92f27a0c80791fe0d48db14b3c2d2b42da. The lead's branches are unchanged.
Decision B and its contracts were read at research commit 82900be03b2.

## Source

The deployed verifier returns `Result<Option<Vec<u8>>, ProgramError>` through
`r1_pool_adapter::process`. None means no set (the close-checkpoint handler),
Some means set those bytes, including an empty vector if returned. The entry
calls `set_return_data_v1` only on Some. This inline-never form-5 boundary
has exactly one SDK set call with its data parameter. `emit_result` keeps its
checks and encoding, returning the encoded bytes instead of setting them.
The one-tx `stage2` and `stage2_owned` return bytes without setting data.
The non-one-tx functions retain their original SDK effects and signatures.
At this source pin every successful one-tx stage2 reaches emit_result; no
successful empty-return stage2 branch was found. Explicit empty output is
covered at the boundary, separately from the no-call entry cases.

The Pool runtime trait now has one method, `invoke_for_return_data_v1`.
Its concrete instance calls account_write's inline-never form-6 boundary:
clear, invoke with unchanged error propagation, get. None, program identity,
length and decode checks remain in the dispatch after that boundary, in their
original order. Both test runtimes implement the combined method.

`source-line-changes.tsv` lists every removed/replaced and added line against
the base, including every relocated body and test adaptation. There are no
other source changes. `source-inputs.tsv` hashes the seven changed files.
`source-line-map.tsv` gives every base line and the line-based text alignment
to the round, including unchanged lines shifted by insertions (identical repeated
lines make this an alignment, not a unique semantic relocation).
The old emit_result and process bodies remain behind not(one-tx); the deployed
variants are added next to them. Existing differential modules retain their
old reference bodies, with a local copy of the old emit_result, and adapt the
new handler's value result to its entry-side set. Their equality compares
return data only on success; the R2I tests separately check every set sequence.

## Behaviour differences and limits

A successful stage2's set sequence changes from [empty, encoded result] to
[encoded result]. Its final return data is unchanged. On a failure after the
stage2 length/magic gate, the old initial empty set is omitted. Earlier
failures still make no set. Failed instructions and failed CPIs abort the
transaction, so these return-data writes are not observable transaction output.
The new emit_result uses `encoded.to_vec()` to return bytes by value, adding
one allocation/copy on that successful path; runtime resource behaviour must
be measured, not inferred from the value tests. No verifier CPI or return-data
read is added. Error checks and their order are unchanged by inspection.

The Pool's own output sites in processor.rs (base 1092 and 1113) and
pair_forest.rs (base 2158) are unchanged. They remain effect contracts; this
round does not model the Pool's own output trace.

## Tests so far

Local Pool deployed-feature tests: 110 passed, then the added six-case Pool
runtime differential passed (one test). The initial local attempts stopped at
missing sparse-workspace manifests; the required workspace paths were added.
The verifier's local cargo test reached LLVM, which rejected the existing ELF
section attributes on Mach-O. Local cargo check --tests passed after all
source changes. Logs are under results/.

R2I-native-1: exit 127 before compilation (Cargo PATH omitted). Its exact
script is host/r2i_native-attempt1.sh. R2I-native-2: exit 0, wall 1:02.57,
peak RSS 555064 KiB. Deployed release tests on Linux: verifier two R2I tests
passed (2400 handler cases across six fixtures and seeded mutants, 2340 failed
paths omitting the old clear; six successful output-encoding fixtures; five
entry no-set cases and an explicit empty set); Pool one R2I test passed (six
return cases: valid, None, wrong program, wrong length, bad decode, invoke
error). Result, every account and exact expected set sequences are compared
on the handler cases. The Pool also compares the exact instruction, account
list and clear/invoke/get call sequence. The tests reject planted result,
output-byte and missing-clear differences before comparing the real pairs.
The six encoding fixtures are not six accepted proof-verification runs.

## Pending validation

Host SBF builds, round compute gate, LiteSVM base/round replay and sequence,
fresh Charon/Aeneas/native emission and its gates, duplicate scan, final
hashes, and independent review. No proof, deployment, devnet transaction,
key creation or key removal has been performed.

## Round gate

R2I-round-1 passed, exit 0, wall 16:29.85, peak RSS 1736508 KiB.
The two-transaction configuration was kept. Deployed program tests: 107,
25 historical failures, no changed base outcome, two intended omissions,
20 added tests all passing. Verifier library 79; core 294 (two ignored);
statement 296; client configuration 15. The observed mutant output is
byte-identical to the frozen gate (156706 lines), deployed verdicts identical,
no nonzero marks. Replay nonzero exits on non-recorded Pools are the harness's
expected results, not suppressed failures.

R2I-compute-1 passed after rejecting four planted threshold violations.
All 28 round-pair worst-case runs are 13 CU below the head's matching run;
proof hashes and account post-state hashes match. Heaviest 1264022 against
head 1264035 (-13, -0.00103%) and frozen 1262410 (+1612, +0.12769%).
The measured verifier invocation is -0.00289% to -0.00286%; the Pool's own
part (Pool CU minus verifier CU) is +0.02819% to +0.04449%.
These are the harness's inclusive invocation/handler measurements; internal
Rust helpers are not independently metered. The new threshold check applies
5% to the two measured parts, 1% to the head heaviest and 2% cumulative to
the frozen heaviest. No limit was crossed on those measured quantities.
`compute.tsv` and `all-compute.tsv` record every numeric CU field collected.

## LiteSVM progress

R2I-litesvm-1 passed, exit 0, wall 0:02.47, peak RSS 27364 KiB:
81 base/round comparisons (Stream C's 77 concrete cases plus the four
R2F sequence snapshots). Outcomes, full account contents, final transaction
return data, CPI lists and non-compute logs match in all 81. Raw logs differ
in 11 cases, solely in consumed-CU lines. Five independent comparator plants
(result, account, return data, CPI list and log) are rejected before the real
comparison. Each coherent pair runs its actual verifier ELF in LiteSVM;
no recorded bytes are injected. The replay tool also writes unused `.fixture`
files for its older Lean workflow; those files are not consumed here.

R2I-replay-tools-1 (exit 0, 1:52.19, RSS 645684 KiB) built lane copies
of F2/F3's sequence and F3 scenario tools, adding only full account state,
logs and final transaction return-data fields. Both original sources and
instrumented sources are retained under host/; the production source tree
was not changed for these tools.

R2I-sequence-1 passed (exit 0, 0:01.32, RSS 103632 KiB): 258 steps per
Pool, zero failures, full account fields/data, return data and raw logs equal
at every step. Four first-step comparator plants are rejected. This uses the
same raised-limit sequence as F3; the successful sequence is a raised-budget
test, not a claim about transaction availability under the real CU limit.

R2I-f3-1 passed (exit 0, 0:01.61, RSS 52836 KiB): all 15 Stream C/F3
scenarios at both budgets, 30 base/round comparisons. Full account data,
result, CPI list, final return data and non-compute logs equal in all 30;
raw logs differ only in consumed-CU lines in four comparisons. Five first-run
comparator plants are rejected. The two PIN2 settlement cases use the
measurement-id verifier pair; the 81-case replay uses the Aspis-id pair.

Together these are 369 base/round outcome comparisons: 81 concrete cases,
30 scenario/budget comparisons and 258 sequential steps. F3's harness also
runs its instrumented and duplicate slots; those repetitions are not counted
as extra independent comparisons. No Lean fidelity run is claimed by these
LiteSVM tests.

## Disk and emission setup

Completed compiler caches under W/r2i/target were removed only after their
jobs exited. The X7 disk admission remained at 35 GiB. Three inactive source
trees' redundant historical results were pruned, preserving possible key
files unchanged (342 retained paths); the active source's results and the
original src-cand1 were untouched. `legacy-prune.tsv` records every action.
Source tar archives and completed public transaction trace files were then
compressed losslessly, with uncompressed and compressed hashes in
`compressed.tsv`. No wallet key was generated or removed by this task.

Fresh consolidated driver: lane copy W/r2i/x7/bin; source 21257e92f27;
outputs W/r2i/x7/runs/21257e92f27. Emission runs under a 6 GiB scope;
native compilation under 8 GiB. The post scope is also 8 GiB because it
contains native Lean library-write tests. `--no-sbf` reuses the three explicit
SBF builds of this source rather than building them again in the driver.

Opaque form-5 and form-6 boundaries are added to the lane configs. The grammar
checks wrong output arguments (form 5) and changed invoke errors (form 6)
before the real functions. The new site check pairs cfg-aware source counts
with raw Lean boundary-call counts: opaque bodies contain no emitted SDK
call, so a literal claim of an SDK call *inside* the emitted opaque body is
not made. The source has the one SDK site inside the boundary; Lean has one
call of that boundary and no direct forbidden SDK call. Source and emitted
second-site plants, and direct emitted SDK-call plants, run before the real
counts. The verifier is also checked for no invoke, invoke_signed or get.

Lane-only trust-map copies replace the disappearing SDK rows with the two
named boundary rows under the lead's classes at 82900be03b2. Their contracts
are retained assumptions, not discharged facts or an official research-map
update. No other trust class is intentionally changed. The emission still
needs its complete gate results and its raw-file hashes below.
