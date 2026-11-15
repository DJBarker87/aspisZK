# R2I-B fixed-array follow-up

Status: target not yet established

Session zk-73. Source/tool record only; nothing here is a proof. Follow-up to
source `f75314f33946a170d44430cc4575102a6a034b53`, compared with the verbatim base
`677d4b17d78c19f2841d8f564bea8f485e5591d4`. Candidate source commit:
`d634ff96a62d499a5d9553e1fef4983efbc4b9ef` on `aspis/r2i-returndata-20261115`.

The production change is exactly five replaced lines: the signatures of
one-tx `emit_result`, `stage2_owned`, `stage2`, and `process`, plus
`Ok(encoded.to_vec())` becoming `Ok(encoded)`. The output carrier is the
encoder's fixed `[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES]` array (792).
No production line moves; entry and `set_return_data_v1` are unchanged, as is
all Pool production code. The source-line tables list every changed and
shifted test line against round 2i. Source changes do not establish resource
or model equivalence.

## Local checks

`cargo check --offline --locked -p aspis-r1-cost-probe-program --features
aspis,no-entrypoint --tests` passed. Local `cargo test` with these features
fails during LLVM code generation on the pre-existing Mach-O rejection of
`.rodata.aspis_pool_program_id`; no verifier execution is claimed on the Mac.
`cargo test --offline --locked -p aspis-pool --features
r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
--lib` passed: 111 tests, no failures, 59.83 s test execution. Each source tree
uses its own Cargo target directory. Logs are under `results/`.

The differential encoding comparisons now convert arrays only in test code.
The new native close test calls the real candidate entry, compares result,
all account fields, set sequence and seeded final return buffer with the
base `process` and `close_checkpoint` bodies copied verbatim into a test-only
scope. It checks zeroed checkpoint data, zero checkpoint lamports and the
full refund to the synthetic base account; no wallet or chain is involved.
Before the real comparison it challenges the same comparator with an extra
set and a changed refund. The Pool differential now has eight cases,
including wrong program plus wrong length (named
`InvalidVerifierReturnProgram`) and wrong length plus malformed bytes (named
`InvalidVerifierReturnData`), checked against the verbatim base dispatch;
wrong-error plants precede these comparisons. Host execution passed in R2IB-native-2 (default IDs separately from deployed IDs).

## Ordered host work

All host writes belong under `W/r2ib`; round 2i is read only. The copied
build scripts preserve build recipes and change only lane paths. The
`through-stack.sh` sequence submits capped tree, native-test, measurement,
deployable, Pool and stack jobs with unique `R2IB-*` attempts. Build caches
are removed after their step. Every script written is retained in `scripts/`.
The existing stack comparator is followed by a strict validator requiring
exactly 34 verifier and 28 Pool warning functions, each with identical
offsets. Its larger-offset and added-warning plants must fail first. Any
stack difference stops work before heap, round gate, replay or emission.

Host native tests passed: 2,400 synthetic handler cases (2,340 failures omit
clear), six encoding fixtures, five no-set entry errors and the explicit-empty
boundary control; 258 real-proof inputs/mutants, 46 accepted; one successful
real-entry close; eight Pool return-data cases. The first native attempt mixed
ID configurations and failed the synthetic fixture ID assertion; the real-proof
and encoding tests passed there. The second attempt separates configurations.

Shipping ELF SHA-256 (source d634ff96a62):

| Artifact | SHA-256 |
|---|---|
| Measurement verifier | 6d0b85c5bb502d86264b6092a17b0e0114169a4159369ae8ef1b420b1abf5806 |
| Deployable verifier | ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9 |
| Pool | ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e |

R2IB-stack-2 passes: verifier 34/34 and Pool 28/28 warning functions, all
head offsets identical, no new warnings. Larger-offset and added-warning plants
fail first. R2IB-stack-1 correctly failed when its collector mistakenly read the
outer slot summaries rather than the actual compiler diagnostics in the slot
receipts; it is not evidence of a compiler regression. The collector was fixed,
without rebuilding. Optional reached-by-name annotations use round 2i's LLBC;
the offset comparison itself uses only the two compiler-message inventories.

Heap probes use three separate patched source trees and six measurement-only
ELFs, with both Pool-ID configurations. The wrapper logs the deployed 256 KiB
bump allocator's cursor after the unchanged real handler. It does not allocate;
sol_log_64 logs the cursor, top-minus-cursor, success and heap length. These
patches never enter the code branch or the shipping ELFs. On all 11 accepted
settlement observations (seven of the 81-case replay, four F3 settlement/budget
observations), base = **103876**, round 2i = **104668**, candidate = **103876**
bytes. Thus the observed extra allocation is exactly 792 bytes, without extra
alignment in these runs. This follows R2G's top-minus-cursor probe convention;
including the separate reserved 8-byte allocator cursor word gives
103884 / 104676 / 103884 bytes. This is finite-input evidence, not an all-proof
heap bound. Missing-probe, candidate-regression and wrong-round-delta plants
fail before real comparisons. R2IB-heap-check-1 passes. The first heap replay
completed base cases but F3 omitted its required revision environment variable;
its missing output artifact required a retry. The retry retains the completed
base cases and reruns F3 into a fresh directory. Other copies run once.

## Round gate and unpatched runtime

R2IB-round-1 passes (34:20.29, peak RSS 1482752 KiB). Library 79; core 294
(two ignored); statement 296; client configuration 15; Pool 111; nine integration
binaries passed. Deployed program configuration has 107 tests, retaining the
same 25 historical failures with zero changed base outcomes, two intended
omissions and all 20 added tests passing. The two-transaction configuration
is retained: 105 tests, all passing. Mutant observed output is byte-identical
to frozen in all 156706 lines (including headers); deployed verdicts are
identical, with zero nonzero mark counts. Replay exit-1 cases on non-recorded
Pool artifacts remain expected conditions of the unchanged round recipe.

R2IB-compute-1 passes after four threshold plants fail. Peak is **1264085** CU,
versus head **1264035** (+50, +0.00395558%) and frozen **1262410** (+1675,
+0.13268272%). The 28 measured rows and all numeric compute fields are retained
in `results/compute.tsv` and `results/all-compute.tsv`. These gates measure
verifier invocation and Pool-own CU, not each internal Rust helper. Limits
remain +1% heaviest, +5% per measured component and +2% cumulative.

R2IB-litesvm-1: 81 fresh base/candidate comparisons; R2IB-f3-1: 15 scenarios at
two budgets, 30 fresh comparisons. Zero result, full account post-state, final
return-data, CPI-list or non-CU-log differences. Eleven and four raw-log pairs,
respectively, differ only in consumed-CU lines. Each comparator first rejects
its five field-mutation plants. Specs load the real coherent verifier ELF;
return bytes are not injected. Duplicate/instrumented F3 slots are not counted
as independent comparisons. R2IB-runtime-heap-coverage-1 confirms all 11
accepted unpatched settlement observations have the three-way heap measurement,
after missing-observation and duplicate-observation plants fail.

The earlier 258-step deposit comparison is reused, not rerun. The candidate
Pool ELF equals round 2i's, and that sequence makes no verifier call. Its full
account states, final return data and raw logs remain the earlier finite-input
record, at the raised 40M F3 budget. Thus 111 comparisons are fresh and 258
sequence steps are reused. See the parent record's sequence evidence.

## Emission and strengthened checks

Fresh Charon/Aeneas emissions and zero-edit native Lean compilation passed for
both programs. The emitted output-value check passes after Vec-output and
wrong-forwarding-argument plants fail. It checks `emit_result`, `stage2_owned`
and `stage2` return `Array Std.U8 792#usize`, `process` returns
`Option (Array Std.U8 792#usize)`, and entry converts the returned array with
`Array.to_slice output` and passes that slice to `set_return_data_v1`.

The bounded R2I-sites check now forbids the four direct syscall names
`sol_set_return_data`, `sol_get_return_data`, `sol_invoke_signed_c`,
`sol_invoke_signed_rust` on both source and emitted sides. Source checking
rejects renamed imports and imports of the selected SDK primitives, and counts
SDK references including function-value aliases. Emitted checking includes
alias right-hand sides and primitive leaf names, not only literal call syntax.
Controls cover source/emitted second sites, direct SDK calls, direct-syscall
second sites, aliased syscall/SDK imports, module aliases, function-value aliases
and grouped imports. Source scope remains the original three verifier and four
Pool files, cfg-filtered for host/SBF; emitted scope is the full raw Funs file.
This is a bounded syntactic check, not a general Rust name-resolution or runtime
contract proof. Its final raw report is retained with the gates.

R2I-RAC coverage now validates exactly one combined-call inventory row. A
context-aware LLBC helper traces the dispatch's receiver, instruction and
account-info operands through local reborrows and array `as_slice` to the
`runtime`, `instruction` and `infos` locals. The abstract interpreter captures
both resolved and unresolved trait calls at dispatch, checks that the modeled
opaque-boundary arguments preserve their values through the forwarding method,
and prints the binding on the actual inventory row. Coverage compares that row
with independently extracted LLBC operands. Controls reject a removed row,
two rows, wrong inventory binding, and a wrong account-info slice in a copy of
the actual LLBC (registry accounts in place of infos). Semantic controls reject
wrong modeled instruction and info arguments of the same abstract types before
retaining the original writable-owner and three legitimate exemption controls.

Focused terminal-root analysis and coverage pass. Two initial post attempts
failed in lane tooling, not translation: the new initialization did not skip
null trait-method entries; the next attempt reused a negative-test directory
which requires a fresh directory. Both reports/script versions are retained.
The loader guard was corrected and subsequent gate outputs use a fresh
directory. Neither emission nor native Lean compilation was repeated, and no existing gate or
frozen reference was loosened. Final post driver R2IB-d634ff96a62-post-3 passes: exit 0, 28:16.45,
peak RSS 2710928 KiB. Emission exit 0, 12:18.51, RSS 2540204 KiB; native Lean
exit 0, 2:09.99, RSS 3383508 KiB. The selected summary has 46 lines: all 42
verdicts pass, four lines are labels. Every one of the 196 raw gate lines,
including expected planted FAIL and legacy informational FAIL lines, is retained
in [results/gate-lines-final.tsv](results/gate-lines-final.tsv). The summary is
[results/emission-final/gates.txt](results/emission-final/gates.txt).

All form-5/form-6 controls pass after their wrong-argument/changed-error plants
fail. The real read-after-call run has 190 post-call reads and zero unexplained
reads; the old head and P1/P2 controls fail as expected. Y1 teeth are 24/24 and
write-order teeth 12/12 as expected. Borrow confinement retains one Pool and
two verifier accessor sites for review; this lane does not discharge those
obligations. EFX's unchanged duplicate function flags its uncompiled duplicate
boundary plant first, then zero flags on either real program (R2IB-duplicate-1).

| Raw Lean | Funs.lean SHA-256 | Types.lean SHA-256 |
|---|---|---|
| Verifier | 7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3 | 83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40 |
| Pool | af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13 | dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35 |

Verifier Types is byte-identical to round 2i. Exactly five verifier Funs
bodies differ: `process_r1_cost_probe_instruction`, `r1_pool_adapter.emit_result`,
`r1_pool_adapter.process`, `r1_pool_adapter.owned.stage2`, and
`r1_pool_adapter.owned.stage2_owned`; 1625 declarations compare identical. All
1034 Pool declarations compare identical, and its raw Funs/Types hashes match
the required pins. The declaration comparator strips documentation and collapses
whitespace; raw hashes are separately retained. See `results/*-body-diff.tsv`
and `results/lean-hashes.json`.

## Receipts and retained artifacts

[results/host-attempts.tsv](results/host-attempts.tsv) records all 37 host attempts,
exact argv, outer exit, wall, peak RSS, swaps, cgroup peak and limits. Raw receipts
are under `results/receipts/`. Five setup attempts have nonzero outer exits:
R2IB-native-1 (101, mixed fixture IDs), R2IB-stack-1 (1, wrong log collection),
R2IB-heap-replay-1 (1, missing revision environment),
R2IB-d634ff96a62-post-1 (1, null method entry) and
R2IB-d634ff96a62-post2 (1, existing negative directory). Each is retained with
its correction; final checks pass. The inherited text-only Pool write-order
diagnostic exits 1 as before and is informational, distinct from the selected
sequence gate which passes. No gate reference was weakened.

All nine ELF hashes (three shipping, six unshipped probes) are in
[results/elf-hashes.tsv](results/elf-hashes.tsv); gzip copies are in
`results/elfs/`. Builds pin the measurement Pool to
37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt and deployment/emission to
4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1, both with registry
9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q. Source archives, tree pins,
build environments and script hashes are retained. Script history preserves
versions used by failed attempts and the focused controls. `results/x7-changes.patch`
compares the final lane checks against round 2i's copies.

`results/host-bundles/` contains lossless bundles of full round, heap, runtime,
emission and failed-post evidence; originals remain under W/r2ib on the host.
The transport archive SHA-256 is
eb6a674a50171b35a0d3ff83fd1054bf1b162244fc53665680b8979efeda8921.
The local transfer was byte-checked. Compiler target caches and Python bytecode
under this lane were removed after use; raw emissions, native objects and
receipts are retained. The 35 GiB X7 disk threshold was kept. No process outside
this lane was signalled, pinned or otherwise changed.

## Behaviour and limits

Against base 677d4b17d78, successful stage2 sets remain changed from
`[empty, encoded792]` to `[encoded792]`; failures after stage2's length/magic
gate omit the former clear, while earlier failures set nothing on both sides.
Seeded native mocks can therefore retain their old bytes on those late errors;
actual runtime initialization already emptied the buffer on these paths and no
nested verifier call refills it. The loader can log nonempty return data before
failure in general; no blanket unobservability claim is made. Successful close
returns None, preserves a seeded buffer and sets nothing in the new real-entry
test. Every successful stage2 reaches the 792-byte encoder; there is no current
successful empty-output stage2 branch. Standalone empty boundary forwarding is
only a boundary test.

All 28 round-gate CU rows change by +50 against head (and +62 against round 2i).
Measured verifier invocation changes are +0.002439% to +0.002461%; Pool-own part
+0.028190% to +0.044490%. Native and SBF comparisons above find no additional
result, account, final-return-byte or non-CU-log difference on their listed
inputs. Internal output types and model obligations change. The parent record's
source-span changes against base remain historical; this follow-up moves no
production line and lists all test-line shifts separately.

No all-input/resource equivalence, all-proof heap bound, common-budget sweep,
prover emission, official trust-map update or independent review was performed.
Retained runtime/output contracts and the Pool's own output-effect limitation
remain obligations for the lead. Nothing here discharges them.

No proof work, deployment, chain transaction or key cleanup was performed.
Cargo-build-sbf generated nine program key files alongside the shipping and
measurement ELFs. They remain on the host under W/r2ib/out, restricted to 0600
with owner-only artifact directories. Only their public keys and paths enter
the evidence; no private key is copied into this record. No refund is attempted. No lead branch was moved. Status: target not yet established.
