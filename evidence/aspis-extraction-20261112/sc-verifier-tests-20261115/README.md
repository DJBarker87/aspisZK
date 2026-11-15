# Verifier differential tests, host check (Stream C record)

Status: target not yet established. This is a test record. Nothing here is a proof. Differential tests compare the
rewritten bodies with the frozen bodies on the inputs tried only.

## Base, head and commits

- Base: aspis-next cfcb11d3f2a. Branch streamc/verifier-tests-20261115.
- Lane commits (differential tests, cfg(test) only, no production line changed):
  d1d40eddcd2 (vt-a, round 2a shift edits), a1d42f16cd1 (vt-p1, verifier-program adapter), ec615c1ce4a (vt-p2, owned adapter),
  f9faec5320a (vt-c, ValidatedRecord::decode_k). Diff against base: 12 files, +4714 lines.
- Two fix commits made during this host check (test code only, cfg(test)):
  - a56c10c74bb: the entry-level sweep cases are built lazily (see "Memory finding"), and a per-crate test mutex
    (`differential_hook::LOCK`, poisoning ignored) is taken around every take_hook/set_hook swap. It adds a small cfg(test)
    module at the end of each of the three crate `lib.rs` files (aspis-core, aspis-r1-cost-probe, aspis-statement).
  - 2fb55442b62: the new syscall-stub tests and one EXISTING test share one lock (see "Parallel-run finding"). This edits a
    pre-existing test file (`adapter_rw_tests.rs`, two added lines at the start of
    `owned_adapter_native_differential_six_fixtures_and_1200_mutations`; no assertion changed). It was outside the
    "append-only or confined to the new test file" scope of the brief and is a separate commit that can be dropped.
- Head of this record: the commit that adds this directory, on top of 2fb55442b62.

## Host steps

W = ~/project-offloads/future-version-20261111, lane directory W/sc-vtests. Every job ran through W/fv_slot.sh under
`flock W/sc-slot.lock` with the scope MemoryHigh 6G, MemoryMax 8G, MemorySwapMax=0 (fv_slot.sh defaults); --jobs 4,
CARGO_BUILD_JOBS=4, offline. Toolchain 1.94.1 for tests, cargo-build-sbf 3.1.13 (platform-tools v1.52, rustc 1.89.0) for
ELFs. Cargo.lock sha256 7cc53354599b6c1567e23957a8cfd6469ace3e11d85edbbd5f26851b211db7cd in all trees. Source trees are
`git archive` of crates programs tools xtask audit scripts .cargo evidence results, the v8-r0 research directory and the
fixtures directory, plus the top-level files: src-1 = cfcb11d3f2a, src-2 = f9faec5320a, src-3 = a56c10c74bb,
src-4 = 2fb55442b62. Scripts are X8's with paths redirected (scripts/). Full per-step lines: steps.txt. Logs stay on the host.

| Job | Tree | What | Exit | Wall | Peak RSS (largest process) | cgroup peak | swap, memory events |
|---|---|---|---|---|---|---|---|
| SC-VT-builds-1 | src-1, src-2 | four SBF builds (verifier, Pool; with and without tests) | 0 | 6:47.83 | 651,376 kB | 2,012,573,696 B | 0, none |
| SC-VT-tests-1 | src-2 | existing suites, then program crate at default parallelism | 124 (3 h timeout, hang) | 3:00:00 | 1,601,260 kB | 6,530,502,656 B | 0; high 28,660,325, oom 0 |
| SC-VT-tests-2, -3 | src-2 | launch failures: exit 127 and 127 (wrapper bugs, nothing ran) | 1 / 127 | 0:00 | - | - | - |
| SC-VT-tests-4 | src-2 | existing suites (program crate with `--skip differential_`), new tests 1 thread, overflow off | killed by me | - | ps: 6,305,960 kB at the stall | scope killed, no receipt | - |
| SC-VT-focus-1 | src-3 | launch failure, exit 127 (wrapper bug) | 1 | 0:00 | - | - | - |
| SC-VT-focus-2 | src-3 | differential_stage2_entry alone, 1 thread, overflow off | 0 | 3:59.81 | 544,508 kB | 1,109,442,560 B | 0, none |
| SC-VT-par-1 | src-3 | program crate, default parallelism, overflow off | 1 (2 failures in two-tx) | 4:06.97 | 562,060 kB | 845,570,048 B | 0, none |
| SC-VT-par-2 | src-4 | same, at the final head | 0 (deployed step 101 by design) | 8:07.32 | 557,336 kB | 1,180,381,184 B | 0, none |
| SC-VT-on-1 | src-4 | new tests, 1 thread, overflow ON, seven configurations | 1 (the by-design failure, below) | 29:05.05 | 787,872 kB | 1,287,946,240 B | 0, none |
| SC-VT-off-1 | src-4 | new tests, 1 thread, overflow off, core/probe/statement at the final head | 0 | 9:31.47 | 779,116 kB | 859,607,040 B | 0, none |

Peak RSS is `/usr/bin/time -v` maximum resident set of the largest process in the job (the compiler dominates), not of the
test binary alone. Per-step values for each step are in steps.txt (maxrss_kb, cgroup_peak at step end).

## ELF identity (SC-VT-builds-1)

| Program | cfcb11d3f2a (src-1, without the tests) | f9faec5320a (src-2, with the tests) |
|---|---|---|
| verifier (aspis features, devnet Pool and registry ids) | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea |
| Pool (deployed feature list) | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a |

Byte-identical with and without the tests. Both hashes equal those X8 measured at 0e08c52c3ca. The two later commits
a56c10c74bb and 2fb55442b62 are cfg(test)-only, and the ELFs were NOT rebuilt for them. Their identity rests on the earlier
with/without-tests check above. (The cfg(test) module added to three `lib.rs` files is compiled out outside test builds.)

## Existing suites at src-2 (f9faec5320a), SC-VT-tests-1 and -4

verifier crate (prover aspis) 79/0 (X8: 69; the extra 10 are the new probe-crate tests); core 287 passed, 2 ignored
(unchanged; the QM31 tests need the fast-* features); statement (r0, pool-v1-kernel) 296/0 (X8: 295; plus
internal_linear_lazy); client configuration filter 15/0; Pool crate 88/0 (0 for the second target). Pool crate and these
suites were not rerun at the final head.

## Outcome comparison with the earlier records

At the final head (SC-VT-par-2, default parallelism, overflow off), the program-crate outcome lists with the new
`differential_adapter::` and `differential_p2::` tests removed are byte-identical, after sorting, to X8's
`program-tests-deployed.outcomes` (93 lines, 25 FAILED) and `program-tests-two-transaction.outcomes` (95 lines, 0 FAILED).
The 25 failures are the same 25 tests. With the new tests: deployed 80 passed, 25 failed; two-transaction 105 passed, 0 failed.
Full lists: program-tests-deployed-par2.outcomes, program-tests-two-transaction-par2.outcomes (105 lines each).

## New tests

Overflow checks ON (SC-VT-on-1) and OFF (SC-VT-off-1 at the final head for core/probe/statement; SC-VT-par-2 and SC-VT-focus-2 for
the program crate), 1 thread unless stated. Filter `differential_`.

| Crate and configuration | overflow OFF | overflow ON |
|---|---|---|
| aspis-core `--features fast-kmul,lazy-horner,fast-square` | 4 passed, 0 failed | 4 passed, 0 failed |
| aspis-r1-cost-probe default | 17/0 | 17/0 |
| aspis-r1-cost-probe `--features aspis` | 17/0 | 17/0 |
| aspis-r1-cost-probe `--features validated-decode` | 17/0 | 17/0 |
| aspis-statement default | 10/0 | 10/0 |
| program crate `--features aspis` | default parallelism: all 12 new tests ok (80 passed, 25 failed = the known 25) | 12 new passed, 1 failed |
| program crate `--features pool-adapter,private-leaf-salts` | default parallelism: 105 passed, 0 failed | 11 passed, 0 failed |

The program-crate overflow-ON failure is `rw_tests::owned_adapter_native_differential_six_fixtures_and_1200_mutations`, an
existing test that fails by design in the deployed (`aspis`) configuration (one of the 25) and that the filter
`differential_` matches by name. It is not one of the new tests. Under the narrower filter used on the Mac
(`differential_adapter`, `differential_p2`) the counts are 6 + 6 in the aspis configuration and 4 + 6 in the two-transaction one.

Case counts below are from the overflow-ON run (on-1-cases.txt, on-1-results.txt); the overflow-OFF logs are on the host and were checked for pass counts only, not diffed line by line against these.
QM31 mul 19,005,456; mul_add 19,005,456; square 2,232,328 (2,195,909 equal, 36,419 both panic, same message); merged_level
2,600,000; decode_k 2,378,742 per configuration (feature off: ok 1,289,620; validated-decode and aspis: ok 1,363,410, noncanonical 0;
panics 1,210 in both); base_query 234,000; base_fold 206,672; merged_keys 406,380; merged_tree 17,190; div_pass 1,049,305;
inactive_tensor 60,096; fibre_point 262,144; statement internal_linear_lazy 200,910 (20 panic in both); program crate:
validate_asq8 41,640, stage2 entry 116,040 (both configurations), registry split 19,072, scan_proof_buffer 10,456,
decode_lane 4,734, process dispatch 774, p2 registry V1 10,699 and V2 12,747, p2 validate/stage2 29,390 per fixture.
No differing input in any configuration.

## Hang finding (SC-VT-tests-1): probable cause, not proved

SC-VT-tests-1 ran the program crate at default parallelism and three tests stayed at "running for over 60 seconds" until the
3-hour timeout (exit 124): differential_stage2_entry, differential_validate_asq8 and differential_p2 validate_and_stage2 withdrawal.
The scope's cgroup peak was 6,530,502,656 B (6.08 GiB) with 28,660,325 memory.high events and no oom. In SC-VT-tests-4
(1 thread, `--skip differential_` for the existing suites) the new program-crate step stalled at differential_stage2_entry
with the test process at 6,305,960 kB resident, constant across checks, until the 30-minute step timeout. The constant resident
set at about the 6 GiB MemoryHigh and the memory.high event count make memory-pressure throttling the probable cause: the sweep
built the account images of every case up front (about 116,000 cases, each cloning up to seven account images) before running any.
It is not proved: no stack was taken of the stalled process and the unchanged eager code was not rerun with a larger cap
(forbidden). A thread deadlock is not excluded by this evidence alone, but the same test at 1 thread stalled the same way,
and the lazy form below, with the same locks, finishes in 29 s at 0.5 GiB.

## Memory fix (a56c10c74bb)

differential_stage2_entry, differential_validate_asq8 and the registry split now hold each case as a small recipe
(label plus a `Mutation` value) and build its account images when the case runs, dropping them before the next. The loops,
order and labels are the old ones; the case count is asserted equal to the earlier eager totals (41,640 and 116,040; asserted
under the one-transaction configuration, and equal in the two-transaction runs too: 41,640 and 116,040). The p2 sweeps
(`as_sweep`) already build one mutated world at a time and were not changed. Measured: differential_stage2_entry alone, 1 thread,
overflow off: test time 28.97 s, largest-process RSS 544,508 kB, scope peak 1,109,442,560 B (includes the compile).

## Parallel-run finding (SC-VT-par-1)

At default parallelism the two-transaction program tests had two failures: the existing
`owned_adapter_native_differential_six_fixtures_and_1200_mutations` (left Err(UnsupportedSysvar), right Ok(())) and the new
differential_stage2_entry (a mismatch at slot 0). Cause: both install process-wide syscall stubs
(`set_syscall_stubs`) and the existing test took no lock. 2fb55442b62 makes them share one lock. SC-VT-par-2 at that head:
deployed 80 passed and 25 failed, two-transaction 105 passed and 0 failed, no hang. In the deployed configuration the existing
test was already among the 25 failures, so the interference was hidden there.

## Wrapper failures

Three launches failed at once with exit 127 (tests-2, tests-3, focus-1), caused by wrapping a shell function in `timeout` or
`time` and a bad sed rename. Nothing ran. Fix: dry-run each wrapper outside the slot (`bash -n`, then the same wrapper with
`cargo` replaced by `echo`, exit 0) before queueing it. The slot hold of about 12 minutes on focus-1 was the wait for a free slot
under the flock, before the script started (its scope ran 0.24 s).

## Not run

The ELFs were not rebuilt at a56c10c74bb or 2fb55442b62. The Pool crate and the verifier/core/statement/client existing suites were
not rerun at the final head. The program-crate overflow-OFF runs were the default-parallelism runs (par-2) and the focused run, not a
1-thread run of all program tests. The two-transaction aspis-off 1-thread run of the new tests (SC-VT-tests-4 new-prog-twotx-off) was stopped. `#print axioms`
and Lean replays are not part of this task. The wide_view and relation_view tests print expected panic messages to stderr (they
are not silenced); that output is from cases where both bodies panic.

## Host cleanup

The cargo target directories W/sc-vtests/target (4.3 GB by du) were deleted; df free space went from 75.7 GB to 80.3 GB.
The source trees (src-1 to src-4, 332 MB each), the logs and receipts/SC-VT-* stay on the host. Files outside W/sc-vtests touched:
receipts/SC-VT-* (written by fv_slot.sh).

Tool record, nothing proved.

---

# Appendix: per-lane records (Mac runs, as written by each lane)

## Lane record: vt-a

### vt-a record (round 2a, bbda463e20c..6eccfb5dfa2), commit 2c1b832daab on streamc/vt-a-20261115

Frozen source for all tests: commit bbda463e20c (pre-round text), file:lines below; bodies copied verbatim by script from `git show`.
Common adaptations: frozen fn renamed frozen_<name>; `pub` / `#[inline(always)]` dropped; `#[inline(never)]` added on the frozen copy and
`black_box` on operands (first run of QM31 mul/fibre_point finished in 0-13 ms for 10^7 cases: the two identical bodies were being merged).
Run: `cargo test --release --offline --jobs 4 --lib -- <filters> --test-threads 1 --nocapture` (panic hook is silenced inside the tests; one thread keeps it
restorable). "on" = RUSTFLAGS="-C overflow-checks=on"; "off" = release default. Fixtures and results/ dirs were added to the sparse checkout (not tracked changes).
Wall times are the in-test timings (ms), default features; (aspis) = `--features aspis` for the probe crate.

| function (module) | frozen source | renames | cases | outcomes off | outcomes on | ms off / on |
|---|---|---|---|---|---|---|
| QM31::mul (aspis-core field.rs, differential_qm31_shift_edits, feature fast-kmul) | field.rs:960-976 | self->this, args | 19,005,456 | equal 19,005,456 | equal 19,005,456 (no panic possible: u32*u32 < 2^64) | 332 / 350 |
| QM31::mul_add (lazy-horner) | field.rs:1000-1016 | self->this, args | 19,005,456 | equal all | equal all | 382 / 528 |
| QM31::square (fast-square) | field.rs:1037-1052 | self->this | 2,232,328 | equal all | equal 2,195,909; both panic 36,419 (same message) | 57 / 2113 |
| fast_domain::fibre_point | fast_domain.rs:282-291 | name | 262,144 (all fibre indices) | equal all | equal all | 4 / 1 |
| multiproof::merged_level | multiproof.rs:388-426 | name | 2,600,000 | Some 514,598, None 2,085,402 | Some 514,598, None 1,722,632, both panic 362,770 (at+32 overflow, same message) | 4,769-13,856 / 41,039 |
| one_tx::base_query | one_tx.rs:427-452 | name | 234,000 | equal all | equal 144,000, both panic 90,000 | 299 / 5,925 |
| one_tx::base_fold | one_tx.rs:456-470 | name | 206,672 | equal all (no panic possible) | same | 683 / 501 |
| one_tx::merged_keys | one_tx.rs:874-888 | name | 406,380 | equal all (no panic possible) | same | 128 / 130 |
| one_tx::merged_tree | one_tx.rs:894-913 | name | 17,190 (6 fixtures, packed via one_tx::pack) | Ok 18, Merkle 15,481, Parse 1,691 | same | 3,837 / ~3,300 |
| sampler::qm31_div_pass | sampler.rs:8-18 | name | 1,049,305 | equal all | equal all (no panic possible) | 83 / 61 |
| Variant::final_len (transport.rs) | transport.rs:9 | self->this: Variant | 6 | equal all | same | 0 / 0 |
| Weights::inactive_tensor | weights.rs:390-399 | name; assoc fn -> free fn | 60,096 | Ok 58,720, Err 1,376 | Ok 40,099, both panic 19,997 | 85 / 7,731 |
| state_only_poseidon::internal_linear_lazy (aspis-statement) | state_only_poseidon.rs:308-333 | name | 200,910 | equal all | equal 200,890, both panic 20 | 96 / 88 |

With `--features aspis` (probe crate): all nine probe tests pass, off and on, identical case counts and outcome counts.
QM31 tests run with `--features fast-kmul,lazy-horner,fast-square` (without a feature the edited line is not compiled and the test is absent). Not run with aspis-core's other features.
Overflow semantics: with checks off a wild-limb input wraps in both bodies; with checks on both panic with the same message (compared by payload text).
No differing input found.

## Skipped (already covered)
- CM31::inv (field.rs): author's `cm31_inv_direct_call` (vectors_edges_and_random, plus ignored exhaustive_base_line) compares it with `inv_with(M31::inv)` including the zero panic; ran it, passes on and off. Frozen body is that expression; no new test.
- X8 modules exist for other functions (verifier.rs polynomial_full_range, one_tx relation_view/final_rounds/parse_packed_shape, candidate wide_view/parse_shape, weights scalar_factor, state_only_poseidon evaluate_..._oracle_projected): none covers a 2a function.
- sampler.rs has older frozen oracles for decode8/digits (lines ~259-280), not for qm31_div_pass; I added one.

## Not tested (out of scope)
Round 2a functions in pool_v1 (another lane): pair_forest_semantic_terminal::{validate_transition, append_level_packed_selector_tensor, add_value_lanes}, pair_forest_copy_terminal::{Selectors::row, accumulate_endpoint_selector_tensor_basis, link_weight}.
Also the edit at one_tx.rs:1666 is inside an existing test (test code, not a verifier function).

## Notes
- Shift amounts reachable: base_query/base_fold shift by constant 31; merged_keys/merged_tree by 8; div_pass by 32; fibre_point 9; merged_level 1; final_len 2 or 4; inactive_tensor bit 0..15 (u16 mask); poseidon the 15 SHIFTS values 0..16 (each lane alone exercised). Edge shift amounts beyond these cannot be received by the functions.
- Program crate / link_section: not needed (no program crate touched).

## Lane record: vt-p1

### vt-p1 record: round 2b verifier-program adapter differential tests

Commit 1714fc01d8e on streamc/vt-p1-20261115 (base a2e8a2a9e20). Files: programs/r1-cost-probe/src/r1_pool_adapter.rs
(5 appended lines: a cfg(test) `#[path]` module declaration) and the new
programs/r1-cost-probe/src/r1_pool_adapter_differential_tests.rs (module `r1_pool_adapter::differential_adapter`).
Production text: `git diff a2e8a2a9e20 -- r1_pool_adapter.rs` shows only the five appended lines.

## Frozen sources (commit 2c4e41d232e, verbatim in `differential_adapter::frozen`)
- r1_pool_adapter.rs 491-552 decode_lane_from_pool_release; 554-701 authenticate_invariant_release_registry
  (AccountInfo, single check); 703-809 authenticate_asq8_accounts; 841-872 scan_proof_buffer (one-tx variant);
  950-985 validate_asq8 (AccountInfo).
- r1_pool_adapter_owned.rs, whole file (1-640): the deployed entry path (stage1, stage2, the single registry check
  on OwnedAccount, validate_asq8 on OwnedAccount).
- Renames: only `super::super::` -> `crate::` (9 sites in the owned file, two modules deeper). Added, not frozen:
  `t_*` wrapper functions (t_scan, t_decode_lane, t_validate_asq8, t_registry, t_stage1, t_stage2).
- `frozen` glob-imports the unchanged helpers of the real adapter.

## Tests (aspis = `--features aspis`; nonone = `--features pool-adapter,private-leaf-salts`)
| test | compares | cases (aspis) |
|---|---|---|
| differential_scan_proof_buffer_one_tx (aspis only) | new one-tx scan vs frozen | 10456: ok 4790, length 38, decode 5118, tag 510, re-encode 0 (branch not reachable by these inputs), panics 0 |
| differential_validate_asq8 | AccountInfo validate_asq8 (result, accounts, statement bytes, proof length) | 41640: Ok 24852, InvalidAccountData 13272, InvalidInstructionData 3112, Custom(17) clock 240, InvalidArgument 104, NotEnoughAccountKeys 32, AccountBorrowFailed 28, panics 0 |
| differential_registry_check_split | owned entry (two helpers) vs frozen owned entry (single check), plus the frozen AccountInfo single check as predictor of the entry result | 19072 entry pairs; single check ok 2856 / err 11028; panics 0 |
| differential_stage2_entry | stage2 and stage1 vs frozen owned stage2/stage1 | 116040: InvalidInstructionData 77744, InvalidAccountData 37604, Custom(17) 320, InvalidArgument 288, AccountBorrowFailed 84, panics 0 |
| differential_process_dispatch (aspis only) | process dispatch: first bytes 4/5/6 not admitted and routed to stage 2; stage-1 tags | 774 |
| differential_decode_lane_from_pool_release | new array comparison vs frozen iterator `any` | 4734: ok 1423, err 3311 |

Inputs: two statements (transfer-1023, withdrawal-13 fixtures, request/Pool/registry images consistent with them)
x registry v2 / v1; every account: signer/writable/executable, owner, key aliasing, truncate/extend, data mutably
borrowed, account-count changes; byte flips of every account (3 patterns) and of the request; request lengths;
slots 0/1/149/150/151/MAX; entry status and activation/retirement windows; all 256 values of each of four bumps;
policy flags; unsupported Clock. Compared: result (or panic text), every account's final data and lamports,
return data.

## Results (release; overflow checks ON = RUSTFLAGS="-C overflow-checks=on", OFF = default release)
- aspis OFF: 6 passed, 18.6 s test time (25.0 s wall incl. incremental build). aspis ON: 6 passed, 20.3 s (28.3 s).
- nonone OFF: 4 passed, 19.1 s (27.6 s). nonone ON: 4 passed, 21.3 s (43.3 s).
- Teeth (scratch copy only, reverted): scan tag offset +1 -> 4 tests fail; owned v1 registry drops is_active_at ->
  registry and stage2 tests fail; lane header 73 -> 74 -> lane, stage2, validate tests fail.
- No differing input found.

## Not tested / limits
- Acceptance of a real Aspis-format proof: no one-tx proof fixture is in tree (the fixtures are the two-transaction
  S2 format). The proof buffer is a filler of the right length with the S2 tag; the proof verifier rejects it
  (InvalidInstructionData) in both old and new. All checks before the verifier, including the registry check, are
  exercised on accepting values. The proof verifier itself (crates, other lane) is not part of this test.
- The two registry helpers are private to the `owned` module and cannot be reached from the allowed file set, so the
  composition is tested through the entry (stage2), where an unchanged-bodies oracle (frozen owned file) runs on
  the same accounts, and against the frozen AccountInfo single check.
- `msg!` prints directly on native targets (not through the stubs), so log lines are not compared. Return values
  are, and the log literals have their own existing test.
- Panics: none occurred; all calls are wrapped in catch_unwind and compared.
- `process` pre-round arms 4/5/6 (lifecycle) are compiled out under one-tx, so there is no frozen counterpart;
  the test checks they are not admitted by pool_route and route to stage 2. close_checkpoint is covered by the
  existing test close_checkpoint_write_boundary.
- Existing tests, aspis config: 25 of 93 in the program crate's unit tests fail before and after (stage-1 and
  fixture-differential tests written for the two-transaction path); not touched.

## Environment
- Mac, cargo 1.93.0, offline. The program crate test binary needs the two `#[link_section]` attributes commented out
  on macOS (also in r1_pool_adapter_original.rs): done ONLY in a scratch copy (scratchpad/vt-p1-scratch), never
  committed. The sparse worktree needed extra sparse paths (docs/research/v8-r0-zk-20261009/{refine/*,z4,c3},
  fixtures transfer-1023 and withdrawal-13, audit/poseidon-pair-probe, xtask) for the workspace to load; sparse
  configuration only, nothing tracked.
- Test stubs: syscall stubs (Clock slot) are process-wide; the tests take one lock. Run them as
  `cargo test --release -p aspis-r1-cost-probe-program --features aspis --lib differential_adapter -- --test-threads 1`.
- Peak memory not measured; well under 8 GiB (4 jobs).

## Lane record: vt-p2

### vt-p2 record (round 2b, owned adapter)

Commit 70531a00d13 on streamc/vt-p2-20261115 (base a2e8a2a9e20). File: programs/r1-cost-probe/src/r1_pool_adapter_owned.rs, module `differential_p2` appended at the end (1017 lines added, none changed; prefix byte-identical to a2e8a2a9e20).
Round 2b changed three functions in this file (git diff 2c4e41d232e 8ba85f1946b): authenticate_invariant_release_registry (split into authenticate_release_registry_v2 / _v1, `#[inline(always)]`), validate_asq8 (`ok_or(NotEnoughAccountKeys)` to match), stage2_owned one-tx variant (`checked_add ... ok_or` to match). Nothing else in the file changed. The non-one-tx stage2_owned is unchanged.

## Tests (all in mod differential_p2)
| function | frozen source | renames | tests |
|---|---|---|---|
| authenticate_invariant_release_registry | 2c4e41d232e:programs/r1-cost-probe/src/r1_pool_adapter_owned.rs:148-295 | fn name -> frozen_authenticate_invariant_release_registry | differential_authenticate_invariant_release_registry, registry_check_order, registry_dispatch_follows_deployment_flag |
| validate_asq8 | same file:410-446 | fn name -> frozen_validate_asq8 | differential_validate_asq8_and_stage2_owned_{transfer,withdrawal}, validate_and_stage2_check_order |
| stage2_owned (one-tx) | same file:520-568 (incl. doc comment) | fn name -> frozen_stage2_owned_one_tx; `validate_asq8(` call -> `frozen_validate_asq8(` (full pre-round chain); `super::super::` -> `super::super::super::` (one module deeper) | same tests, cfg(feature="one-tx") |

Frozen text verified present verbatim (after those renames) by a script comparing the file with the pre-round blob.

## Inputs
- Registry: baseline v1 and v2 worlds (real PDAs, find_program_address). 34 single account/policy knobs, all pairs (561), every single bit of the registry and entry images, 6000 random compositions (up to 4 knobs, 3 bit flips), activation/retirement/status/slot grid (4 statuses x 6 x 8 x 13 slots). Distinguishable errors (Custom(101) registry data, Custom(102) entry data) make check order observable. Counts: V1 10699 cases (721 Ok, 9821 InvalidAccountData, 134 Custom(101), 23 Custom(102)); V2 12747 cases (1234 Ok, 11319 InvalidAccountData, 151 Custom(101), 43 Custom(102)).
- validate_asq8 / stage2_owned: world built from the frozen transfer-1023 and withdrawal-1023 ASF8 fixtures (as adapter_rw_tests), seven OwnedAccounts. Mutations: account count 0..9, per-account owner/signer/writable/executable/bytes Err/length Err/key aliasing/length edges (0,1,len-1,len+1,len+2)/bit flips (all bits for the candidate prefix, request and small images, strided elsewhere)/proof tag byte all 256 values, request length edges, every request bit, slot Err/0/1/MAX, program key; 8000 random compositions of 2-4. 29390 cases per fixture (per function; aspis config). Outcomes (transfer, validate_asq8): 11159 Ok, 14627 InvalidAccountData, 3468 InvalidInstructionData, 91 InvalidArgument, 14 NotEnoughAccountKeys, 2 UnsupportedSysvar, 21 distinct Custom codes. stage2_owned: 0 Ok (see limits), 14642 InvalidInstructionData (verifier rejects the zero proof body or an earlier gate), 14627 InvalidAccountData, 89 InvalidArgument. Panics and results compared with catch_unwind; no panic observed in either.
- Ordering: registry_check_order (11 cases per mode, expected error fixed), validate_and_stage2_check_order (about 12 fixed-expectation cases).
- Result: no differing input.

## Runs (release, --jobs 4, CARGO_BUILD_JOBS=4, offline)
Scratch copy outside the repo (link_section attributes deleted in r1_pool_adapter.rs and r1_pool_adapter_original.rs; the test binary does not link on macOS otherwise). Not committed.
| config | overflow checks | result | test wall |
|---|---|---|---|
| --features aspis | off (release default) | 6 passed | 4.07 s |
| --features aspis | on (RUSTFLAGS=-C overflow-checks=on) | 6 passed | 3.92 s |
| --features pool-adapter,private-leaf-salts (two-tx) | off | 6 passed | 2.34 s |
| same | on | 6 passed | 3.03 s |
Build time per configuration 40-65 s. Peak memory well under 8 GiB (not measured with a tool).
Sensitivity check (scratch only): dropping `registry.is_paused()` from the current v2 helper makes the registry test fail (bit flip of the paused flag); a changed error code on the statement-validation line in the current stage2_owned was NOT detected (see limits).

## Limits
- validate_asq8 `accounts.first()` None branch: unreachable, since authenticate_asq8_accounts already rejects len != 7 with NotEnoughAccountKeys (same value). stage2_owned `checked_add` overflow and `proof_data.len() != proof_end`: unreachable (proof_length is a constant, scan_proof_buffer already enforces the length). So the three round-2b edits are tested only for the reachable behaviour; the dead branches cannot be exercised from outside.
- stage2_owned one-tx success path (Ok) and the later errors (statement validation, proof_length mismatch) were not reached: no valid one-tx proof fixture exists in the tree, and the zero proof body is rejected by the verifier. A mutation of the statement-validation error code was undetected.
- Existing tests in the program crate (r1_pool_adapter_original checkpoint tests, etc.) fail under --features aspis in the scratch run (25 failures, old proof format fixtures); not related to this lane, not investigated.
- The worktree sparse set was extended locally (docs/research/v8-r0-zk-20261009/{refine,z4,c3/build,c3/check}, audit, xtask, and the transfer-1023 and withdrawal-1023 fixture directories) to build; test code includes both fixtures via include_bytes!(CARGO_MANIFEST_DIR/../../docs/research/100bit-spend-path-20261013/evidence/format-adopt-20261019/fixtures/{transfer,withdrawal}-1023/r1-s2-public-asf8.bin), already tracked files.

## Lane record: vt-c

### vt-c record (round 2b, r1_wire.rs) — commit 06ab3cfe77e on streamc/vt-c-20261115

Already covered before this lane: `mod ok_or_explicit_match` (r1_wire.rs, author's) covers validate_record_fields, parse_record, parse_record_at
(frozen 2c4e41d232e:r1_wire.rs 51-60, 141-157, 410-421). Round 2b changed exactly those three plus the `validated-decode` copy of decode_k
(2c4e41d232e:..:271-302). The pinned (not(validated-decode)) copy of decode_k is textually unchanged. So the only uncovered changed function was decode_k.

## Test: r1_wire::differential_decode_k::same_result_and_panics
- Function: ValidatedRecord::decode_k<N> (live copy chosen by feature).
- Frozen source: 2c4e41d232e:crates/aspis-r1-cost-probe/src/r1_wire.rs:238-264 (pinned) and :271-302 (validated-decode), verbatim.
- Renames: `decode_k` -> `frozen_pinned_decode_k` / `frozen_validated_decode_k`; `&self` -> `this: &ValidatedRecord<'_>`, `self.` -> `this.`. Nothing else (doc comments/cfg attributes dropped; the validated copy's body is compiled in every configuration).
- Live vs frozen: compares live with the frozen copy of the same feature configuration (all inputs, results and panics via catch_unwind). Also, on records whose low 16-byte halves are canonical, checks frozen pinned == frozen validated == live.
- Inputs: N = 1,2,3,28,29 (crate uses 1, 28, 29); rows 0,13,14,20,25,29 plus random rows; framed lengths 0..(5+32*(31+N)+3) with offsets 0..nvals+2 and overflow offsets (usize::MAX, MAX/32, MAX/32+1, 2^59, ...); every byte value at every payload position of an N+1-value record; 20,000 random strings per N.
- Cases per config: 2,378,742 total (N=1: 184,208).
  - feature off: ok=1,289,620 invalid_row=512,726 length=501,396 noncanonical=73,790 panics=1,210 (panics = framed shorter than 5 bytes, both copies panic alike).
  - feature on (validated-decode and aspis): ok=1,363,410 invalid_row=512,726 length=501,396 noncanonical=0 panics=1,210.
- Result: PASS in all six configurations, no differing input.
- Wall time (test only, release): 0.4-0.75 s each; full command incl. compile: overflow-checks off: none 35.9 s, validated-decode 12.7 s, aspis 22.6 s; on: 52.0 s, 12.5 s, 20.1 s. Run as `cargo test --release --offline --jobs 4 -p aspis-r1-cost-probe [--features validated-decode|aspis] --lib differential_decode_k -- --nocapture --test-threads 1`, RUSTFLAGS="-C overflow-checks=on|off". CARGO_TARGET_DIR outside the worktree.

## Environment notes
- The sparse worktree lacked path-dependency/include! directories; added via `git sparse-checkout add` (not committed, no tracked file changed): docs/research/v8-r0-zk-20261009/{refine/writers,refine/blockwriters,refine/poseidon,refine/diffharness,z4,c3/build,c3/check}, audit/poseidon-pair-probe, xtask, docs/research/100bit-spend-path-20261013/evidence/format-adopt-20261019/fixtures.
- Test installs a silent panic hook for its duration and restores it.

