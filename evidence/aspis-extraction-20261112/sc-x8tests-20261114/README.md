# X8 differential tests on aspis-next 0e08c52c3ca (Stream C record)

Status: target not yet established. This is a test record. Nothing here is a proof.

## Base and patches

- Base: aspis-next 0e08c52c3ca (round 2e follow-up; trace feature split of 4e8dec876c7 plus tools/r1-cost-probe and two examples).
  Branch streamc/x8tests-20261114, test commit a2e8a2a9e20 on top of it.
- Patches: the ten patches of f8c521f75ed (evidence/aspis-extraction-20261112/tests/differential/*.patch on future-version),
  applied with `patch -p1` from the repository root. All ten applied cleanly (dry run, then real). Adaptations: none.
  Diff against base: 10 files, 2839 insertions, no deletions, test modules only. No non-test line changed.
- Reconciliation of 16 against 17: the X8 README says "all 17 new tests pass", but its own table lists 7 + 8 + 1 = 16 tests,
  and the sources contain 16 distinct `differential_*` modules (each name occurs once; `differential_against_pinned_plonky3`
  is an older function, not one of these). The count of 17 in the X8 README is a miscount. All 16 ran and none was dropped.

## Host steps (W = ~/project-offloads/future-version-20261111; logs stay on the host in W/sc-x8tests)

Scripts are X8's, copied with paths redirected to W/sc-x8tests (bin/fv_x8_tests.sh, fv_x8_builds.sh, fv_frz_build.sh,
fv_pool_build.sh; the only changes are the directories). Source trees: src-1 = base, src-2 = base plus tests, each the
archive of crates programs tools Cargo.toml Cargo.lock with the rest taken from src-cand1 as fv_frz_tree.sh does.
Cargo.lock sha256 7cc53354599b6c1567e23957a8cfd6469ace3e11d85edbbd5f26851b211db7cd in both. Test tree file hash
(crates programs tools) 8e8b1b94cc50c26f81c95efbafd7d471705a160447d6d3ceb95cde6b17c1e556. Toolchain 1.94.1 for tests;
cargo-build-sbf 3.1.13 for ELFs. fv_slot.sh scope MemoryHigh 6G, MemoryMax 8G, MemorySwapMax=0, under flock sc-slot.lock.

1. Tests job SC-X8T-tests-1: command `fv_slot.sh SC-X8T-tests-1 7200 bash sc-x8tests/bin/fv_x8_tests.sh SC-X8T-tests-1`.
   Exit 0 (script status PASSED; step 3 deployed exits 101 by design). Wall 29:31.67, peak RSS 1,617,212 kB,
   cgroup peak 2,136,637,440 B, swap 0, no memory events. Per-step: tests-steps.txt.
   Pass counts: verifier crate (prover aspis) 69/0; core 287 passed, 2 ignored; statement 295/0; client config filter
   15/0; pool crate 88/0; program tests two-transaction 95/0; deployed 68 passed, 25 failed (the known 25).
   New tests, deployed configuration: verifier crate 7/7, statement 8/8, core 1/1; client configuration 7/7. Total 16 of 16.
   Case counts are identical to X8-tests-1 for every test (wide_view 20429, relation_view 20438, final_rounds 20606,
   parse_shape 24117, parse_packed_shape 24118, scalar_factor 200060, polynomial 200061, poseidon 40225,
   composition_parts 40182, expand 280236, validate 306536, lane decoder 172316, encoder 313650, planner 300000,
   lane sequence 155296, selected_mask_value 201053), with the same outcome breakdowns.
2. ELF job SC-X8T-builds-1: `fv_slot.sh SC-X8T-builds-1 3600 bash sc-x8tests/bin/fv_x8_builds.sh 1`. Exit 0. Wall 8:06.97,
   peak RSS 650,904 kB, cgroup peak 1,995,763,712 B, swap 0, no memory events. Verifier built with features aspis and the
   devnet Pool and registry ids; Pool with the deployed feature list.

| Program | base (src-1) | base plus tests (src-2) |
|---|---|---|
| verifier | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea |
| Pool | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a |

Both equal the expected hashes and are identical with and without the tests.

## Outcome comparison

program-tests-deployed.outcomes and program-tests-two-transaction.outcomes (this directory) are byte-identical to
X8-tests-1's, and equal to NX6's (W/rounds/nx6/*.outcomes) after sorting both (NX6's file lists the same lines in a
different order). The 25 failures are the same 25 tests. No outcome changed.

## Not run

`#print axioms` and Lean replays are not part of this task. Differential tests compare bodies on the inputs tried only.
Host files outside W/sc-x8tests touched: receipts/SC-X8T-* (written by fv_slot.sh). After the run the cargo target
directory W/sc-x8tests/target was deleted (2.2 GB freed; free space went from 49 to 51 GB).
