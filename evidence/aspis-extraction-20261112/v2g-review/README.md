# Review of round 2g, the Pool deposit's repeated lane validation removed (lane V2G)

Tool record, nothing proved. Status: target not yet established.

Reviewed: branch `aspis/r2g-deposit-20261115` at 568e34ed9c340994207c3f2011c9667790e1901d against its base
`aspis/r2f-cpi-read-20261114` at 093bd37aef4b828cde1c252c5e3eddb11751822d (the round 2f fix). The frozen deployed
source 3d700effcab was read for context only. `git diff 093bd37aef4 568e34ed9c3` touches two files: a new
`impl IncrementalMerkleTreeV1` block with one method, `append_one_to_validated_with_empty_roots`, after the last item
of `crates/aspis-statement/src/pool_v1/incremental_merkle.rs`, and in `programs/aspis-pool/src/pair_forest.rs` the
call on line 1091 of `prepare_deposit_append_v1` plus a test module at the end of the file.

The claim tested: no input changes the deposit's accept or reject decision, error code, account post-states or
return data; only compute drops. I formed the view below from the code and from my own tests before reading the
authoring lane's record (`r2g-deposit/README.md`). Section 6 compares the two.

## 1. Result

I found no input for which the round changes the deposit's decision, error code, any account after the call, the
cross-program calls it makes, or the sequence of heap requests, when the compute meter is left out. The removed call
ran `validate_with_empty_roots(&POOL_V1_PAIR_EMPTY_ROOTS)` a second time on a tree value that the lane decoder had
already passed through the same function with the same table in the same instruction. Nothing changes that value in
between, the function is pure and has no panic site, and it allocates nothing. After it, the base and the round run
the same `append_one_core_v1` call with the same arguments and the same error mapping.

The on-chain outcome does change through compute, which is the intended effect: see F1. Within the compute meter, the
evidence is reading (section 3), an in-process black-box differential of the handler on 2,258 inputs in both build
profiles (F2), three planted violations that the differential detects (section 4), and SBF builds of both trees
(F3, F4).

## 2. Findings

Each finding gives the input, the expected (base) outcome, the observed (round) outcome, and how it was checked.

**F1. Compute-limited deposits change outcome (intended; not re-measured by me).**
- Input: a deposit into a lane that holds N >= 1 leaves, in a transaction at the 1,400,000 compute limit, or any
  deposit whose transaction sets a compute limit between the round's consumption and the base's.
- Base: fails for compute (`ProgramFailedToComplete`). The frozen program fails the same way: its deposit into a
  non-empty lane measured 2,003,720 to 2,020,775 units in `f3-hostsbf/README.md`.
- Round: completes.
- How checked: by reading only. The round's deposit path is the base's without the second validation of twenty
  node compressions, and the round's Pool `.text` is 544 bytes shorter (F4). The figures are the authoring lane's
  LiteSVM measurements and F3's, not mine: base 1,742,291 to 1,759,451, round 1,333,709 to 1,351,159, and 0 of 256
  deposits over the limit against 255 of 256. This is the only class of input I know of whose on-chain outcome
  differs. It holds relative to the base and also relative to the frozen deployed program.

**F2. No difference within the compute meter: none found.**
- Inputs: 2,258 deposit handler inputs (`tests/v2g_review.rs`).
  - 932 consistent lanes with random frontier contents. The counts are 0 to 9, every 2^k - 2, 2^k - 1, 2^k and
    2^k + 1 up to 2^20, 254 to 257, 511 to 513, 767, 768, 2^20 - 257 to 2^20 - 255, 2^20 - 3 to 2^20 - 1 and 2^20
    (four lanes each), plus 600 uniformly random counts in 0..=2^20.
  - The page mode follows the count: genesis at 0, with the fresh page alternately program-owned zeroed and
    system-owned empty (created through the System program); same page; rollover when the count is 255 modulo 256, including
    the last append, from 2^20 - 1 into page 4096. 33 of the consistent inputs created their page through the System
    program (two calls); the others made the token call only, or no call (full lanes).
  - 1,326 mutated lanes: 51 counts times 26 mutations. The mutations cover the root, active and inactive frontier
    slots, the count (plus or minus 1, 2^20 + 1, 2^63, u64::MAX, 2^20, 2^20 - 1 with a recomputed root, one bit
    flipped), non-canonical limbs in the root and in active and inactive slots, the lane and tree header depth bytes,
    the lane id byte, the stored bump, the stored master, a reserved byte, the image one byte short and one byte long,
    the lane account read-only, and the lane account owned by another program.
- Base and round: identical on every input, field by field. That covers the result (928 consistent lanes accepted;
  the 4 full lanes `TreeFull`, 0x41532004; mutated: 110 accepted, the rest rejected as in `results/local/mutated-outcomes-by-kind.txt`),
  every account after the call (key, owner, lamports, flags, data, hashed), the CPI log, and the complete sequence of
  alloc, alloc_zeroed, realloc and dealloc requests with size and alignment.
- How checked: the same test file is compiled into a scratch copy of each tree. It calls
  `process_pair_forest_deposit_with_runtime_v1` with a test runtime and writes one line per input; the two files are
  compared (`tests/compare.py`, `results/local/comparisons.txt`).
  - Debug profile (overflow checks on) and release profile (overflow checks off, as deployed). Both profiles give the
    same files: valid sha256 fd6bb22f..., mutated cd477cbe... (`results/local/record-files.sha256`).
  - The deployed Pool feature list (`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`;
    `pair-forest-deposit-invariant-audit` is not in it).
  - One cargo target directory per tree (O3).

**F3. The verifier program does not reach the new method: none found.**
- Input: the verifier build (`programs/r1-cost-probe`, features `aspis`, measurement ids Pool 37hdATMk..., registry
  9pWwAcBg...).
- Base: 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea. Round: the same hash.
- How checked: my own SBF builds of both trees (`V2G-sbf-2`, recipe of `host/fv_emit_sbf.sh`, cargo-build-sbf 3.1.13,
  platform-tools v1.52). By grep, the only call of the new method in `crates`, `programs` and `tools` is
  `pair_forest.rs:1091`. The verifier depends on `aspis-statement`, not on `aspis-pool`.

**F4. SBF build differences of the Pool: none beyond the removed code.**
- Input: the Pool build at the deployed feature list.
- Base: 7a09923099942843f31cc0d0108aa7fba705db0a6d2fdce7c3f71cab6d9d8e5c (347,784 bytes). Round:
  ceac79480d82910b1d3864fc4c5cf4836afee79c07d251b3d71f848eea9e76bd (347,240 bytes).
- Observed:
  - The stack-offset messages are byte-identical (28 for the Pool, 34 for the verifier, mangled names and offsets
    included), and none is in a deposit or tree function.
  - `.rodata` is byte-identical (sha256 of the hex dump 19737372..., so no panic location or constant changed).
  - `.text` is 0x220 = 544 bytes shorter, and every later section moves by that amount.
  - The ELF is stripped (2 function symbols), so no per-function comparison was possible.
- How checked: `V2G-sbf-2`, `V2G-elfsyms-1`, `V2G-rodata-1` (`results/host/`).

## 3. The five questions

**(1) Was the tree the new method receives validated exactly as the removed check validated it? Yes.**
- `prepare_deposit_append_v1` has one production caller, `load_deposit_inputs_v1` (pair_forest.rs:1249). It passes
  the `Box` that `decode_deposit_lane_box_v1` returned at line 1242. The binding is immutable and the data is a copy,
  not a reference to the account. Between the two lines there is only the capacity check (1243) and the leaf digest.
- At the deployed features the decoder is `decode_lane_account`. It calls
  `decode_pool_v1_pair_forest_lane_state_v1(&data, &POOL_V1_PAIR_EMPTY_ROOTS)`, which goes through
  `IncrementalMerkleTreeV1::decode_with_empty_roots`, `ValidatedIncrementalMerkleTreeV1::decode` and `from_parts`
  to `validate_with_empty_roots(empty)`. That is the function, and the table, that the removed
  `append_one_with_empty_roots -> from_parts` ran.
- Table: the same `const` (`crate::empty_roots::POOL_V1_PAIR_EMPTY_ROOTS`, one import in pair_forest.rs, not
  shadowed).
- Depth: `POOL_V1_TREE_DEPTH` in both; `POOL_V1_PAIR_TREE_DEPTH` is defined as it.
- Count bound: `> POOL_V1_LEAF_CAPACITY` in both, equal to `POOL_V1_PAIR_CAPACITY`, plus the decoder's own
  `> POOL_V1_PAIR_CAPACITY` check.
- The other decoder, `decode_lane_account_from_program_invariant_v1`, is selected only under
  `pair-forest-deposit-invariant-audit`. The same feature removes the changed line (`cfg` on both functions), and the
  feature is not deployed. The Pool's features do not reach the statement crate (dependency features
  `["pool-v1-kernel"]` only).
- Tested: `v2g_decoded_lane_passes_the_removed_check` checks 20,000 seeded images (5,732 decoded; the second
  validation was Ok on each). `v2g_new_method_equals_base_call_on_validated_trees` checks 40,000 validated trees at
  counts over the whole range, 8,139 of them full; the new method's value equals `append_one_with_empty_roots`'s on
  each.

**(2) Could the removed check return an error the decoder had not already returned? No.**
- `validate_with_empty_roots` can return `IndexOutOfRange` (count > 2^20), `NonCanonicalFrontier`, `RootMismatch`,
  and `TreeFull` through `reconstruct_nonfull_root`; the last is unreachable inside its `< capacity` branch. The
  decoder runs it first on the same value and maps any error to `InvalidAccountType`. So the base's
  `StateHistoryMismatch` from the second instance was unreachable.
- The capacity errors keep their places: the handler returns `TreeFull` for count >= 2^20 at line 1243, before the
  append. `append_one_core_v1`'s own `TreeFull` is still the first statement the round runs, mapped to
  `StateHistoryMismatch` as before; it is unreachable in both.
- Tested: the count mutations of F2 (count + 1, - 1, 2^20, 2^20 + 1, 2^63, u64::MAX) give the same code from both
  trees.

**(3) Panics, overflow, heap. No difference.**
- Panics: the removed code has no panic site. Its indexing is at `level < 20` and `level <= 20`, its shifts are by
  less than 20, and it does no arithmetic beyond `level += 1`.
- Overflow: the round's `append_one_core_v1` computes `leaf_index + 1` only after `leaf_index == 2^20` was excluded,
  and the handler excluded `>= 2^20` before that. So the setting of overflow checks does not matter on the deposit
  path. Both profiles were tested (F2).
- Heap: neither the removed code nor the new method allocates. The only allocations of `prepare_deposit_append_v1`
  are its two `Box`es, unchanged in size and order. The handler's heap request sequence is identical on all 2,258
  inputs, mutated and malformed lane accounts included.
- More allocation from any input: by reading, no input can make the round allocate more. Every path of the round
  issues the base's requests, and the removed work issued none. Plant P2 (section 4) shows the trace detects a single
  extra 24-byte allocation.
- SBF stack: the stack messages are identical (F4). The round's call depth on the deposit is at most the base's.
- Not measured: the SBF heap figure (see section 7).

**(4) Is the new method reachable from the verifier? No.** See F3: same verifier ELF hash at base and round.

**(5) Do the round's differential tests compare against the frozen body, and do their inputs reach the corner cases?**
- `frozen_prepare_deposit_append_v1` is the frozen text of `prepare_deposit_append_v1` (verified: lines 918-951 of
  3d700effcab equal lines 1076-1109 of 093bd37aef4). It calls the round tree's shared crate. That crate is the
  base's plus the new method, not the 3d700effcab crate. So the tests compare the round against the base's body,
  which is the right comparison for this claim; "against the frozen body" holds for the Pool function's text only.
- Inputs: lanes at 16 counts up to 511, built by real appends. The negatives are at 6 counts (0, 1, 3, 254, 255,
  256), with canonical mutations of the root, frontier and count only.
- The inputs do not reach:
  - counts near capacity (the last append at 2^20 - 1, the full tree);
  - counts above capacity (skipped with `continue`, 23 of 1,200);
  - non-canonical limbs;
  - header and account mutations;
  - random frontier contents;
  - the handler past `prepare_deposit_append_v1`; the comparison is of its return value only, with no account
    states, CPI log or heap.
- They pass on the round in my run, with a target directory of its own: "decoder rejected 950, decoder accepted 227,
  frozen append alone rejected 950", as in their record. They fire on plant P1 (the negative test; 1 of 2) and on P3
  (2 of 2). They do not fire on P2, the heap-only plant, which their design does not cover. The full-range and
  malformed cases are covered by F2.

## 4. Planted violations (each check shown to fire)

`plants/plant.sh`, applied to a scratch copy of the round tree with the review tests, one plant at a time, debug
profile, target directory `target-plant`:

| Plant | Change | Review tests | Round lane's x2g tests |
|---|---|---|---|
| P1 | check A skipped: `decode_with_empty_roots` returns the tree without validation | mutated: 392 of 1,326 results differ from the base, 219 states (the round accepts and writes lanes the base rejects); `v2g_decoded_lane_passes_the_removed_check` fails | negative test fails |
| P2 | one extra 24-byte `Box` in `prepare_deposit_append_v1` | results, states and CPI logs equal; the heap trace differs on all 1,038 inputs that reach the append (928 + 110) | pass (not covered by their design) |
| P3 | the new method first validates against the note-tree table `pool_v1_empty_roots()` | consistent lanes rejected (`StateHistoryMismatch`), the test stops; mutated: the 110 accepted inputs differ; the round-only equality test fails | both fail |

The same P1 plant on the base (`results/local/comparisons.txt`, last two lines; `runs.txt`, `base-plant-P1`): every mutated lane the decoder no longer rejects is still
rejected, by the second validation, with `StateHistoryMismatch` instead of `InvalidAccountType`, and no account
changes. Round + P1 against base + P1: 219 inputs that the base rejects, the round accepts and writes. See O1.

## 5. Observations (no outcome change)

**O1. Check A is now the deposit's only check of the stored root/frontier relation.**
- The successor encoder's validation (D) does not detect a source that A did not validate. `append_one_core_v1`
  recomputes the new root from the frontier and overwrites the carry slot. So a lane with an inconsistent root, an
  altered active slot or an altered count yields a successor that D accepts.
- Evidence: plant P1, and `results/local/unvalidated-*.txt`. For example, at count 5 with an inconsistent root, the
  new method returns Ok and D accepts the successor.
- In the base the second validation was a second guard; in the round there is none.
- Today the coupling is a doc comment plus the shared `cfg` of the decoder and the append. The round lane's negative
  test fires when A is removed (P1), so it guards this while it is kept.
- This is the design asked for (A kept as the single instance, D kept). I record it because any later change to the
  deposit's decoder path now changes outcomes silently, where the base would have failed closed.

**O2. The new method off its precondition (unreachable from the deposit).** This is `v2g_new_method_on_unvalidated_trees_record`,
compared with `append_one_with_empty_roots` on the same trees:
- inconsistent root at count 5: Ok, healed, and D accepts (the base call gives `RootMismatch`);
- non-empty inactive slot: Ok, healed, and D accepts (base `NonCanonicalFrontier`);
- count in 2^20 + 1 to 2^63: `TreeFull` (base `IndexOutOfRange`);
- count u64::MAX: a panic with overflow checks on ("attempt to add with overflow", incremental_merkle.rs:156). With
  overflow checks off, as deployed, it returns Ok with next count 0, and D rejects that with `RootMismatch`.

The method is `pub` in the shared crate, and its precondition is not enforced by its type.

**O3. Method: a shared cargo target directory across worktrees reuses compiled path dependencies.**
- Cargo hashes a path package by its workspace-relative path. Two worktrees of the same repository therefore get the
  same artifact name for `aspis-statement`, and freshness is decided by file times.
- My first runs shared one target directory between the base, round and plant trees. A later run of the round lane's
  tests on the clean round tree then linked the P3-planted statement crate and failed.
- All results in this record were rerun with one target directory per tree. `results/local/runs.txt` lists each test
  binary's and statement rlib's sha256: base and round statement rlibs differ. The base and round records came out
  identical to the earlier shared-directory runs.
- Any lane comparing two trees with one target directory can compare a tree with itself or with a plant without
  noticing. The X7 SBF recipe already uses a fresh target directory per build.

## 6. Comparison with the authoring lane's record (read after the above)

- Agreement:
  - The ELF hashes match: base Pool 7a099230..., round ceac7948..., verifier 33d66a28... at both. These are
    independent builds from my own source archives.
  - The stack-message counts match (28 and 34).
  - The x2g negative counts match (950 / 227 / 950).
  - The description of A, B, C and D and of the call chain matches mine.
- Their record covers what I did not run:
  - LiteSVM post-states, including the 258-step sequence, settlements and R2F's 24 cases;
  - compute (the F1 figures);
  - the SBF heap high-water mark at the deployed features plus `pool-heap-measure-audit`, the same for both Pools
    (rollover 13,022 bytes);
  - the round gate and the X7 driver.
- Their record states that it did not examine whether attacker-controlled inputs can raise the deposit's heap figure.
  My F2 trace covers mutated and malformed lane accounts in-process, identical for both trees. By reading, no input
  can make the round allocate more than the base (section 3, question 3).
- Not raised in their record: O1, the precondition behaviour O2, the coverage gaps of their tests listed in section 3,
  question 5, and the target-directory hazard O3. I found nothing in their record that contradicts my findings.

## 7. What was run

Host (`ssh dombarker@100.108.41.90`, `W/v2g`, every job through `fv_slot.sh`):

| Attempt | Command | Exit | Wall | Peak RSS | cgroup peak | Cap |
|---|---|---|---|---|---|---|
| V2G-sbf-1 | `host/v2g_sbf_both.sh` | 1 (source tree incomplete: workspace member `docs/.../blockwriters` missing; superseded) | 0:00.56 | 35,728 kB | 10,432,512 B | 4G |
| V2G-sbf-2 | `host/v2g_sbf_both.sh` (round, then base; verifier and Pool each) | 0 | 5:13.96 | 651,408 kB | 1,233,125,376 B | 4G |
| V2G-elfsyms-1 | `host/v2g_elfsyms.sh` | 0 | 0:00.02 | 7,568 kB | 3,481,600 B | 2G |
| V2G-rodata-1 | `host/v2g_rodata.sh` | 0 | 0:00.01 | 7,568 kB | 3,260,416 B | 2G |

- No memory events. Receipts are in `results/host/receipts/`.
- Source trees: `git archive` of the paths in `host/source-paths.txt` at each commit, at
  `W/v2g/src-093bd37aef4` and `W/v2g/src-568e34ed9c3`. Source tree hashes (the recipe's `find | sha256sum`):
  base 58fea064f1d8af4b..., round 6257ca1e994406cb... (`results/host/sbf/*/*/source_tree.sha256`).
- Each build's target directory was deleted after the build.

Mac (Rust only, no Lean):
- `cargo test -p aspis-pool --lib` at the deployed features in scratch worktrees: base, round, round + plant, and
  base + P1.
- Peak RSS at most about 830 MB; each run under one minute including compilation.
- Every run's exit, wall, RSS, tree state and artifact hashes are in `results/local/runs.txt`.
- Records: `results/local/records/*.gz` (round valid and mutated, which equal the base's; P1 mutated; P2 valid) and
  `record-files.sha256` for all of them.

## 8. Not checked

- Compute. No LiteSVM run and no compute measurement of mine; F1 rests on the authoring lane's and F3's figures.
- SBF execution. My differential runs the handler in-process on the host with a test runtime for the System and
  Token calls; it does not go through `process_instruction` or the entrypoint's deserialization (the diff touches
  neither).
- SBF heap. The trace's byte figure is a host-side estimate (SDK host paths differ from SBF syscalls); only the
  equality of the base's and the round's request sequences is claimed. The SBF heap build was not run.
- Account variation beyond the lane account. The master, page and token accounts took only the shapes each page mode
  needs; the diff does not touch their handling.
- The round's Charon/Aeneas emission and X7 gates.
- Devnet.
- R2F's later commit 304f292cb4d, and any rebase of round 2g onto it, were not reviewed.
- Other handlers were not tested; the diff does not touch them.
- Whether rounds 2b to 2f kept the shared crate's behaviour equal to 3d700effcab. That is outside this round.

## Files

- `tests/v2g_review.rs`: the differential (same text in both trees). `tests/v2g_review_round_only.rs`: the
  round-only tests. `tests/apply.sh`: plants both into a scratch tree, appending `cfg(test)` module lines at the end
  of `pair_forest.rs`. `tests/run_tree.sh`: one run with its own target directory. `tests/compare.py`: the
  field-by-field comparison.
- `plants/plant.sh`: P1, P2, P3.
- `host/`: `v2g_sbf.sh`, `v2g_sbf_both.sh`, `v2g_elfsyms.sh`, `v2g_rodata.sh`, `source-paths.txt`.
- `results/host/`: the SBF build outputs (command, environment, hashes, stack messages, times), the section tables and
  diffs, the receipts, and the failed first attempt's log.
- `results/local/`: `runs.txt`, `comparisons.txt`, `mutated-outcomes-by-kind.txt`, `unvalidated-debug.txt`,
  `unvalidated-release.txt`, `record-files.sha256`, `records/`.

Target not yet established.
