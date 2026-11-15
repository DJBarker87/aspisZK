# Round 2g: the deposit's repeated lane validation removed (lane R2G)

Tool record, nothing proved. Status: target not yet established.

Part 2 at the end of this file (the rebase onto aspis-next 66997aaeea6, the follow-ups from review V2G, the comment
commit and the final gates) supersedes the figures of sections 1 to 8 for the branch as it now is.

Code: branch `aspis/r2g-deposit-20261115`, commit 568e34ed9c340994207c3f2011c9667790e1901d, one commit on
`aspis/r2f-cpi-read-20261114` at 093bd37aef4b828cde1c252c5e3eddb11751822d (the round 2f fix). aspis-next not moved.

## What was asked

From the lead (15 November): implement round 2g on a new branch cut from `aspis/r2f-cpi-read-20261114`. No function
reached by the verifier program may change; no shared statement function edited; a new function at the end of
`incremental_merkle.rs`, called only from the Pool; the verifier's measurement ELF must stay 33d66a28... Keep check A
as the single instance, and keep D. Then: differential tests (the frozen deposit body kept verbatim under `cfg(test)`
against the new one, on constructed lanes at 0/1/3/254/255 leaves plus the negative); the post-state sequence against
the 2f Pool; the round gate; the X7 driver with all gates; compute for deposits at 0/1/3/254/255, the heaviest payment
and initialize. Later the same day: develop on 17ac974ab2e but rebase onto R2F's fix commit before the final gates, and
report the heap high-water mark of a deposit at page rollover.

The groups A, L, B, C, D are those of `f3-hostsbf/README.md` section 6 (in future-version). Everything below marked
"final" ran on 568e34ed9c3 against its base 093bd37aef4. "Preflight" runs (section 8) were on the first form of the
commit on 17ac974ab2e (97f9c8afaf1, never pushed; its explanatory comment moved Pool lines by four, replaced before the
rebase by a trailing comment so that no line moves) and are kept in `results/pre-*` for the record.

## 1. The change

Before (17ac974ab2e and 093bd37aef4, and the frozen 3d700effcab: the body of `prepare_deposit_append_v1` is the same 32
lines, frozen 919-950, 17ac974ab2e 1095-1126, 093bd37aef4 1077-1108), a deposit into a lane holding N >= 1 leaves:

1. `load_deposit_inputs_v1` decodes the lane: `decode_deposit_lane_box_v1` -> `decode_lane_account` ->
   `decode_pool_v1_pair_forest_lane_state_v1(&data, &POOL_V1_PAIR_EMPTY_ROOTS)` -> `decode_with_empty_roots` ->
   `ValidatedIncrementalMerkleTreeV1::decode` -> `from_parts` -> `validate_with_empty_roots`: twenty parents from the
   stored frontier, compared with the stored root. This is A.
2. `prepare_deposit_append_v1(&lane, ...)` called `lane.tree.append_one_with_empty_roots(pair_leaf,
   &POOL_V1_PAIR_EMPTY_ROOTS)`, whose first step `ValidatedIncrementalMerkleTreeV1::from_parts` runs
   `validate_with_empty_roots` again on the same tree with the same table. This is B: the same twenty parents from the
   same frontier and the same comparison with the same stored root. Nothing changes the lane between 1 and 2 (shared
   reference; the steps between are the capacity check and the leaf digest). B cannot fail where A passed, and where A
   fails, A's error is returned first.
3. `append_one_core_v1` (C: carry, then the new root) and the encoder's validation of the successor (D) follow.

After: step 2 calls a new method, `IncrementalMerkleTreeV1::append_one_to_validated_with_empty_roots`, whose body is
`append_one_core_v1(self.next_leaf_index, self.frontier, leaf, empty)`, the same call `append_one_with_empty_roots`
makes after `from_parts` (through `ValidatedIncrementalMerkleTreeV1::append_one`, with the same table). A stays as the
single instance; C and D are unchanged; every error and where it is raised is unchanged. The method's doc comment
states the precondition (the caller validated the same tree with the same table in the same instruction).

| File | Change | Lines that move |
|---|---|---|
| `crates/aspis-statement/src/pool_v1/incremental_merkle.rs` | the new `impl IncrementalMerkleTreeV1` block after the last item (lines 1009-1027) | none: lines 1-1008 byte-identical to the base |
| `programs/aspis-pool/src/pair_forest.rs` | line 1091, the call, with a trailing comment | none |
| `programs/aspis-pool/src/pair_forest.rs` | test module `x2g_deposit_append_differential` after the last item (8622-8783) | none |

`append_one_with_empty_roots` is unchanged; the statement crate's own paths and tests still use it. The verifier
program (`programs/r1-cost-probe`) depends on `aspis-statement`, `aspis-r1-cost-probe` and `aspis-core`, not on
`aspis-pool`, and does not reach the new method.

The rebase onto 093bd37aef4 had one conflict, at the end of `pair_forest.rs`, where R2F's fix added its own test
module (`x2f_initialize_stage_differential`); both modules are kept, R2F's first. The call site at 1091 applied
without conflict, and the deposit body around it is unchanged by the fix.

## 2. The verifier is untouched (final)

- Verifier SBF build from the round's tree, features `aspis`, measurement ids (Pool 37hdATMk..., registry
  9pWwAcBg...), F3's recipe (`R2G-f1-verifier`): 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea. The
  driver's own SBF build gives the same hash (section 6).
- The driver's verifier emission on the round's tree (section 6): `Funs.lean`, `Types.lean` and both externals
  templates byte-identical to the base's (and to 2f's and the head's); the LLBC differs from the base's only in the
  recorded output paths; every gate on the verifier passes.
- Shared crate text: `incremental_merkle.rs` lines 1-1008 byte-identical to the base (sha256 of the first 1008 lines
  813d0a5d30eae7dfe394b74cc0ef4d97a069886385f6eb0d6916af4180ce8a42 at both); no other file of the verifier's crates
  changed.

## 3. Differential tests (`x2g_deposit_append_differential`)

`frozen_prepare_deposit_append_v1` is the frozen body of `prepare_deposit_append_v1`, kept verbatim, renamed, under
`cfg(test)`.

- `decoded_lanes_append_as_the_frozen_body`: one chain of lane states from the genesis lane; at 0, 1, 2, 3, 4, 7, 15,
  16, 127, 128, 253, 254, 255, 256, 257 and 511 leaves the lane is encoded into its account image, decoded by
  `decode_deposit_lane_box_v1` (the handler's decoder) from an `AccountInfo` fixture, and both bodies run on what it
  returns, with four pair leaves each: 64 cases, results equal (receipt and successor image), the frozen one `Ok` in
  each.
- `every_lane_the_frozen_validation_rejects_is_rejected_by_the_decoder_first` (the negative): at 0, 1, 3, 254, 255 and
  256 leaves, 200 seeded corruptions each of the tree in the account image, written without validation: a root limb, a
  frontier limb at any level (active or inactive), the leaf count one more or one less, the root of the next lane size,
  a frontier slot of another lane size. For each, the frozen body alone on the corrupted tree (as if no decoder had
  run), and the decoder followed by both bodies. Final run (`results/final-builds/steps/x2g-tests.out`, `--nocapture`):
  **decoder rejected 950, decoder accepted 227, frozen append alone rejected 950**; every mutant the frozen append
  rejects is rejected by the decoder (asserted per mutant; the counts are equal, so the two reject the same set); every
  accepted mutant gives equal results from both bodies (23 skipped: leaf count past capacity).

Both tests pass on the final tree (`R2G-f1-builds`), and the Pool crate's whole suite passes in the round gate
(section 5).

## 4. Post-state, compute and heap against the base Pool (final, `R2G-f1-cmp`)

ELFs: base 093bd37aef4 Pool 7a09923099942843f31cc0d0108aa7fba705db0a6d2fdce7c3f71cab6d9d8e5c (347,784 bytes; R2F's
own build `W/r2f/out/r2f-fix-pool-1` has the same hash), round
ceac79480d82910b1d3864fc4c5cf4836afee79c07d251b3d71f848eea9e76bd (347,240 bytes, -544). Deployed feature list
`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`. All runs LiteSVM
0.16.0 (agave 4.2.1), signature verification off, with F3's tools unchanged (`f3_pool_sbf`, `f3_pool_seq`,
`one_tx_worst`) and R2F's LiteSVM comparison (`W/r2f/bin/r2f_litesvm.sh`, F2's `f2_pool_replay` and specs, read only).
Script `host/r2g_cmp.sh`; inputs and outputs hashed in `results/final-cmp/inputs.sha256`, `outputs.sha256`.

### Post-state

1. Independent runs (`variant-r2g.tsv`): Aspis and PIN2 initialize, the recorded deposits (lanes at 0), constructed
   deposits into lanes holding 1, 3, 254 and 255 leaves (255: page rollover), the negative (changed page root, error
   `Custom(0x41532003)` from both), both forest checkpoints, both PIN2 one-transaction settlements: 15 of 15 the same
   decision (error, Pool end line, cross-program calls) and every instruction account byte-identical after the run.
2. The sequence (`f3_pool_seq`, `seq-worst-summary.json`): the Aspis initialize, 256 deposits into lane 2 (holding 0,
   1, ..., 255 leaves before each; genesis, same-page and rollover account lists), the forest checkpoint; 19 accounts
   compared after each of the 258 steps: **all steps equal**; final lane data a415e5e3... for both.
3. Settlements on lanes at those counts (`one_tx_worst`, fixture proofs, verifier 33d66a28): withdrawal at 0, transfer
   at 1, withdrawal at 3, transfer at 254, withdrawal at 255 (rollover): decisions, `post_state_sha256` and compute
   identical for both Pools.
4. R2F's 24 LiteSVM cases (`litesvm/compare.tsv`): all identical apart from compute.
5. The heap-measuring builds of both trees, run on the same 15 independent runs: identical decisions and states too
   (`variant-heap.tsv`).

### Compute

| Deposit (sequence, raised limit) | base 093bd37aef4 | round 2g | change |
|---|---|---|---|
| into a lane at 0 (genesis page created) | 930,934 | 929,786 | -1,148 |
| at 1 | 1,742,392 | 1,333,762 | -408,630 |
| at 3 | 1,742,291 | 1,333,737 | -408,554 |
| at 254 | 1,751,867 | 1,343,507 | -408,360 |
| at 255 (page rollover) | 1,759,451 | 1,351,159 | -408,292 |
| same page, range over 1..254 | 1,742,291 to 1,751,976 | 1,333,709 to 1,343,588 | |
| deposits over 1,400,000 | 255 of 256 | 0 of 256 | |

The independent runs agree (constructed N1 1,333,795; N3 1,333,803; N254 1,343,508; N255 1,351,050; at the real
1,400,000 limit the base fails N1 to N255 with `ProgramFailedToComplete` and the round succeeds). The largest deposit
measured is the rollover, 1,351,159: 48,841 units (3.5%) under the limit.

| Other handlers | base | round 2g |
|---|---|---|
| initialize, recorded Aspis (F3 harness / F2 replay) | 100,172 / 99,910 | 100,172 / 99,910 |
| initialize, recorded PIN2 (F3 / F2) | 107,672 / 107,410 | the same |
| all 12 initialize cases of R2F's set | | unchanged, each |
| forest checkpoint, recorded | 1,003,558 / 1,003,352 | the same |
| PIN2 settlements, one transaction | 1,233,052 / 1,241,243 | the same |
| worst-case settlements at 0, 1, 3, 254, 255 | 1,244,790 / 1,228,521 / 1,240,967 / 1,240,497 / 1,249,028 | the same |
| heaviest payment (round gate) | see section 5 | |

F2's replay deposits (recorded lanes at 0): 930,672 -> 929,524, 927,667 -> 926,519; page precreated 927,970 ->
926,822; page prefunded 933,807 -> 932,659 (each -1,148). The two tools differ by a few hundred units on the same case
(their transactions differ); each comparison is within one tool.

### Heap high-water mark

Measured with the committed default-off feature `pool-heap-measure-audit` of 093bd37aef4 (the SDK's `BumpAllocator`
installed by the Pool on the same 32 KiB region; it never frees, so the bytes handed out when the instruction returns
are the instruction's high-water mark, entrypoint deserialization included; logged after the handler). Builds: base
55a92e3be6fd94c18b37232cc492451c2b642fb4051a1be572e9e79a7c6cc2a5, round
bf2ec14f388ea23d370057ab94a64d2869894b3bc0ac5a2ffda40c55a531fb96 (deployed features plus the measurement feature;
compute is not read from them). `heap-r2f.tsv` (base) and `heap-r2g.tsv` (round):

| Run | bytes used (base = round) | headroom of 32,768 |
|---|---|---|
| **deposit at page rollover (lane at 255, page created)** | **13,022** | **19,746** |
| deposit into a lane at 0 (genesis page created), recorded | 12,902 | 19,866 |
| deposit, same page (lanes at 1, 3, 254) | 4,166 | 28,602 |
| deposit rejected (changed page root) | 3,544 | 29,224 |
| initialize, Aspis and PIN2 | 23,831 | 8,937 |
| forest checkpoint | 7,936 | 24,832 |
| PIN2 transfer / withdrawal settlement | 11,984 / 13,212 | 20,784 / 19,556 |

The round changes no allocation: every figure is the same for both Pools. At the rollover the compute headroom (3.5%)
is the tighter of the two, not the heap (60%). Initialize has the least heap headroom of the runs measured (27%). The
preflight on 17ac974ab2e (the lane's own patch, `host/r2g-heap-probe.patch`, reading the same allocator word) gave the
same deposit figures; there initialize was 26,008 and the settlements 13,160 / 14,388, so R2F's fix lowered those by
2,177 and 1,176 bytes.

These are the account lists of the recorded and constructed runs. I did not run deposits with oversized or extra
accounts; whether any input an attacker controls can raise the deposit's heap figure was not examined here.

## 5. The round gate (final)

`R2G-f1-gate`: `bash W/fv_round_checks.sh r2g-568e34ed9c3 f3/r2g/src-568e34ed9c3 <R2G-f1-verifier> <R2G-f1-pool>`
(the lead's script, unchanged, as of 14 November 23:33; it writes `W/rounds/r2g-568e34ed9c3` and builds `one_tx_worst`
with `--features trace`), run by `host/r2g_chain.sh` after the builds and the comparison: exit 0, 37:20.64, peak RSS
1,680,504 kB, cgroup peak 4,083,318,784 B, no memory events. **`status: PASSED`** (`results/roundgate/steps.txt`):

- verifier crate (prover, aspis) 69 passed; core 287 passed, 2 ignored; statement 295 passed; client configuration 15
  passed;
- program tests, deployed: 93 tests, the known 25 failing, no base test with a changed outcome, the two intended
  removals absent; two-transaction: 95 tests, 0 failing; 6 tests only in the round (X8's), all passing;
- Pool crate tests, deployed features: 104 passed, 0 failed (the two `x2g_` tests among them);
- integration tests: 9 binaries ok;
- recorded payments (`one_tx_replay`, non-zero exit by design for a Pool that is not the recorded one): every
  non-numeric field of the round Pool's `summary` (17 per payment: final states against the control, prefunded-marker
  variants, changed certificate, pinned-format buffer, rejected runs) equal to the 2f gate's; one-transaction compute
  transfer 1,233,052 and withdrawal 1,241,243 (2f 1,233,895 / 1,242,082; head 1,232,910 / 1,240,964), the same as the
  base Pool's in section 4;
- mutants: the observed run byte-identical to the frozen gate's (156,706 lines), the deployed run's verdicts identical,
  no non-zero mark;
- worst-case runs (seven specs, four variants each, `results/roundgate/worst-case-round-vs-2f-and-head.tsv`): all 28
  post-state hashes equal the 2f gate's and the head's (`W/rounds/nx8`); each run one unit below its limit fails.

Heaviest payment: withdrawal, 255 leaves, seed 60, page full, marker prefunded 1 lamport: **1,264,003** (head 1,263,741:
+262, +0.021%; frozen 1,262,410: +1,593, +0.126%; 2f 17ac974ab2e 1,264,849). The worst-case settlements are 839 to 857
units below 2f's in every run; that is R2F's fix (the base), not this round: the round changes no settlement figure (the
seven settlement runs of section 4 give the same compute for base and round). The base's own heaviest case was not run.

## 6. The X7 driver (final)

Lane copy `W/f3/r2g/x7/bin` of R2F's `W/r2f/x7/bin`: the output paths moved under `W/f3/r2g/x7` (three scripts), and
the Pool config R2F made for 093bd37aef4 (sha256 32d1d2ff...; the two new CPI read boundaries of the fix added as opaque,
call externals and runtime methods). Every other file is R2F's (`host/x7-lane-copy/inventory-and-diffs.txt`). No gate
changed.

First final run `r2g-568e34ed9c3` used the Pool config as copied at 17ac974ab2e, before R2F updated it for the fix:
gates (iv-c), (vi), (viii') and (v) sequence form failed on the fix's new boundaries (`results/driver-c1-oldconfig`).
It is superseded by run `r2g-568e34ed9c3-c2` with the updated config (outputs `W/f3/r2g/x7/runs/r2g-568e34ed9c3-c2`,
copies in `results/driver/`):

| Scope | Exit | Wall | Peak RSS | cgroup peak | memory events |
|---|---|---|---|---|---|
| `X7-r2g-568e34ed9c3-c2-emit` | 1 (gates, below) | 19:28.96 | 3,389,076 kB | 2,895,360,000 B | none |
| `X7-r2g-568e34ed9c3-c2-sbf` | 0 | 2:52.19 | 650,340 kB | 1,236,389,888 B | none |

| | verifier program | Pool |
|---|---|---|
| Charon, Aeneas `-abort-on-error` | exit 0, exit 0 | exit 0, exit 0 |
| `Funs.lean` | 9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22: the base's, 2f's and the head's | 296222ecb912358b0168e642cd18ab3562a960b179b00efbfed8f0eacca395ee (base ec986787...) |
| `Types.lean` | 01a16c0a... (the base's) | 8413080240aad3e51cab365eddac201c3854e7c88b7ef4af50a7fb9fcb38cad9 (base 99b30e4b...) |
| externals templates | the base's | the base's (`FunsExternal_Template.lean` 8f60e8a1..., `TypesExternal_Template.lean` cc468c96...) |
| LLBC | 1,571 functions; differs from the base's only in the two recorded output paths (`options.dest_dir`, `dest_file`) | 998 functions (base 1,001) |
| native compile, zero edits | 0 errors | 0 errors in all four modules |
| SBF | 33d66a28... (verifier untouched) | ceac7948... (the round's build) |

The Pool emission against the base's (R2F's run `W/r2f/x7/runs/r2f-093bd37aef4`, read only;
`results/driver/pool-Funs-base-to-round.diff`, 142 lines): three functions no longer reached
(`IncrementalMerkleTreeV1::append_one_with_empty_roots`, its closure's `FnOnce::call_once` and that instance,
`ValidatedIncrementalMerkleTreeV1::append_one`), one added (`append_one_to_validated_with_empty_roots`, a single call of
`append_one_core_v1`), and in `pair_forest.prepare_deposit_append_v1` the one callee changed. `Types.lean` loses only the
closure type. No other definition and no `Source:` line changes (no Pool line moved).

Gates: the outcome of every gate is the same as on the base, run with the same scripts and config by lane R2F:
(i), (ii), (iii), (iii'), (iv), (iv'), (iv-c), (v) text form for the verifier, (vii), (viii), (ix) both programs pass;
**(vi), (viii') and (v) sequence form for the Pool fail on the base and on the round alike**. Every gate output file
was compared with the base's after replacing run paths, line numbers and counts
(`results/driver/gates-round-vs-base.txt`): the failing gates' outputs are identical (the 85 sites of (viii'), the
(v) sequence result, the (vi) result), and the files that differ differ only in counts and inputs the removed and added
functions explain. The failures come from the base:

- (vi): `invoke_signed_copy_owner_and_account_v1` (account_write.rs 132-156, added by the fix) is outside the grammar
  of form C (it returns the payer's owner and one account copy);
- (viii'): 85 sites, by function: `create_initialize_accounts_v1` 42, the checkpoint handler 10, the initialize
  handler 6, the terminal (settlement) functions 10, the deposit handler and `prepare_deposit_writable_page_v1` 8, the
  dispatchers, the vault and the marker creation the rest; the gate counts any read after a call or possible write,
  which the fix's design (reads of accounts no earlier call can have refreshed stay at their frozen position) produces;
- (v) sequence form: part (c), the write order of every handler and path, equals the frozen reference (completing
  paths the same, every error exit a prefix); the gate fails on part (b): of four "reading call after the first
  writing call" flags, two are marked examined (X2c: the terminal and the dispatcher) and two are not:
  `write_checkpoint_accounts_v1` in the checkpoint handler, and `account_data_len_v1` in `write_deposit_accounts_v1`
  (the fix's round 2d length reads, in the deposit's write stage; this round does not touch either).

These are lane R2F's to settle (grammar and gate updates, or the lead's ruling). Once the scripts change, this run can
take the new gates with `--post` (no emission) if the config is unchanged. SBF stack offsets (run by hand after the
driver against X7's frozen run `W/x7/runs/frz-3d700effcabe/sbf`, as R2F did): 62 rows, all the same as the frozen tree's
(34 verifier, 28 Pool), none in a function the LLBC reaches by name; the table is identical to the base run's.

## 7. Not done, open

- The second instance (B) of a repeated check is gone; A, kept as the single instance, and D stay, which is the
  soundness lead's criterion as relayed. Dropping D's comparison or adopting the persisted-lane invariant for A
  (f3-hostsbf section 6) were not done; both would be the owner's decisions.
- Gates (vi), (viii') and (v) sequence form fail on the base 093bd37aef4 and therefore here (section 6); they wait for
  lane R2F's gate or grammar update or the lead's ruling, then a `--post` run of the driver on this emission.
- No devnet run.
- aspis-next not moved.

## 8. Preflight on 17ac974ab2e (before R2F's fix)

- `R2G-dev-1` (uncommitted tree, the commit's code less two test-only edits): Pool crate tests at the deployed features
  103 passed (both `x2g_` tests); `incremental_merkle` tests of the statement crate 10 passed; verifier 33d66a28...;
  Pool c22cf4beaf7fb6313dfc04b032c3d138eceb57bab70264b3486c0239b9cdc798 (355,240 bytes; 2f 827e5020..., 355,784).
- `R2G-cmp-1` against the 2f Pool 827e5020: the same five comparisons as section 4, all identical; deposits at 1 to 255
  1,333,735 to 1,351,403 (2f 1,742,317 to 1,759,695), 0 of 256 over the limit (2f 255).
- `R2G-heapb-1` and the heap runs: the lane's patch `host/r2g-heap-probe.patch` (an off-by-default feature reading the
  allocator's position word; its tree built at the deployed features gives c22cf4be, the unpatched ELF): the deposit
  figures of section 4, the same for 2f and the round.
- X7 driver `r2g-97f9c8afaf1` (the 17ac974ab2e config): every gate passed; verifier `Funs.lean`, `Types.lean` and
  templates byte-identical to 2f's, verifier LLBC differing only in the recorded output paths; SBF 33d66a28... and
  c22cf4be.

Target not yet established.

## Files

- `host/`: `r2g_dev.sh` (preflight tests and builds), `r2g_heap_build.sh` and `r2g-heap-probe.patch` (preflight heap
  builds), `r2g_final_builds.sh` (final tests and builds), `r2g_cmp.sh` (post-state, compute and heap runs),
  `r2g_heap.py` (heap table), `r2g_chain.sh` (builds, comparison, round gate), `x7-lane-copy/` (the driver copy's
  differences).
- `results/final-builds`, `results/final-cmp`: the final runs; `results/roundgate`, `results/driver`: section 5 and 6.
- `results/pre-*`: the preflight runs on 17ac974ab2e.
- `receipts.tsv`: every scope's exit, wall, peak RSS, cgroup peak and memory events.

# Part 2 (15 November, later): rebase onto aspis-next, follow-ups from review V2G, comments, gates

Tool record, nothing proved. Everything in sections 1 to 8 above is the first submission (568e34ed9c3 on
093bd37aef4) and stands as a record of it; this part supersedes its figures for the branch as it now is.

## P1. Commits

Branch `aspis/r2g-deposit-20261115`, force-pushed with lease; the old head 568e34ed9c3 is kept as
`aspis/r2g-deposit-prerebase-20261115`.

| Commit | Content |
|---|---|
| `bb09a9ad384286b1f794d58b4e2012d5411f612d` | round 2g, rebased onto aspis-next 66997aaeea6e138a26f2dfb8403fef081559294e |
| `2c262f44f7b4f108d99335b53a2c12be05702675` | follow-up from review V2G: handler test, gate (x), precondition doc |
| `80a44547ef4d5dfbd64f563be2a316db0502f61b` | comments only |

The lead first named 43f80fd9d67 (R2F's final commit) as the target; the commit was rebased there (949d2183ee6, pushed,
then replaced) and then onto aspis-next 66997aaeea6 as the lead's second message asked. 66997aaeea6 carries round 2h
(cf9838a697c), Stream C's verifier tests and the merge of 43f80fd9d67; its Pool sources and `incremental_merkle.rs` are
byte-identical to 43f80fd9d67's (`git diff --quiet`).

Rebase check: `git range-diff 093bd37aef4..568e34ed9c3 66997aaeea6..bb09a9ad384` (`part2/range-diff.txt`): the patch is
identical; only the commit message differs (its "Base:" sentence and the list of commits carrying the frozen deposit
body). The +/- lines of `git diff 093bd37aef4 568e34ed9c3` and `git diff 66997aaeea6 bb09a9ad384` are identical. The
frozen body of `prepare_deposit_append_v1` is still lines 1077-1108 at 43f80fd9d67 and 66997aaeea6, and
`load_deposit_inputs_v1` still decodes the lane with `decode_deposit_lane_box_v1` and passes it to the append.

## P2. Follow-up commit (review V2G)

(a) Check A is now the deposit's only check of the stored root against the stored frontier. It is kept only by the
choice of decoder, so two checks now hold it in place.

- **Handler test** `deposit_rejects_a_lane_whose_stored_root_disagrees_with_its_frontier` (end of `mod tests` in
  `pair_forest.rs`; test code only, no production line moves). It runs through `process_pair_forest_deposit_with_runtime_v1`
  with the existing fixture (`genesis_deposit_fixture`, `DepositCpi`), on lanes holding 1 and 3 leaves after real
  deposits, with three corruptions of the lane account: (0) the highest active frontier slot changed, root and history
  unchanged; (1) the stored root changed and the history page's retained root changed with it (checked with
  `read_retained_root`), so the history check agrees with the lane; (2) the stored root changed alone. Each must be
  rejected with the frozen error `InvalidAccountType` (`Custom(0x4153_2001)`; 3d700effcab `decode_lane_account`,
  pair_forest.rs 525-529 maps every decoder failure to it), with no call made and the lane and page bytes unchanged.
  - On the code (tree of the follow-up commit, `R2G-fu-tests-2`): passes; the crate's suite 105 passed, 0 failed.
  - With A planted out (`part2/host/r2g-plant-a-out.patch`: `decode_deposit_lane_box_v1` calls the non-validating
    `decode_lane_account_from_program_invariant_v1`, which the deployed features compile for the settlement):
    **fails**: the first case, a lane at 1 leaf with a changed frontier slot, is deposited (`left: Ok(())`, `right:
    Err(Custom(1095966721))`, `part2/results/fu2/steps/planted-a-out.err`). The x2g negative test fails there too
    (a corrupted lane accepted and appended).
  - A first run of the plant (`R2G-fu-tests-1`) shared the cargo target directory with the unplanted tree and passed
    in one second: cargo reused the first tree's test binary, whose dep-info names the first tree's files. Discarded;
    the script now gives the planted tree its own target directory (`R2G-fu-tests-2`, above).
- **Emission gate (x)** `tools/aspis-emission-gates/fv_emit_gate_deposit_decoder.py` (in the commit; copy in
  `part2/host/`). On the emitted Pool `Funs.lean` it checks: `load_deposit_inputs_v1` passes the `Continue` value of
  `decode_deposit_lane_box_v1`, not rebound, as the first argument of `prepare_deposit_append_v1`; the box decoder calls
  `decode_lane_account` and no other decoder; `decode_lane_account` passes `POOL_V1_PAIR_EMPTY_ROOTS` to
  `decode_pool_v1_pair_forest_lane_state_v1` at each of its three call sites; that function reaches
  `validate_with_empty_roots`; `prepare_deposit_append_v1` calls `append_one_to_validated_with_empty_roots` on its first
  parameter's `.tree` with that table; the unvalidated append has one caller, and so does `prepare_deposit_append_v1`.
  - On the round's emission (driver run, P5): passes, and its self-test passes (four text plants, each fires: the box
    decoder calling the non-validating decoder, the lane decoder passing another table at one of three sites, a second
    caller of the unvalidated append, the loader passing another value).
  - On a real emission of the planted source (`R2G-fu-plantemit-1`: R2F's `fv_emit_run.py` and Pool config, Charon and
    Aeneas exit 0, planted `Funs.lean` 77809a1c...): **fires**, two checks fail (the box decoder no longer calls
    `decode_lane_account`; it calls `decode_lane_account_from_program_invariant_v1`).
  - The gate is a standalone script; it is not part of R2F's driver or the round gate. Adding it to either is the
    lead's choice.

(b) The new method's doc comment states its precondition: `self` was validated against `POOL_V1_PAIR_EMPTY_ROOTS`, the
table passed as `empty` (among its checks, the stored root equals the root rebuilt from the frontier and the leaf
count), and is unchanged since; the method does not check it; the one caller and the path it relies on are named.
Lines added only inside the block at the end of `incremental_merkle.rs` (12 lines at 1020-1031, before the method); lines 1-1019 unchanged.

## P3. Comment commit

The rows round 2h left (`r2h-shared/README.md` 4.2 and 4.3), decided against the deployed feature lists (verifier:
features `aspis`; Pool: `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`,
which with `programs/aspis-pool/Cargo.toml` 25, 29 and 54 also turn on `pair-forest-verifier-lane-invariant-audit` and
`pair-forest-account-evidence`). Table with old text, new text and evidence: `part2/comment-table.tsv`.

| File, lines | Old text was | Decision |
|---|---|---|
| `programs/aspis-pool/Cargo.toml` 19-20 | "Production-inactive ... Release builds leave it disabled" | false: on in the deployed Pool; it compiles the forest modules and dispatches the forest's four instructions |
| same, 22-24 | "an audit-only verifier lane-invariant reader" | false ("audit-only"): on in the deployed Pool; the purpose kept |
| same, 26-28 | "R1 split verification ... The default V7 sealed-proof account contract is unchanged" | accurate; the labels replaced by what the feature does (proof account of any owner, verifier-owned checkpoint appended) |
| same, 52-53 | "Default-off local CU variants ... not release features until Rust-to-Lean/Aeneas closure" | false: both in the deployed list |
| `programs/r1-cost-probe/src/lib.rs` 1 | "UNPROVED R1 COST PROBE. Local measurement entrypoint only." | false: the crate is the deployed verifier with features `aspis`; "unproved" kept |
| `crates/aspis-statement/Cargo.toml` 24-25 | "Frozen verifier builds do not enable it" | false: the deployed verifier, and the frozen one at 3d700effcab, enable `pool-v1-kernel` |

Line counts: every block and every file keeps its count (Pool Cargo.toml 77, lib.rs 281, statement Cargo.toml 95);
`git diff --numstat` 2/2, 10/10, 1/1. Round 2h's part 1 (6d17913cc58) changed lines 27-29, 31-33, 37-38, 40-41, 43-44,
46, 48-52, 59-61 and 65-66 of `crates/aspis-statement/Cargo.toml`; this commit changes 24-25. The commit is on
66997aaeea6, which carries 2h's text, so there is nothing to merge; `git merge-tree` of the branch with
`origin/aspis/r2h-shared-20261115` (cf9838a697c, already an ancestor) reports no conflict.

The verifier ELF with lib.rs:1 changed: 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17, the expected
2h figure (`R2G-f2-verifier`, and the driver's SBF build, P5).

Not changed, noticed: in `programs/aspis-pool/Cargo.toml`, comments on features that are not deployed still carry
internal labels ("V7" at 59, "26-C1/3-C2" at 15, "TxV1" at 38); they are accurate about being off. Package
`description` fields were not in the brief.

## P4. Post-state, compute and heap against the head Pool (final, `R2G-f2-cmp`)

ELFs: head (aspis-next 66997aaeea6) Pool 5527d9504aac3b415131f1a326067f148a9af357a11054baa58e8d939b7c8c9d (347,688 bytes;
the same hash as R2F's own build of 43f80fd9d67 in its round gate and driver), round
3c530d3445d779392b0871acbe47c4f0bb86cd7d44172122f29971ea4e2b28b0 (347,144 bytes, -544); verifier 02ce4424... for all
settlement runs. Same harness as section 4 (`part2/host/r2g_cmp2.sh`: `r2g_cmp.sh` with the verifier as a parameter).

- Independent runs: 15 of 15 the same decision and every account byte-identical; heap-measuring builds the same.
- Sequence (initialize, 256 deposits, checkpoint): all 258 steps equal.
- Settlements at 0/1/3/254/255 leaves: decisions, post-states and compute identical.
- R2F's 24 LiteSVM cases: identical apart from compute.

| Deposit (sequence) | head 66997aaeea6 | round | change |
|---|---|---|---|
| into a lane at 0 | 930,934 | 929,786 | -1,148 |
| at 1 | 1,742,393 | 1,333,763 | -408,630 |
| at 3 | 1,742,292 | 1,333,738 | -408,554 |
| at 254 | 1,751,868 | 1,343,508 | -408,360 |
| at 255 (page rollover) | 1,759,453 | 1,351,161 | -408,292 |
| same page, over 1..254 | 1,742,292 to 1,751,977 | 1,333,710 to 1,343,589 | |
| over 1,400,000 | 255 of 256 | 0 of 256 | |

Independent runs agree (N1 1,333,796; N3 1,333,804; N254 1,343,509; N255 1,351,052; at the real limit the head fails
N1 to N255, the round succeeds). The largest deposit is the rollover, 1,351,161: 48,839 units (3.5%) under the limit.
Initialize 100,172 (F2's replay 99,910), checkpoint 1,003,554, PIN2 settlements 1,233,078 / 1,241,269: unchanged.

Heap high-water mark (`pool-heap-measure-audit` builds: head 92fa3df8..., round 1d58ba05...), the same for head and
round in all 15 runs: **deposit at page rollover 13,022 of 32,768 bytes (headroom 19,746)**; genesis deposit 12,902;
same-page deposit 4,166; initialize 23,831 (headroom 8,937); checkpoint 7,936; PIN2 settlements 11,984 / 13,212.

## P5. X7 driver (R2F's scripts and Pool config)

Lane copy `W/f3/r2g/x7c/bin` of `W/r2f/x7/bin` as it stands for R2F's passing run `r2f-43f80fd9d67` (all 45 script
hashes of that run's manifest equal the files copied); only the output paths differ (`part2/host/x7c-copy-diff.txt`).
Pool config 32d1d2ff... (R2F's). Run `r2g-80a44547ef4` with `FV_CAP_G=6` (`W/f3/r2g/x7c/runs/r2g-80a44547ef4`, copies in
`part2/results/driver/`), status 0:

| Scope | Exit | Wall | Peak RSS | cgroup peak | MemoryMax | memory events |
|---|---|---|---|---|---|---|
| `X7-r2g-80a44547ef4-emit` | 0 | 45:13.21 (gate (viii) 25:51.81, as R2F's 23:51) | 3,385,008 kB | 3,096,326,144 B | 6 GiB | none |
| `X7-r2g-80a44547ef4-sbf` | 0 | 2:33.87 | 651,160 kB | 1,229,426,688 B | 6 GiB | none |

**Every gate passes** (`gates.txt`): (i) both, (ii) both 0 FAILURE rows, (iii), (iii') both, (iv), (iv') both, (iv-c),
(v) verifier text form and Pool sequence form, (vi), (vii), (viii), (viii') with reasons and its field form (190
post-call reads, 0 moved-read uses, 0 without a reason), (ix) both programs 0 A/B/U hits. (The Pool's outdated text
form of (v), step `g5-text-pool`, exits 1 as on R2F's run; it is written to `info/` and is not one of the gates.)
The gate lines are identical to R2F's run on the head's Pool sources (after replacing the run path). **Gate (x)** on
this emission: pass, self-test pass (`gate-x-r2g-80a44547ef4.txt`).

| | verifier program | Pool |
|---|---|---|
| Charon, Aeneas `-abort-on-error` | exit 0, exit 0 | exit 0, exit 0 |
| `Funs.lean` | 69cebbeb...: byte-identical to round 2h's run `W/r2h/x7/runs/r2h-f0b57a47776` | 0d92e6ef... (head 43f80fd9d67/66997aaeea6 af5a4a86...) |
| `Types.lean`, templates | identical to 2h's (01a16c0a..., 1a828d5d..., 851dc214...) | `Types.lean` 74214e04... (head 7c5dfb00...); templates the head's |
| native compile, zero edits | 0 errors | 0 errors |
| SBF | 02ce4424... | 3c530d34... (the round's build) |

The Pool emission against the head's (R2F's run, the same Pool sources; `pool-Funs-head-to-round.diff`, 142 lines):
the three functions no longer reached (`append_one_with_empty_roots`, its closure's `call_once` and instance,
`ValidatedIncrementalMerkleTreeV1::append_one`), the one added (`append_one_to_validated_with_empty_roots`, Source lines
1032-1036 after the doc comment), and the one changed callee in `prepare_deposit_append_v1`; `Types.lean` loses the
closure type only. Nothing else, so round 2h changes nothing in the Pool emission either.

SBF stack offsets against X7's frozen run: 62 rows, all the same (34 verifier, 28 Pool), none in a function reached
by name; the same table as R2F's run.

## P6. Round gate (final)

`R2G-f2-gate`: `FV_CAP_G=6 bash W/fv_slot.sh R2G-f2-gate 10800 bash W/fv_round_checks.sh r2g-80a44547ef4
f3/r2g/src-80a44547ef4 <R2G-f2-verifier> <R2G-f2-pool>` (the lead's script, unchanged since 14 November 23:33), run by
`part2/host/r2g_chain2.sh`: exit 0, 51:29.35, peak RSS 1,709,120 kB, cgroup peak 3,831,939,072 B, MemoryMax 6 GiB, no
memory events. **`status: PASSED`** (`part2/results/roundgate/steps.txt`):

- verifier crate (prover, aspis) 79 passed; core 294 passed, 2 ignored; statement 296 passed; client configuration 15
  passed;
- program tests, deployed: 105 tests, the known 25 failing, no base test with a changed outcome, the two intended
  removals absent, 18 tests only in the round (Stream C's and X8's), all passing; two-transaction: 105 tests, 0 failing;
- Pool crate tests, deployed features: 105 passed, 0 failed (the handler test and the two x2g tests among them);
- integration tests: 9 binaries ok;
- recorded payments: every non-numeric `summary` field equal to R2F's final gate (`W/rounds/r2f-43f80fd9d67`);
  one-transaction compute transfer 1,233,078, withdrawal 1,241,269 (the head Pool gives the same in P4);
- mutants: the observed run byte-identical to the frozen gate's (156,706 lines), deployed verdicts identical;
- worst-case runs: proof hashes as the frozen gate's; each run one unit below its limit fails.

Compute against the head: the gate's own `one_tx_worst`, the same seven specs and verifier, run on the head Pool
5527d950 (`R2G-f2-headworst`, `part2/results/roundgate/f2-worst-case-round-vs-head.tsv`): all 28 runs have the same
compute and the same post-state hash for round and head (difference 0 in every run).

| Case | Head 66997aaeea6 | Round 2g | Frozen |
|---|---|---|---|
| heaviest: withdrawal, 255 leaves, seed 60, page full, marker prefunded 1 lamport | 1,264,035 | 1,264,035 (0) | 1,262,410 (+1,625, +0.129%) |
| recorded transfer / withdrawal, one transaction | 1,233,078 / 1,241,269 | the same | |

Against R2F's final gate (verifier 33d66a28, the same Pool) every worst-case run is +35: round 2h's verifier change.

## P7. Not done, open

- Gate (x) is a standalone script in `tools/aspis-emission-gates/`; adding it to R2F's driver or the round gate is the
  lead's call.
- The heap figures are for the recorded and constructed account lists; inputs that could raise the deposit's heap
  (oversized or extra accounts) were not run.
- No devnet run; aspis-next not moved.

Target not yet established.

## P8. Files (part 2)

- `part2/range-diff.txt`; `part2/comment-table.tsv`.
- `part2/host/`: `fv_emit_gate_deposit_decoder.py` (gate x, the committed copy), `r2g-plant-a-out.patch` (A planted
  out), `r2g_followup_tests.sh`, `r2g_plant_emit.sh`, `r2g_final2_builds.sh`, `r2g_cmp2.sh`, `r2g_chain2.sh`,
  `x7c-copy-diff.txt`.
- `part2/results/`: `fu1`, `fu2` (handler test on the code and on the plant; fu1's planted result discarded, P2),
  `pe1` (planted emission and gate x), `final-builds`, `final-cmp` (P4), `driver` (P5), `roundgate` (P6).
- `part2/receipts.tsv`: every scope of part 2 (caps 4 GiB for builds and runs, 6 GiB for the round gate and the
  emissions; no memory events).
