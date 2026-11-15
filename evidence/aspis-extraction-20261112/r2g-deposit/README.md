# Round 2g: the deposit's repeated lane validation removed (lane R2G)

Tool record, nothing proved. Status: target not yet established.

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
