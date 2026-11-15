# Y3: the Pool's write-order gate (v) on aspis-next 4dceeaab48e

Status: target not yet established. This is a tool record. Nothing here is proved. A translated, elaborated
function is not a verified function, and a passing check is not a proof of the property it checks.

Commits: frozen 3d700effcabe1dbf2d3ceaa3aaa469fcdfb955de (the deployed Pool); round 2c d78cbfaa4037634d91013f884ac89d2e6a718d4a;
round 2d 4dceeaab48e4adca2fef84970ca7842961507a37. The Pool and statement sources of 4dceeaab48e are unchanged at the
head 0e08c52c3cae (`git diff 4dceeaab48e 0e08c52c3ca` touches only the cost probe's trace feature and two manifests).
Pool source trees: frozen f0534e4a7bfe396bcf908bceeda2f82bb9d83a7d, d78cbfaa403 26370f9cca4bfa8ecb002fef61e1e8afbcd4b704,
4dceeaab48e 749537204a5950337d2063b769e97e3e33d279d7; statement crate 7041e580ad19afdbc1d11bb11dc5a4381b0f8c33 (frozen)
and d04c58e9746051f2ca621d95954eac87d237767d (both candidates).

## Summary

- X7's gate (v) part (c) compared text, not writes: for each emitted definition that calls the boundary directly, the
  boundary calls in text order with the next tokens of up to four lines (local variable names and trailing tokens such
  as `match r with`), for exact equality with the same extraction from X2c's run c9 emission. It does not follow calls,
  does not say which account or range a local names, and keys on definition names.
- On 4dceeaab48e it fails because round 2d moved code and renamed locals. On every path of every handler the account
  writes (account, byte range) and their order are the same as at d78cbfaa403, and both equal the frozen handlers'
  writes after the two normalisation rules that round 2c already relied on (section 3). This was established three ways:
  from the frozen source with a script, from the 4dceeaab48e source by reading the round 2d diff, and from the emitted
  Lean of c9, d78cbfaa403 and 4dceeaab48e by following every call from each handler root to the boundary. No write
  order changed, so section 4 of ASPIS-PIN-RULES is not violated on this point.
- Resolution. A new reference is derived from the frozen source only (`reference/reference-frozen-3d700effcab.json`).
  Gate (v) in sequence form (`fv_emit_gate_writeorder_seq.py`) keeps part (b) unchanged and replaces part (c) by a
  per-handler, per-path comparison of (account, range) sequences against that reference. It passes on 4dceeaab48e,
  d78cbfaa403 and X2c c9. It fires on five planted violations (two reorderings, two dropped writes, one wrong account)
  and passes a rename-only control. Two of the planted violations (a dropped page write and a lane write to another
  account) are not detected by the text form even against an up-to-date text reference (section 6), so the change is
  not a loosening for write order. The old text form is kept unchanged, and its FAIL on 4dceeaab48e is recorded.
- Gates (iv) (single route) and (viii) (no read of account data after a handler's first write) were rerun on the
  4dceeaab48e emission. Both pass.
- Host jobs, all Python only:
  - `Y3-gates-1`: exit 0, wall 1:10.69, peak RSS 437,600 kB, cgroup peak 682,745,856 B, no memory events.
  - `Y3-head-1`: the new gate on the head's own Pool emission. Stream C made that emission; this lane made none. Its
    raw output is byte-identical to 4dceeaab48e's. Result: pass.
- Follow-up of 15 November (section 10):
  - Driver patches for g5-pool and g5-verifier, built on R2F's scripts; patched copy at `W/y3/r2f-bin`.
  - A frozen-derived verifier reference: one reachable write path, `close_checkpoint`; the lifecycle writers are
    compiled but unreachable from the entry.
  - The zero checks behind N1 checked by script.
  - Gate (v) in sequence form passes for both programs on R2F 43f80fd9d67, 4dceeaab48e, d78cbfaa403 and the head.
  - Cross-program calls as path steps are not done (10.5).

## 1. What X7's gate (v) compares

`../host/fv_emit_gate_writeorder.py`, with config `../host/fv_emit_cfg_pool.json`.

- The reference is loaded from the config key `reference_raw`, which is
  `W/x2c/pool-c9/runs/A-release/raw/AspisX2` (X2c run c9, `Funs.lean` sha256
  b8de70fae7269b41cc4ab808cdecfc4ecb4aa1c375d39d4081aa8ce5b460e713). The gate runs the same function, `analyse`,
  on that directory and on the emission under test.
- (b) Read before write. This is textual. A definition is reading or writing by a fixed point over the names in its
  text, and it is flagged if the name of a reading definition follows the name of a writing definition in its text.
  The flags must be listed in `examined_flags`. Both flags on 4dceeaab48e are X2c's examined ones, so (b) passes there.
- (c) Order. For every definition with a direct boundary call, the list of strings
  `write_account_data_v1 <tokens>`, where the tokens are those the regex accepts over the call line and the three
  lines after it. The gate requires exact list equality per definition name between the emission and the reference.
  A definition present on only one side fails.
- `reference/reference-old-x2c-c9.json` holds this extraction from c9: the old reference as the gate saw it.

## 2. Why it fails on 4dceeaab48e

| Item reported | Cause |
|---|---|
| checkpoint handler | The calls, accounts, ranges and order are the same. The bytes locals changed from `s`, `s1` to `s2`, `s3`, because round 2d's range checks bind `s`, `s1` first. |
| `write_deposit_accounts_v1` | The page bytes are now chosen by a three-way match before the lane write. Aeneas emits the tail once per page mode, so this definition has three lane writes and calls `write_root_page_v1`. The four page writes moved into `write_root_page_v1`. |
| `write_terminal_accounts_v1` | The calls and order are the same (lane, then page through `write_root_page_v1`, then marker). The locals are renamed, and the marker account is `ai2` because `ai1` is now the page, bound earlier. |
| `write_terminal_page_v1` absent | The frozen-order page writes now live in `write_root_page_v1`. The settlement's page choice became the pure `terminal_page_write_v1`, which returns (index, bytes, error). |
| `write_root_page_v1` absent from the reference | This is the new shared definition. Its four calls are the former page branches with the same ranges in the same order. |

The diff d78cbfaa403 → 4dceeaab48e is `programs/aspis-pool/src/pair_forest.rs` only, with 306 lines added and 77
removed (117 of the added lines are the last hunk, the `x2d_write_range` test module). Before the first write it adds `data_len`
reads, range checks and the choice of the page bytes and page account. It moves the page boundary calls into
`write_root_page_v1`, with the same arguments in the same order. No boundary call is added or removed, none changes
place relative to another on any path, and no write's account or range changes.

## 3. Write sequences per handler

A write is (account, byte range). There are no lamports writes in the Pool, frozen or candidate. The only
`try_borrow_mut_lamports` sites are in test mocks (write-boundary.md), and the frozen derivation lists every
non-test mutable-borrow site.

Normalised frozen sequence (`reference/reference-frozen-3d700effcab.txt` has the raw writes with source lines), and the
completing paths of the emitted handlers (`results/host-run1/v-seq-*.txt`). Identical in c9, d78cbfaa403 and
4dceeaab48e:

| Handler | Path (page mode) | Frozen 3d700effcab (normalised) and emission (c9, d78cbfaa403, 4dceeaab48e) |
|---|---|---|
| AS8I initialize | single | accounts[0] [0,384); accounts[1..8] [0,768) each, in index order |
| AS8C checkpoint | single | accounts[9] [0,192); accounts[0] [0,384) |
| AS8D deposit | FreshGenesis | accounts[1] [0,768); accounts[2] [0,128) |
| | ExistingSamePage | accounts[1] [0,768); accounts[2] [64+32·filled, 96+32·filled); accounts[2] [56,58) |
| | FreshRollover | accounts[1] [0,768); accounts[3] [0,96) |
| ASQ8 settlement | Genesis | accounts[2] [0,768); accounts[3] [0,128); accounts[marker_index] [0,208) |
| | SamePage | accounts[2] [0,768); accounts[3] [64+32·filled, 96+32·filled); accounts[3] [56,58); accounts[marker_index] [0,208) |
| | Rollover | accounts[2] [0,768); accounts[next_index] [0,96); accounts[marker_index] [0,208) |

Frozen source lines (`programs/aspis-pool/src/pair_forest.rs` at 3d700effcab): initialize 2119 (master) and 2120-2122
(lane loop); checkpoint 2185 and 2186; deposit 1173 (lane), then 1174 `match mode` (history.rs 268-279
`write_new_page_unchecked`, 287 and 293 `append_roots_unchecked`); settlement 1796 (lane), 1797 `match layout.page`,
1818 (marker), and 1819 `set_return_data` (not an account write). In both handlers the CPIs (deposit token transfer
1170, withdrawal transfer 1783-1794) come after the borrows and before the first write.

4dceeaab48e source lines (same file): initialize `write_initialize_accounts_v1` 3108, then 3117-3180 (lanes 0 to 7,
written out); checkpoint 3306, 3315; deposit `write_deposit_accounts_v1` 1329 (lane), 1338 `write_root_page_v1`
(1381 two-root prefix, 1388 then 1397 same-page root then counter, 1404 one-root prefix). The page index comes from
`prepare_deposit_writable_page_v1`: 2 for genesis and same page, 3 for rollover. Settlement
`write_terminal_accounts_v1` 2457 (lane), 2466 `write_root_page_v1`, 2470 (marker). The page index comes from
`terminal_page_write_v1`: 3, 3, or `next_index`.

Normalisation (applied by `y3_frozen_writes.py`, printed beside the raw writes; the only differences between the raw
frozen sequence and the candidates):

- N1. The frozen fresh page (`write_new_page_unchecked`) begins with `fill(0)` over the whole page. The fill is
  dropped where the frozen path has checked that account entirely zero: deposit genesis and rollover by
  `require_program_owned_zeroed` in the arm that selects the page (found textually in that arm); settlement genesis and
  rollover by `account_is_zeroed_program_page` in `plan_pair_forest_spend_layout_v1` (frozen lines 1233 and 1277,
  found textually; that the planner applies it to the same account on that path was read, not checked by the script).
- N2. The run of header and root writes after that fill ([0,4), [4,5), [5,6), [6,7), [8,40), [40,48), [48,56),
  [56,58), [64,96), and [96,128) on genesis) goes to a zero page. With no statement between them, it equals one write
  of the hull [0,128) or [0,96) with zeros at the gaps (7, 58..63). This is X2c's change 2 (write-boundary.md, "What
  differs"), which round 2c made and whose state comparison covers it.

The other X2c difference, the borrow acquisition point (frozen: all borrows before the CPI; candidates: one borrow per
boundary call), is not a write and does not enter the sequences. Its trace in the emission is the error exits after a
write (a boundary `Err` return). In each one the writes done are a prefix of the reference sequence (check c2). The
instruction then fails and the runtime discards them. X2c argued that no borrow can fail there; this lane did not
check that argument.

## 4. The new reference

`y3_frozen_writes.py <tree> <out.json> [label]` reads only the frozen source. It reads `programs/aspis-pool/src`, its
`Cargo.toml` (the configured features `r1-split-checkpoint,pair-forest-source-invariant-audit,
pair-forest-source-result-invariant-audit` closed under the `[features]` table) and `crates/aspis-statement/src`
(constants). The script header gives the method and the grammar. Anything outside the grammar stops the script.

- Every non-test mutable-borrow site of the Pool crate is listed. Sites in the four handlers' write functions are used.
  The eight sites in `pair_processor.rs` (`process_pair_private_transfer_with_verifier_v1`,
  `process_pair_withdrawal_with_verifier_v1`) are excluded by name, with X2c's reason (feature
  `pair-afterstate-evidence`, off at deployment; no emitted definition). Any other site stops it.
- Account indices come from the frozen bindings (`accounts.get(K)`, `&accounts[K]`, the slice of lanes, the
  `writable_page` match). Ranges come from the write statements, with `history.rs` inlined and its root loop unrolled.
  A whole-account `copy_from_slice` writes `0..len(source)`, where the length is the array length in the source's type
  (the function that produced it, the method, or the struct field). Each such resolution is printed with its source
  line.
- `opaque_producers` lists, per handler, the frozen functions whose results the reference names values from
  (settlement: `layout = plan_pair_forest_spend_layout_v1(..)`, giving `marker_index` and the `layout.page` variants).
  The gate keeps these opaque in the emission so that both sides name those values the same way.
- Inputs that are named rather than derived: the four handler roots of the deployed dispatch, the two excluded legacy
  functions, the two zero-check function names, and the configured features (from X7's config).
- The derivation was run on a `git archive` of 3d700effcab (Mac) and on the host's `W/src-frz-a` (its `pair_forest.rs`
  and `history.rs` hash the same). The two outputs are equal apart from the source label
  (`results/host-run1/frozen-reference-compare.txt`).

## 5. Gate (v), sequence form

`fv_emit_gate_writeorder_seq.py <config> <raw dir> <reference.json>`, using `fv_emit_writeseq.py`.

- (b) This is X7's part (b) unchanged: `analyse` is copied verbatim from `fv_emit_gate_writeorder.py`, lines 22-60,
  checked by string inclusion. X7's per-definition text lists are printed for the record and not compared.
- c1. Each handler root of the reference is executed symbolically on the emitted text. Writing definitions are inlined.
  Other calls are opaque values. A `match` or `if` on an opaque value forks with the arm recorded as a constraint, and
  `CoreOpsTry.branch r` is read as `Continue` iff `r = Ok`. At a path's end, the account index and range of each write
  are reduced by forcing opaque emitted definitions under the path's constraints, never those in `opaque_producers`.
  Every path that may complete must carry one page-mode label, and the set of (label, sequence) must equal the
  reference's. A completing path with a missing, extra, retargeted, resized or reordered write fails.
- c2. Every path that ends in an error after a write must have written a prefix of the reference sequence of its label.
  A path without a label (it ended before the page mode was taken) must have written a prefix of every label's
  sequence.
- c3. The same comparison runs from `processor.process_instruction` against the union of the handlers' references. No
  path runs the writes of two handlers, or a write outside them.
- c4. Every definition that may write was inlined on some run.
- The number of paths dropped because no forced result was consistent with them is printed: 0 on all three emissions.
- Limits. The gate reads the emitted text, not elaborated terms. Overflow is not modelled. A path through an index out
  of bounds (an abort) is not distinguished. A boundary call inside a closure or `loop` body stops the tool, and none
  occurs. Symbolic indices are named by field (`marker_index`) or by variant and binder (`Rollover.next_index`), so two
  different values with the same name would not be told apart; the planted M5 shows that a constant index is. The
  bytes written are not compared. The X2c/X2d state comparisons (1,083 handler calls, byte-identical) and X8's
  differential tests cover the bytes; they are tests, not checks of the emission.

## 6. Planted cases

Emission mutants are text copies of the 4dceeaab48e raw `Funs.lean`, made by `y3_plant.py` (each edit matches
exactly once). They are not compiled. Diffs, hashes and outputs are in `planted/emission/` and
`results/host-run1/plant-*`. The text-form column runs X7's unchanged gate with the UNMUTATED 4dceeaab48e emission as
its text reference. That is a demonstration of what the text form can see; it is not a proposed reference.

| Case | Gate (v) sequence form | X7 text form, up-to-date text reference |
|---|---|---|
| M1 same-page append: counter before root (within `write_root_page_v1`) | FAIL (fires) | fires |
| M2 settlement: marker before page (across definitions) | FAIL (fires) | fires, but only because the moved call's trailing tokens changed |
| M3 settlement: marker write dropped | FAIL (fires) | fires |
| M4 deposit genesis: page write dropped | FAIL (fires) | passes (misses it: the dropping definition has no direct boundary call) |
| M5 settlement: lane image to accounts[3] | FAIL (fires) | passes (misses it: the call text is unchanged) |
| N1 control: one local renamed | pass | fires (false alarm) |

Frozen-side plants (`planted/frozen/`):

- F1 moves the marker write before the lane write in the frozen settlement. The derived reference changes accordingly,
  and the gate on the real 4dceeaab48e emission then FAILS (`F1-gate-on-4dceeaab48e.txt`).
- F2 adds a function with a mutable borrow. The derivation stops ("a mutable-borrow site is not accounted for").

## 7. Runs and inputs

- Host: `bash W/fv_slot.sh Y3-gates-1 1800 bash W/y3/bin/y3_host_runs.sh run1` (slot 2, admitted on the first try).
  - Result: exit 0, wall 1:10.69, peak RSS 437,600 kB, cgroup peak 682,745,856 B, memory events all 0.
  - Receipt: `results/host-run1/receipt/`. Outputs: `W/y3/runs/run1`, copied to `results/host-run1/` without the mutant
    `.lean` copies.
  - Input hashes (scripts, reference, raw emissions, frozen sources, LLBCs): `results/host-run1/inputs.sha256`.
- Raw `Funs.lean` sha256: 4dceeaab48e 6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7 (equal to X2d's
  own emission `X2d-pool-2`); d78cbfaa403 ca2f60f0abb269d537a57f0e5cc67572ca417cbcad21f39e4ec71483cb3aa8bb; X2c c9
  b8de70fae7269b41cc4ab808cdecfc4ecb4aa1c375d39d4081aa8ce5b460e713.
- Results of run1 (`exits.tsv`):

| Run | Result |
|---|---|
| gate (v) sequence form on 4dceeaab48e, d78cbfaa403 and X2c c9 | exit 0, pass on each |
| X7's gate (v), text form, unchanged | 4dceeaab48e FAIL (as in X7); d78cbfaa403 pass |
| emission mutants M1 to M5 | sequence form FAIL on each |
| control N1 | sequence form pass |
| frozen reference derived again on the host | equal to the committed one |

- Mac: the same gate on hash-identical copies of the three emissions (`results/local/`; hashes in `inputs.sha256`) gave
  the same results.

## 8. Gates (iv) and (viii) on 4dceeaab48e

Both scripts are unchanged copies of `W/x7/bin` (hashes in `inputs.sha256`), run in the same scope.

- (iv) `fv_emit_gate_writeroute.py` (`results/host-run1/iv-writeroute-4dceeaab48e.txt`):
  - It fires on X1's planted rw2b LLBC (6 calls from the three lifecycle handlers).
  - The verifier and Pool LLBCs have 0 calls each, and the source and LLBC sides agree. Result: pass.
  - X7's caveat about `fv_x1b_llbc.py` (hash-consed ids of different kinds merged in one table) applies to this run
    as well. It was not rechecked with a context-aware reader.
- (viii) `fv_emit_read_after_write.py`:
  - Planted positives: 6 of 6 reported. Planted negatives: 3 of 3 pass.
  - Pool 4dceeaab48e: the four handlers and `processor.process_instruction` pass. Verifier 4dceeaab48e:
    `close_checkpoint` passes.

## 9. Not done, and what blocks

- `fv_emit_job.sh` on future-version is not changed. To wire the sequence form, replace the Pool's step `g5-pool` with
  `python3 -I $B/fv_emit_gate_writeorder_seq.py $CF $R <reference-frozen-3d700effcab.json>`. That needs the two new
  scripts and the reference in `$B`, plus `fv_emit_writeseq.py`'s import of `fv_emit_read_after_write.py`. The
  verifier's `g5-verifier` (text form against X1b run G) passes and is left as it is. This is the lead's merge
  decision.
- The verifier program's `close_checkpoint` has no frozen-derived reference. Its text-form gate (v) passes.
- The head's own emission was made by Stream C's X7 driver run, `W/sc-x7gates/x7/runs/0e08c52c3ca` (`emit-pool` exit
  0, 6:21.83). This lane did not run an emission. Its Pool raw output is byte-identical to the 4dceeaab48e emission in
  all four files (`Funs.lean` 6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7, `Types.lean`
  e6acdb393f1da8540629560a15507944f06340417167a146369347fc5a59eca5, and both templates).
  - Job: gate (v) in sequence form, run on those files in scope `Y3-head-1` (`y3_head_run.sh`, Python only, slot 2).
  - Receipt: exit 0, wall 0:01.92, peak RSS 30,116 kB, cgroup peak 25,690,112 B, no memory events.
  - Result: pass, with the same sequences as on 4dceeaab48e. X7's text form gives FAIL there, as on 4dceeaab48e.
    Outputs: `results/host-head1/`.
- Not checked by a tool: that the zero checks of N1 apply to the same account on the same path (they were found
  textually and read); X2c's argument that no borrow can fail at the moved acquisition point; the bytes written.
- Nothing about any emitted function is proved.

## 10. Follow-up of 15 November: driver patches, the verifier, scripted zero checks

Sections 1 to 9 describe the first round (14 November) and stay as its record. This section supersedes section 9's
first two items and the first "not checked" item.

### 10.1 Driver patches, built on R2F's scripts

The patches are diffs against R2F's bin directory `W/r2f/x7/bin` (equal to the repository copy
`r2f-cpi-read/host/x7-lane-copy` for `fv_emit_job.sh`, sha256 ebbbf362…). Apply them in this order with `patch -p1`
inside a copy of that directory. The patched copy keeps R2F's own gate changes ((vi) form C, (viii') read after call,
(iv-c), (ix)), because it is R2F's directory with only the lines below changed.

| Patch | Changes |
|---|---|
| `patches/g5-pool-on-r2f.patch` | `fv_emit_gate_writeorder_seq.py` and `fv_emit_writeseq.py` (this round's versions; R2F's copies were the first round's, unchanged); new `fv_emit_writeorder_ref_pool_3d700effcab.json` (the Pool reference, below); step `g5-pool` reads that reference instead of `fv_emit_writeorder_reference_frozen.json` (left in place, unused) |
| `patches/g5-verifier-on-r2f.patch` | step g5 the same for both programs: the text form to `info/v-writeorder-text-$P.txt`, the sequence form to `gates/v-writeorder-seq-$P.txt` with `fv_emit_writeorder_ref_${P}_3d700effcab.json`; new `fv_emit_writeorder_ref_verifier_3d700effcab.json` |

The patched copy on the host is `W/y3/r2f-bin`: a new directory, made by `y3_host_runs2.sh` with `cp -r` of R2F's
directory and the two patches. Nothing of R2F's was changed in place. Its files:
- `fv_emit_job.sh` f6593be8b3a8fc6d9cfd0d8f57dfce23d0296cba1a2af087a9c98964413e7894;
- `fv_emit_gate_writeorder_seq.py` 6a2d68acfdd67ffb8cab2fcec4deac9fcde364dcc1f945717fedd8590df685a5;
- `fv_emit_writeseq.py` 7412b1f75df236f5d6fa52f7f82f41287856462fb1075c5b282ced0577f2e82d;
- the Pool reference 79d30540691b0385d5f7ab9275e64176cfea95e20c1cde6467db048168343f41;
- the verifier reference b25c38ee0fc4deb3f2cdcdcdbfacb8e31daf9ff71d0d41a788dccc5645b7712b.

The first round's patches against X7's `host/` copy are withdrawn.

### 10.2 What changed in the scripts

- `y3_frozen_writes.py` takes a program config (`y3_frozen_cfg_pool.json`, `y3_frozen_cfg_verifier.json`) and reads
  the program crate as its module tree from `lib.rs`, honouring `#[path]`. Inside functions it also skips blocks under
  a false `cfg`. It scans the library crates (statement, core, and the verifier's library) for mutable-borrow sites and
  finds none.
- New write forms in the derivation: a borrow used in place (`A.try_borrow_mut_data()?.fill(0)`) and a lamports write
  `**A.try_borrow_mut_lamports()? = V`. A whole-data `fill(0)` without a zero check stays a write of `[0, len)`.
- The admission check (header item 5) works from the entry's guard and the dispatch's match on the first byte. The
  scripted zero checks are in 10.4.
- The Pool reference (`reference/reference-frozen-pool-3d700effcab.json`) has the same handlers, paths, raw and
  normalised sequences and labels as the first round's (checked by script). It adds the fields `program`, `entry`,
  `admission`, `borrow_sites`, `zero_checks` and `entry_paths_without_writes`, and its N1 notes carry the zero-check
  evidence.
- `fv_emit_writeseq.py` reads the form of each boundary from the arity of its bodiless declaration: D (account, start,
  end, bytes), Z (account: the whole data to zero, compared as `[0, len)`) and L (account, value: the lamports). It
  also reads integer literal patterns (`| 7#uscalar =>`).
- `fv_emit_gate_writeorder_seq.py` compares through one key (a range, or `lamports`) and takes the entry from the
  reference. In c3 it adds the empty sequence where the reference lists reachable routes without writes.

### 10.3 The verifier program

The frozen source (3d700effcab) was read at feature `aspis` with the default features. The closure is `aspis`,
`custom-heap`, `one-tx`, `pool-adapter`, `private-leaf-salts` and the ten arithmetic features
(`reference/reference-frozen-verifier-3d700effcab.txt`).

- Entry. `process_r1_cost_probe_instruction` returns an error unless `pool_route::admitted(data)` holds, then calls
  `r1_pool_adapter::process`. This was checked on the entry's text at these features.
- The guard admits only the first bytes 3 (`[3, 10]`, `[3, 11]`), 65 (`"ASQ8"`) and 7 (`is_close_checkpoint`).
- Dispatch. `process` has these arms:
  - `Some(4)` `lifecycle_init`, `Some(5)` `lifecycle_write`, `Some(6)` `lifecycle_finalize`: unreachable.
  - `Some(CLOSE_CHECKPOINT_TAG = 7)` `close_checkpoint`: reachable.
  - `_ if [3, 10] | [3, 11]` `stage1` and `_` `stage2`: reachable.
- Lifecycle handlers. At `aspis` the frozen program compiles them, with their data borrows at r1_pool_adapter.rs 357,
  393 and 420. The candidate compiles them out of the one-transaction configuration since round 2b. In the frozen
  program they are unreachable from the entry: they are dispatched only by first bytes 4, 5 and 6, which the guard
  never admits, and they are called nowhere else.
- stage1 and stage2. stage1 at `one-tx` returns an error. stage2 (the one-transaction verification) holds no
  mutable-borrow site: every non-test site at the deployed features is accounted for. lib.rs 87 and 124 and
  r1_pool_adapter_owned.rs 581 are compiled out.
- So one write path of the frozen verifier is reachable from the one-transaction entry: `close_checkpoint`, tag 7.
  Its sequence is `accounts[0] [0, len)` (checkpoint data zeroed, 1053), then `accounts[0] lamports` (:= 0, 1054),
  then `accounts[1] lamports` (base := total, 1055). A completing path through stage1 or stage2 writes nothing.
- The verifier emissions are byte-identical: d78cbfaa403, 4dceeaab48e, the head (Stream C) and R2F 43f80fd9d67 all have
  `Funs.lean` 9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22.
- The sequence form passes on them:
  - c1: close_checkpoint has the same sequence.
  - c2: its three error exits write prefixes.
  - c3: from the entry, 23 paths, equal to the reference plus the routes without writes.
- Planted verifier mutants (`planted/emission-verifier/`, made by `y3_plant.py <raw> <out> verifier`):

| Case | Sequence form |
|---|---|
| V1 the base's lamports before the checkpoint's | fires |
| V2 the data zeroed last | fires |
| V3 the data not zeroed | fires |
| V4 the total written to the checkpoint's lamports | fires |
| V5 a zeroing write added on the settlement route (stage2 arm) | fires (c3) |
| NV1 control, a local renamed | passes |

- The old text form against an up-to-date text reference fires on V1 to V5 and gives a false alarm on NV1 (all
  verifier mutations change the text of a direct boundary call).
- Frozen-side verifier plants (`planted/frozen/`):
  - F3: `admitted` also takes `[4, 0]`. Arm `Some(4)` becomes reachable and the derivation stops ("a mutable-borrow
    site is not accounted for").
  - F4: the two lamports writes are swapped. The reference changes, and the gate on the real emission fails.

### 10.4 The zero checks behind N1, now checked by script

For every path where N1 drops a `fill(0)`, `y3_frozen_writes.py` requires all of the following. Otherwise it keeps
the fill. The evidence for each case is printed in `reference-frozen-pool-3d700effcab.txt` ("zero checks behind
normalisation N1") and stored under `zero_checks`.

- The check is on the account the path writes, on that path, before the first mutable borrow.
  - Deposit (FreshGenesis, FreshRollover). In the arm of `match mode` that selects the written page, a
    `?`-propagated `require_program_owned_zeroed(X, ..)?;` (pair_forest.rs 1117 and 1155) whose X resolves to the
    written account (accounts[2], accounts[3]).
  - Settlement (Genesis, Rollover). The handler binds `layout = plan_pair_forest_spend_layout_v1(..)?` before its
    first mutable borrow and matches `layout.page`. In the planner, the branch that constructs `Genesis` has the
    conjunct `account_is_zeroed_program_page(current, ..)?` with `current = accounts.get(3)` (1233). The branch that
    constructs `Rollover { next_index, .. }` returns an error unless `account_is_zeroed_program_page(next, ..)?`
    holds, with `next = accounts.get(next_index)` (1277). That is the same `next_index` stored in the variant, so the
    checked account is `accounts[@Rollover.next_index]`, the written one.
- The check tests every byte of that account's data. Its body calls `page_bytes_are_zero` on the account's own data
  (`let data = account.try_borrow_data()?` or `&account.try_borrow_data()?`). The predicate's body must be one of a
  fixed list of accepted all-zero texts; here it is `data.is_empty() || (data[0] == 0 && data[..data.len() - 1] ==
  data[1..])` (history.rs 60).
  - For `require_program_owned_zeroed` (a Result): the predicate's failure returns an error.
  - For `account_is_zeroed_program_page` (a bool): the true result is the predicate's.

Still not checked by a tool:
- that nothing writes the page between the check and the fill. The frozen handler's only mutable borrows are in the
  write region after the check, and the calls between cannot write a Pool-owned account's data. That second point is
  a runtime rule, read, not checked;
- that the list of accepted predicate forms is right. It is one text, read.

### 10.5 Cross-program calls as path steps: not done

Stream C's addition: every call that moves lamports or changes an owner or size as a path step, with program,
instruction kind, accounts written, and static amounts. It is not implemented in this round, for two reasons.

- What exists. The frozen derivation records the calls it meets in the write region as "other" steps: the deposit's
  token transfer, and the withdrawal transfer at 1783. It does not record the creations before the write region, and
  the gate compares no call. Neither tool resolves an instruction's kind or accounts.
- What it needs, on both sides:
  - Frozen side: walk each handler from its start. Follow the creation wrappers (`create_or_allocate_pda_with_rent`,
    `create_or_allocate_with_seed_with_rent`, `initialize_vault_account`,
    `create_pair_forest_nullifier_marker_if_needed_v1`) and the instruction builders (`system_instruction::*`, the
    token instructions built in the transfer plans, the verifier call). Read off the accounts each call writes and the
    static size or amount.
  - Emission side: read the runtime trait's methods (`invoke` and `invoke_signed` at the head;
    `invoke_copy_v1` and the four other copy methods at R2F) and resolve their instruction values, which come from
    SDK builders or from Aspis plan functions.
- Initialize cannot be compared by enumerating paths. Each of the nine optional creations (master and eight lanes) has
  four outcomes (none; create_account; transfer, allocate, assign; allocate, assign), and the vault adds more: about
  4^10 ≈ 1.05 million paths on each side. Proposed design, still path-based: each creation-wrapper call is one step
  whose set of alternative call sequences is compared once per call site. That leaves 2^10 = 1,024 handler paths in
  initialize, and few elsewhere. The plant "a call moved relative to a data write" needs this.
- Estimate: about one working day for this lane, covering both sides, the plants and the runs on the three commits
  and R2F's.

### 10.6 Runs

- Host scope `Y3-r2f-1`: `FV_CAP_G=2 bash W/fv_slot.sh Y3-r2f-1 1800 bash W/y3/bin2/y3_host_runs2.sh r2f1`.
  - Receipt: exit 0, wall 0:38.48, cap 2G (high 1536M), peak RSS 36,868 kB, cgroup peak 74,612,736 B, memory events
    all 0.
  - Outputs: `results/host-r2f1/` (receipt included). The mutant `.lean` copies were deleted after the run; their hashes
    are in `plant-make-*.txt`.
- Patches: both applied to the copy of `W/r2f/x7/bin` (`patch.txt`).
- References: re-derived from the host's `W/src-frz-a` for both programs; equal to the committed ones apart from the
  source label.
- Step g5 of the patched driver, extracted from `W/y3/r2f-bin/fv_emit_job.sh` and run with the outputs under
  `W/y3/runs/r2f1/<label>`. This is post mode: no emission, and nothing written into the R2F or X7 run directories.

| Emission | Pool sequence form | Verifier sequence form | Text form (info/) |
|---|---|---|---|
| R2F 43f80fd9d67 | pass | pass | Pool FAIL (as known), verifier pass |
| 4dceeaab48e | pass | pass | Pool FAIL, verifier pass |
| d78cbfaa403 | pass | pass | both pass |
| head 0e08c52c3ca (Stream C's run) | pass | pass | Pool FAIL, verifier pass |

- X2c c9 (Pool): sequence form passes.
- Pool mutants M1 to M5 fire and N1 passes. Verifier mutants V1 to V5 fire and NV1 passes.
- Mac: the same gate on hash-identical copies of R2F's Pool and verifier emissions and of the earlier ones
  (`results/local-followup/`) gave the same results.

### 10.7 Cross-program calls as ordered path steps (Y3 continuation)

Status: target not yet established. This is a tool record, not a proof. This section supersedes section 10.5's
"not done" description. The implementation was handed over at `703dd6f02df`; this continuation runs it on the host.

Design:

- The frozen-source derivation walks each handler from its start, including calls before the first mutable borrow.
  A call-making helper is followed through its completing alternatives. System calls creating one account are
  grouped as a `CREATE` step with account, payer, static size and owner, and their realised call sequences are
  retained in `create_runs`. Other instructions become `CALL` steps with program, first data byte and writable
  accounts, resolved from the instruction literal or its producer and the call-site accounts.
- The emission extractor follows runtime `invoke`/`invoke_signed` and R2F's five copy methods, including emitted
  trait instances. Call-making helpers are summarised by call steps, outcome and argument-rooted constraints.
  Instruction producers are forced without recording duplicate events. Creation alternatives are compared once
  per call site, avoiding a Cartesian expansion of all internal creation choices.
- c1 and c3 compare the ordered call-and-write steps per handler and from the entry. c2 requires error exits to be
  reference prefixes, including before a page label is fixed. c5 compares every creation's realised call alternatives
  and requires failed call runs to be prefixes. The reference remains derived from frozen `3d700effcab`, never
  from an emission being checked. Initialize has 1,024 completing sequences, checkpoint 2, deposit 5 and settlement 12.

Run: `FV_CAP_G=2 bash W/fv_slot.sh Y3C-calls-1 3600 bash W/y3/bin3/y3_host_runs3.sh calls1`.
The scope was started by `nohup` in its own SSH call, then polled by one local waiter at 60-second intervals.
A transient SSH reset was handled by a single 60-second connectivity loop; the same host scope continued.
Only one host attempt was needed; no runner or gate fix was made. Receipt (`results/host-calls1/receipt/`):
exit 0, wall 45:40.70, peak RSS 313,904 kB, cgroup peak 382,369,792 bytes, swaps 0, cap 2G/high 1536M,
MemorySwapMax 0, and all memory events zero. The runner's exit 0 means it finished collecting reports; the expected
plant and informational text-gate failures are recorded individually in `exits.tsv`.

All outputs (8.3 MiB, no `.lean` files) are copied to `results/host-calls1/`, with `inputs.sha256`, `exits.tsv`,
`summary.txt`, references and receipt. `y3_audit_calls.py results/host-calls1` passes locally and writes `audit.tsv`:
it checks all ten requested real-emission sequence verdicts, the extra c9 verdict, all 17 plant verdicts, the new
plants' handler isolation, staged-input and tool hashes, reference equality and absence of `.lean` files.

The host references re-derived from `W/src-frz-a` match both committed call-step references apart from `source`.
The patched driver copy is `W/y3/r2f-bin-calls`; its extractor and sequence-gate hashes match the committed files.
Only g5 was extracted from that driver and executed, with all output redirected under `W/y3/runs/calls1`.

| Emission (read only) | Pool sequence form | Verifier sequence form | Old text form (info only) |
|---|---|---|---|
| `W/f3/r2g/x7c/runs/r2g-80a44547ef4` | pass | pass | Pool FAIL; verifier pass |
| `W/r2f/x7/runs/r2f-43f80fd9d67` | pass | pass | Pool FAIL; verifier pass |
| `W/x7/runs/4dceeaab48e` | pass | pass | Pool FAIL; verifier pass |
| `W/x7/runs/d78cbfaa403` | pass | pass | both pass |
| `W/sc-x7gates/x7/runs/0e08c52c3ca` | pass | pass | Pool FAIL; verifier pass |

On final-head Pool, c3 covers 30,183 entry paths; c5 matches all 14 creation alternatives and their failed-run
prefixes. Forcing removes 42 paths inconsistent with the already selected deposit mode (as in the handoff's Mac run).
The additional X2c c9 Pool sequence check passes. No call/write-step difference from the frozen reference was found
on any real emission checked. The old text-form Pool failures remain informational and are retained, not erased.

Host plant results (uncompiled text mutations, made by the unchanged `y3_plant.py`):

| Plant | c1 handler(s) differing | Gate |
|---|---|---|
| CI initialize writes before creations | initialize only | FAIL (detected) |
| CC checkpoint writes before creation | checkpoint only | FAIL (detected) |
| CD deposit writes before transfer | deposit only | FAIL (detected) |
| CS settlement writes before withdrawal | settlement only | FAIL (detected) |
| NC checkpoint local renamed | none | pass |
| M1 reordered page append | deposit and settlement (shared helper) | FAIL (detected) |
| M2, M3, M5 | settlement | FAIL (detected) |
| M4 dropped genesis page | deposit | FAIL (detected) |
| V1-V4 | close_checkpoint | FAIL (detected) |
| V5 write on settlement route | none at c1; entry c3 differs | FAIL (detected) |
| N1, NV1 local renames | none | pass |

Lead's answers, supplied with the continuation:

- M1-M5 and V1-V5 remain on `4dceeaab48e`. The new CI, CC, CD and CS call plants and NC control use final-head
  `80a44547ef4`; no plant rebase is required.
- Static call amounts (rent-based lamports, deficit and token amount) are not compared. This is an accepted limit.
  Lane F2's fixtures compare every Pool call with its data dynamically, and Stream C's whole-handler tests compare
  every CPI made. Those dynamic runs are coverage supplied by those lanes, not runs performed by this continuation.
- The verifier call is identified by program, first data byte and writable accounts. This is an accepted limit.
  Its full account list is compared dynamically by those same F2 and Stream C runs.

CI's planted initialize reorder is detected at c1 (43,017 paths; 1,024 completing sequences on each side, only
one in common). Its other three handlers match at c1. Its c3 entry traversal stops with "more than 50000 paths";
that extra plant diagnostic is a tool limit, not a completed entry comparison. The limit was not raised.

Other limits: this is symbolic interpretation of emitted text, not elaborated Lean terms or a refinement proof.
Overflow and index-abort behaviour are not modelled; symbolic account indices use field/variant names, and written
bytes are not compared. The existing zero-fill normalisation and its stated runtime assumptions remain. No Lean
compilation, Rust build, new emission, dynamic fixture run, source change or proof work is part of this continuation.

## Files

| File | Content |
|---|---|
| `y3_frozen_writes.py` | Frozen-source derivation of the reference (program config, module tree, admission, zero checks) |
| `y3_frozen_cfg_pool.json`, `y3_frozen_cfg_verifier.json` | Program configs of the derivation |
| `fv_emit_writeseq.py` | Per-handler, per-path write sequences of an emission (symbolic execution of the emitted text) |
| `fv_emit_gate_writeorder_seq.py` | Gate (v), sequence form: (b) unchanged; (c) c1-c4 against the reference |
| `y3_plant.py` | Emission mutants: Pool M1-M5, N1; verifier V1-V5, NV1; final-head call plants CI, CC, CD, CS and NC |
| `y3_host_runs.sh` | The host run (one scope) |
| `y3_head_run.sh` | The gate on the head's Pool emission (one scope) |
| `y3_host_runs2.sh` | Follow-up host run: the patched R2F copy, references, g5 on five emissions, plants (one scope) |
| `patches/g5-pool-on-r2f.patch`, `patches/g5-verifier-on-r2f.patch` | Driver patches on R2F's bin (`patch -p1`, in that order) |
| `reference/reference-frozen-{pool,verifier}-3d700effcab.{json,txt}` | This round's references and derivation reports |
| `reference/reference-frozen-3d700effcab.{json,txt}` | First round's Pool reference and report (superseded by the pool file above; same sequences) |
| `reference/reference-old-x2c-c9.json` | Old reference: X7's text extraction from X2c c9 |
| `results/host-run1/` | Host outputs and receipt of `Y3-gates-1` |
| `results/host-head1/` | Host outputs and receipt of `Y3-head-1` (head emission by Stream C) |
| `results/local/` | Mac runs of the same gate on hash-identical emission copies |
| `planted/emission/`, `planted/emission-verifier/`, `planted/frozen/` | Planted diffs and patches, hashes, and outputs (first-round gate outputs for the Pool mutants; this round's in `results/host-r2f1/`) |
| `results/host-r2f1/`, `results/local-followup/` | Follow-up runs |
| `y3_host_runs3.sh` | Call-step host run (one scope; Python and patch only) |
| `patches/g5-calls-on-g5.patch` | Call-step update on top of the two g5 patches in the R2F copy |
| `reference/reference-frozen-{pool,verifier}-calls-3d700effcab.{json,txt}` | Frozen references including ordered call steps |
| `results/host-calls1/` | Continuation host outputs, input hashes, receipt and audit |
| `y3_audit_calls.py` | Local audit of the captured call-step reports and input hashes |
