# The consolidated X7 driver for the final head (lane Y1, 15 November)

Status: a tool record. Nothing here is proved or established. A passing gate is a check of the property it names on
the inputs it ran. Target not yet established.

This directory is the one X7 driver the lead asked for. It merges:
- lane R2F's scripts (`W/r2f/x7/bin`, round 2f final 43f80fd9d67);
- Y1's gate (ix) steps, previously a patch on `aspis/y1-backfn-20261114`;
- Y3's gate (v) patches (ee564563d11 on `aspis/y3-writeorder-20261114`);
- F3's deposit-decoder gate (x) (aspis-next 80a44547ef4);
- the borrow-confinement step (xi), for the soundness lead's O-BORROW.

Host copy: `W/y1/final-bin`, replaced only by rename. `W/x7/bin` is not touched; the lead installs this by rename.

## 1. Every gate and its source

| gate | step | scripts | source |
|---|---|---|---|
| (i) bodiless Aspis declarations | g1-P | fv_emit_bodiless.py | X7; R2F accepts the config's cpi_read_boundaries |
| (ii) completeness | g2-P | fv_emit_complete.py | X7 |
| (iii) reversed mutable iterator, name scan | g3 | fv_emit_gate_mutiter.py, fv_x1b_*.py | X7 |
| (iii') the same by type | g3t | fv_emit_gate_types.py iter | X7 |
| (iv) account write route, name scan | g4 | fv_emit_gate_writeroute.py | X7 |
| (iv') mutation calls by type | g4t | fv_emit_gate_types.py state | X7 |
| (iv-c) cross-program call route (Pool) | g4c | fv_emit_gate_cpiroute.py | R2F |
| (v) read before write and write order, sequence form, both programs | g5-P | fv_emit_gate_writeorder_seq.py, fv_emit_writeseq.py, fv_emit_writeorder_ref_{pool,verifier}_3d700effcab.json | Y3 (patches g5-pool-on-r2f, g5-verifier-on-r2f); cross-program calls are not yet path steps (each run says so in notes.txt) |
| (v) text form (information only, info/) | g5-text-P | fv_emit_gate_writeorder.py | X7 |
| (v-teeth) Y3's emission mutants | t5 | fv_emit_gate_v_teeth.sh, y3_plant.py | Y3's plants; wrapper Y1 |
| (vi) boundary grammar, forms D/Z/L/H and C with the owner element | g6 | fv_emit_gate_grammar.sh, fv_emit_boundary_check.py, fv_emit_negatives/, fv_emit_negatives_c/ | X7; R2F (form C) |
| (vii) target_os sites | g7 | fv_emit_gate_targetos.py | X7 |
| (viii) read after write | g8 | fv_emit_gate_raw.sh, fv_emit_read_after_write.py, fv_emit_raw_planted/ | X7 |
| (viii') read after call; account-sensitive with reasons, teeth on the head and on P1/P2 | g8 | fv_emit_read_after_call.py, fv_emit_account_fields_llbc.py, fv_emit_no_cpi.py, fv_emit_rac_reasons.py, fv_emit_rac_planted/ | R2F |
| planted controls of the scans | plant | fv_emit_plant.sh, fv_emit_plant/ | X7 |
| (ix) dropped give-back (A/B/U), exact give-backs from the LLBC | g9-P | fv_emit_gate_backfn.py, fv_emit_gate_backfn_libtypes.tsv | Y1 (boundary list: write_boundaries only) |
| (ix-C rows) every rule C/D callee has a trust row | g9c-P | fv_emit_gate_rulec_rows.py, trust/ | Y1 |
| (ix-E) iterator walks E1-E3 | g9e-P | fv_emit_gate_iterwalk.py, fv_emit_gate_iterwalk_keeps.txt | Y1 (two keeps, provisional, pending Y2) |
| (ix-C2) every externals.tsv row has a trust row | g9c2-P | fv_emit_gate_extmap.py, trust/ | Y1 |
| (ix-C3) every class change of the maps is in the changelog | g9c3-P | fv_emit_gate_changelog.py, trust/ | Y1 |
| (ix-teeth) every Y1 check on its plants | t9 | fv_emit_gate_y1_teeth.py, fv_emit_y1_teeth/ | Y1 |
| (x) deposit lane decoder (Pool), self-test and planted emission | g10-pool | fv_emit_gate_deposit_decoder.py (unchanged), fv_emit_gate_x_deposit.sh | F3; wrapper Y1 |
| (xi) borrow confinement, both programs, planted emission on the Pool | g11-P | fv_emit_gate_borrow.py | Y1 (O-BORROW) |
| (driver) every expected gate line present | end | fv_emit_job.sh | Y1 |

The driver also runs the tables, the shared-function comparison, bodycmp, consteval and the manifest, as in X7.

## 2. Every change accounted for

- **`W/x7/bin` and the repo `host/`:** `W/x7/bin` is an exact subset of `evidence/aspis-extraction-20261112/host/` on
  future-version. Every file it holds is identical there.
- **`DIFF-x7bin-to-r2f.txt`:** the full diff from `W/x7/bin` to R2F's scripts. `CHANGES.tsv` lists every changed file
  with what changed.
- **`DIFF-r2f-to-final.txt`:** the full diff from R2F's scripts to this directory: Y3's patches, Y1's and F3's additions,
  and the output-root parameter.

## 3. How a run goes

- **`PHASE=emit`:** tools, tree, Charon and Aeneas.
- **`PHASE=native`:** the zero-edit native compile.
- **`PHASE=post`:** gates, tables, comparison, constants and manifest.
- **`PHASE=all`:** emit, native and post in one scope.

Each phase can run in its own `fv_slot.sh` scope with its own cap. `FV_X7_ROOT` sets the output root (default `W/x7`).
`fv_emit_candidate.sh` launches the phases as before, and its `--ref` may be an absolute path.

A post phase on a run assembled from another run's emission first makes `tree/`. The gates that read resolved features
stop the run if those files are missing. That missing check is what rehearsal-1 exposed (section 5).

`gates.txt` ends with `gate (driver) every expected gate line present`, so a step that crashed and printed no gate line
fails the run. `notes.txt` records that gate (v) does not yet take cross-program calls as path steps.

The plants are listed in section 4. Some run inside every driver run: the R2F, X7 and Y1 teeth, Y3's emission mutants,
F3's self-test and planted emission, Y2's negative control and the borrow plant. Y3's frozen-source plants ran once.

## 4. Plants: every gate fires on its plants with this driver

| gate | plants | where | result |
|---|---|---|---|
| (iii), (iv) scans | X1b probe-m, X1 rw2b, control2 | `plant` step, every run | as in X7 |
| (v) | Y3 emission mutants M1-M5 must FAIL, N1 must pass; verifier V1-V5 must FAIL, NV1 must pass | `t5`, every run | 12 of 12 as expected (rehearsal-2 and the pin run) |
| (v) | Y3 frozen-source plants: F1, F4 change the reference and gate (v) FAILs on the real emission; F2, F3 stop the derivation; the unpatched frozen tree reproduces both references | `y1-backfn/y1_vplants/y1_v_frozen_plants.sh`, job Y1-vfrozen-1 (F3's 80a44547ef4 emission) | 6 of 6 as expected |
| (vi) | the D/Z/L/H negatives and R2F's form C negatives with the owner element | `g6`, every run | rejected first, then pass |
| (viii) | X7's positives P1-P6 and negatives N1-N3 | `g8` | reported or passing as required |
| (viii') | R2F's C1-C9 and N4-N6; the head's emission (F2's eight stale sites) must FAIL; R2F's planted P1/P2 must FAIL there only; field cross-check on a planted copy must MISS | `g8` | as R2F's run |
| (ix), (ix-E), (ix-C rows), (ix-C2), (ix-C3) | Y1's planted emissions and mutants; a row removed from the live map (C/D rows and C2); C3 plants: unlisted change, entry without change, backfill entry removed, the Rent/Clock `get` collision (three changelogs) | `t9`, every run | 24 of 24 as expected |
| (x) deposit decoder | four text plants (`--self-test`); F3's planted emission `W/f3/r2g/runs/pe1` (77809a1c...) must FAIL | `g10-pool`, every run | self-test pass; planted emission FAILs (checks 2) |
| (x-lib) library writes | Y2's negative control `rust/y2_neg`: iter_mut().rev() and Cell::set; each Lean result must differ from Rust | `g10l`, every run | 2 of 2 differ |
| (xi) borrow confinement | a copy of the 80a44547ef4 tree with `let _ = checkpoint.try_borrow_mut_data()?;` in the checkpoint handler (after pair_forest.rs:3523), emitted with this driver's runner and Pool config (job Y1-borrowplant-1) | `g11-pool`, every run (`--plant`) | exactly one extra site, mutable, in `process_pair_forest_checkpoint_with_runtime_v1`, nothing else changed |

## 5. Runs

### 5.1 Rehearsal-1 (superseded): the round 2h verifier and the round 2f final Pool

The run is `W/y1/final/runs/rehearsal-1`, job Y1-final-post-1: post phase, cap 6 GiB, exit 1, wall 31:13, cgroup peak
2.86 GB. It used the verifier of `r2h-f0b57a47776` and the Pool of `r2f-43f80fd9d67`, with the source tree
66997aaeea6. Maps were derived by hand (v2 minus the five round 2h rows; the classifier on the Pool's externals), and
the merged driver did not yet hold Y3's patches.

Results:
- Every gate passed except gate (iv-c) and the Pool's C3.
- **C3 Pool:** FAILed, as expected. The two new boundaries were not changelog rows yet.
- **Gate (iv-c):** a false FAIL. The assembled run had no `tree/`, and the gate read the missing feature file as
  "no features", so a site in the verifier runtime counted as compiled out. Gates (iv), (vii) and the shared comparison
  read the same files, so their passes in that run were not trustworthy.
- **The fix:** the post phase now makes `tree/` and refuses to run without it.

The record, with the derived maps, is in `y1-backfn/results/final-rehearsal-1/`. The derived maps later turned out to
equal the maps of record: trust rows row for row, and the Pool map byte for byte.

### 5.2 Rehearsal-2: F3's emission of 80a44547ef4

The run is `W/y1/final/runs/rehearsal-2`: copies of F3's `r2g-80a44547ef4` verifier and Pool, byte-identical, with
`tree/` made from Y1's tree of 80a44547ef4 (archive ad4702a7..., files 04d9645e..., equal to F3's tree).

It used the maps of record of research e0bc86d6672 and C3 `--section "Combined head 80a44547ef4"`. Job Y1-final-post-3:
post phase, cap 8 GiB, exit 0, wall 42:49, cgroup peak 2.87 GB, no memory event.

Every gate passed. The only non-zero step is the text form of gate (v) for the Pool, which is information only. Y1-final-post-2
stopped at once on a driver bug: the post-phase tree step ran before `st` was defined. It was fixed by moving the step.
The record is in `y1-backfn/results/final-rehearsal-2/`.

### 5.3 The pin's gate run: aspis-next 677d4b17d78c19f2841d8f564bea8f485e5591d4, fresh emission

The tree is `W/y1/final/src-677d4b17d78` (archive 58e33adf..., files eee04550..., 1877 files). The driver set is
`W/y1/final-bin-pin1`, a byte copy of `host-final`. The launcher is `y1-backfn/y1_final_run.sh`.

| attempt | phase | cap | exit | wall | peak RSS kB | cgroup peak B |
|---|---|---|---|---|---|---|
| Y1-final-pin-677d4b17d78-emit | tools, tree, Charon, Aeneas | 6 GiB | 0 | 15:35 | 2,707,108 | 2,941,157,376 |
| Y1-final-pin-677d4b17d78-native | zero-edit native Lean compile | 8 GiB | 0 | 3:14 | 3,450,600 | 2,324,365,312 |
| Y1-final-pin-677d4b17d78-post | gates and the rest | 8 GiB | 0 | 38:25 | 2,710,400 | 2,886,406,144 |
| Y1-final-pin-677d4b17d78-sbf | SBF builds | 6 GiB | 0 | 4:52 | 648,648 | 1,240,760,320 |

There were no memory events. Tools and library: every hash passes (`tools.tsv`). Native compile: 0 errors in all four
modules of both programs.

Gate lines (`results/final-pin-677d4b17d78/run/gates.txt`), all **pass**:
- (i) and (ii), both programs; (iii); (iii') both programs; (iv); (iv') both programs; (iv-c);
- (v), sequence form, both programs, with notes.txt: `g5 verifier: calls not path steps`, `g5 pool: calls not path
  steps`; (v-teeth) 12 of 12;
- (vi); (vii); (viii); (viii') with reasons; (viii') account-sensitive: 190 post-call reads, 0 moved-read uses, 0
  without a reason;
- (ix) both programs; (ix-C rows) both; (ix-E) both, 0 hits, no longer provisional (keeps confirmed by Y2); (ix-C2)
  both; (ix-C3) both, against research e0bc86d6672, section "Combined head 80a44547ef4"; (ix-teeth) 24 of 24;
- (x) deposit lane decoder with its self-test and the planted emission;
- (x-lib) library writes, verifier and Pool;
- (xi) borrow confinement: Pool (0 mutable outside, 42 shared and accessor sites, 1 to review, plant fires at the
  planted site only) and verifier (0 mutable outside, 3 sites, 2 to review);
- (driver) every expected gate line present.

SBF stack offsets, against the frozen build `W/x7/runs/frz-3d700effcabe/sbf`: verifier 34 of 34 the same, Pool 28 of
28 the same.

**Emission and ELF identity with F3's 80a44547ef4 run.** `results/final-pin-677d4b17d78/run/emission-and-elf.sha256`
has the full hashes:

| program | file | sha256 | equal to F3 |
|---|---|---|---|
| verifier | Funs.lean | 69cebbeb698b24f353ef9a9f956290acfc2068fec299fe6974529f959216e700 | yes |
| verifier | Types.lean | 01a16c0a7554791dd322aa1a33d9eb9e34571a208e8cfc824d672ea45a30cc8a | yes |
| verifier | FunsExternal / TypesExternal templates | 1a828d5d... / 851dc214... | yes |
| verifier | externals.tsv | e4c64b37... | yes |
| verifier | ELF aspis_r1_cost_probe_program.so (measurement build, ids 37hdATMk... and 9pWwAcBg...) | 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17 | yes |
| Pool | Funs.lean | 0d92e6ef3b00254724062ada63927527227fc765d6806ea036a90d9d715e1758 | yes |
| Pool | Types.lean | 74214e0475c449d5f0288a68be16c016ecbe93f4323d2cd326773380e5d4d20a | yes |
| Pool | templates | 8f60e8a1... / cc468c96... | yes |
| Pool | externals.tsv | ababce9f... | yes |
| Pool | ELF aspis_pool.so | 3c530d3445d779392b0871acbe47c4f0bb86cd7d44172122f29971ea4e2b28b0 | yes |

The LLBC files differ, and both differences are fully accounted for. Jobs Y1-llbc-cmp-1 and -2, with
`y1-backfn/y1_llbc_diffpaths.py`, compare the JSON:
- **Verifier:** only `options/dest_dir` and `options/dest_file`, Charon's recorded tree and output paths.
- **Pool:** those two, plus the embedded text of `programs/aspis-pool/src/lib.rs` (the cfg(test) module added) and the
  doc-comment attribute of `append_one_to_validated_with_empty_roots`, the one-line doc fix.

That is exactly 677d4b17d78's change, and it reaches neither the Lean nor the ELFs.

**Borrow confinement, for the lead (O-BORROW): reported, not decided.**
- **Mutable borrows:** the only ones are inside the boundary bodies, by source text: `write_account_data_v1`
  (account_write.rs:21), the verifier's `write_zero_data` (r1_pool_adapter.rs:1094) and `write_lamports` (1103).
- **CPI read boundaries:** the five take only `try_borrow_data` and `lamports`.
- **Pool shared sites:** 31 shared-guard sites, all LEAF READS. Their guards do not escape the enclosing function, and
  that function reaches no cross-program or boundary call. Among them is R2F's 2d range check,
  `pair_forest::account_data_len_v1` (pair_forest.rs:1413).
- **Pool accessors:** 11 accessor sites, a shared borrow taken and released inside the SDK call. 10 are leaf. One is
  listed TO REVIEW: `lamports()` in `processor::create_pair_forest_nullifier_marker_if_needed_v1` (processor.rs:1074),
  whose function reaches a cross-program call through a callee.
- **Verifier:** one shared guard (leaf) and two accessors TO REVIEW, `try_lamports` in `close_checkpoint`
  (r1_pool_adapter.rs:1049, 1051), before its write boundary calls.
- **Limit:** handler reachability follows direct calls only; the registry sites, reached through a trait method, show
  "-".

**Y2's library writes: the on-chain reading.** Y2's own line over every positive case FAILs, 46 of 48: c04 and c05,
`Vec::insert` at `index == len`, are refused by the library. This run's coverage shows that neither the verifier nor the
Pool reaches `alloc.vec.Vec.insert`. The wrapper's verdict uses Y2's lines for the two whole-crate emissions, the
negative control, the on-chain definitions (40 definition-case pairs, 0 not kept) and coverage. The lead should confirm
this reading.

## 6. Not done, limits

- Y3's cross-program calls as path steps of gate (v) are not in it; they come with Y3's later patch.
- The planted P1/P2 of gate (viii') and the borrow plant were made from 43f80fd9d67 and 80a44547ef4. Both compare with
  the run's own rows. A future head with different production code needs new plants.
- `W/x7/bin` is untouched. Installing this driver by rename is the lead's.
- **Bytecode written into the bin:** the driver's `export PYTHONDONTWRITEBYTECODE=1` has no effect on the
  `python3 -I` calls, because `-I` ignores `PYTHON*` variables. The pin run wrote nine `.pyc` files into
  `W/y1/final-bin-pin1/__pycache__`. They are not inputs. Apart from them and the three record files (README.md,
  CHANGES.tsv, DIFF-r2f-to-final.txt, rewritten after the run), `final-bin-pin1` is file for file identical to this
  directory (sha256 per file).

## 7. X7F round 2i consolidation (session zk-73, 15 November 2026)

Status: target not yet established

This is a tool record, not a proof. Candidate host directory `W/x7f/bin`, branch
`aspis/x7f-r2i-20261115`. The installed `W/x7/bin` and `W/r2i` were read only.
`X7F-base-r2i.diff` is the complete installed-to-lane diff, excluding Python
bytecode. `X7F-CHANGES.tsv` lists every candidate file changed from the installed
set, and all four trust-file exclusions. Existing material above is retained.

### CHANGES (each round change deliberately taken)

| Files | Round 2i change retained | X7F change |
|---|---|---|
| fv_emit_boundary_check.py | forms 5/6, named checker selector, form 6 in whole-module grammar | none |
| fv_emit_candidate.sh | separate emit/native/post scopes, caps 6/8/8, explicit post cap, SBF cap 4 | default root x7f; reclaim completed lane compiler target after phase loop unless KEEP_TARGET=1 |
| fv_emit_cfg_verifier.json | opaque set boundary and target-OS allowance | move set boundary from runtime_wrappers/runtime_boundary_functions to return_data_boundaries |
| fv_emit_cfg_pool.json | opaque combined boundary, target-OS allowance and new production runtime method | move combined boundary from cpi_read_boundaries/runtime_boundary_functions/cpi_runtime_methods to return_data_boundaries; derive method at the consumer |
| fv_emit_gate_grammar.sh | form 5/6 negatives before real boundaries, boundary text hashes | real named grammar checks read return_data_boundaries |
| fv_emit_job.sh | R2I-sites, CPI teeth, RAC teeth, RAC coverage steps | default root x7f; FV_TRUST_ROOT override (default bin/trust) for trust consumers |
| fv_emit_rac_reasons.py | form-6 call event, return payload fork, runtime trait dispatch | derive return-boundary method names from Pool return_data_boundaries |
| fv_emit_sbf.sh | lane output-root default | default root x7f |
| fv_emit_writeseq.py | register new combined CPI method, unchanged frozen sequences | derive new CPI method from Pool return_data_boundaries |
| r2i-negative-5.rs, r2i-negative-6.rs | wrong argument and changed-error grammar plants | unchanged |
| r2i_cpi_teeth.py | missing combined-CPI registration emission plant | unchanged |
| r2i_rac_before.py | old account-sensitive checker for missing-registration plant | unchanged |
| r2i_rac_seen.py | required actual combined-CPI inventory row, deleting it fires | unchanged |
| r2i_rac_teeth.py | writable owner/read-only/not-passed/key controls | unchanged |
| r2i_return_sites.py | deployed host/SBF SDK sites paired with emitted named calls, source/emission plants | require named boundary in new list |
| trust/ASPIS-*-r2i-*.tsv, trust/TRUST-MAPS.tsv, trust/ASPIS-TRUST-MAP-CHANGELOG.md | **excluded from bin** | lane copies kept separately in x7f/trust-rehearsal; installed trust retained byte for byte |

### Every new-list consumer

* `fv_emit_bodiless.py`: gate (i) exact Aspis bodiless inventory, union with existing allowed categories.
* `fv_emit_tables.py`: explicit return-data boundary classes, form 5 for verifier and form 6 for Pool.
* `fv_emit_gate_cpiroute.py`: gate (iv-c) boundary set and production runtime method registration; report wording unchanged.
* `fv_emit_writeseq.py`: gate (v) CPI_METHODS used by Engine (including the unchanged negative and other callers); Pool config supplies form 6.
* `fv_emit_gate_grammar.sh`: gate (vi) real form-5/form-6 named grammar checks.
* `fv_emit_gate_raw.sh`: gate (viii') text registration, adding Pool account_write entries only (verifier set is not a CPI).
* `fv_emit_rac_reasons.py`: gate (viii') account-sensitive event/result/trait dispatch, deriving form-6 names; its missing-registration reference `r2i_rac_before.py` intentionally stays old.
* `fv_emit_gate_borrow.py`: both boundary-body inventory loops; Pool account_write entries only, preserving the verifier's previous inventory.
* `fv_emit_gate_targetos.py`: gate (vii) runtime allowance, using leaf names.
* `r2i_return_sites.py`: R2I-sites verifies list membership as well as opaque registration.

The unchanged explicit plant targets (`r2i_cpi_teeth.py`, `r2i_rac_teeth.py`,
`r2i_rac_seen.py`, grammar negatives) still name the function under test. These
are specific adversarial controls, not category registration. `opaque` retains
both Rust names to preserve extraction. `runtime_boundary_functions` retains
its other entries; gate (ix)'s boundary exemptions remain write_boundaries only.

### Rehearsal construction and trust substitution

`x7f_setup.sh` copies src-cand1 support, replaces crates/programs/tools and the
two Cargo files from `git archive f75314f33946a170d44430cc4575102a6a034b53`, and
records the archive/tree hashes. This is the `fv_frz_tree.sh` recipe, with all
writes and temporary inputs inside x7f. Both compiler targets belong to this
new tree/run. `bin/trust` is copied from the installed driver without changes.
The full R2I trust directory is separately copied to `x7f/trust-rehearsal`.
The launcher receives `FV_TRUST_ROOT=$W/x7f/trust-rehearsal`; the job reads
TRUST-MAPS.tsv there, resolves maps/previous maps/changelog there for C-row,
C2/C3 and the Y1 teeth. No trust file is installed or reclassified.

Launch (nohup, own ssh call):

```
FV_TRUST_ROOT=$W/x7f/trust-rehearsal FV_ATTEMPT_PREFIX=X7F FV_X7_ROOT=$W/x7f \
  bash $W/x7f/bin/fv_emit_candidate.sh x7f/src-f75314f3394 f75314f3394 --no-sbf
```

Each phase goes through fv_slot.sh with a fresh X7F attempt name and timeout
10800. One local Bash waiter polls at 60-second intervals with one ssh per poll.
The new-list plants run first against R2I's existing raw Lean: one config per
program with an empty return_data_boundaries list. Each must exit 1 at gate (i),
then the unmodified candidate config must exit 0. Exact failures:

```
gate (i) bodiless Aspis declarations: FAIL unexpected: set_return_data_v1
gate (i) bodiless Aspis declarations: FAIL unexpected: account_write.invoke_for_return_data_v1
```

`x7f_compare.py` compares the eight raw Lean files byte for byte, requires each
externals table to differ only in the one expected class cell, and saves every
differing line of every recursive text gate report. Literal root substitutions
are reported separately; raw evidence is never rewritten. Absolute paths in the
original reports make literal report identity a distinct check from identity
of gate decisions. Final results and receipts follow below.

The source archive SHA-256 is
`b449a9830cea9fd566c823d399b554ede8806e29cd70e71ccd61bbb6f66b394f`.
The exact new-list names are `set_return_data_v1` (verifier) and
`account_write.invoke_for_return_data_v1` (Pool). Existing category lists no
longer duplicate either function. The two output labels are exactly
`return-data boundary (form 5)` and `return-data boundary (form 6)`.

### Final rehearsal result and exact comparison limits

Status: target not yet established

Fresh run: `W/x7f/runs/f75314f3394`, outer exit **0**. All 41 pass verdicts in
its 45-line gates.txt pass. The archive hash above and files hash
`c7eed95eb5a9551851905db7f7fc4a3f833963a5ee4c063c2308f75a88e00513`
pin the fresh tree. Both programs' four raw Lean files are byte-identical to
R2I's final run: [eight full hashes](X7F-results/comparison/lean-hashes.tsv).
The LLBC JSON differs only at `translated/options/dest_dir` and `dest_file`
for each program: [all four JSON differences](X7F-results/comparison/llbc-differences.tsv).

**Literal gates.txt/report identity was not obtained.** gates.txt has four
changed lines, solely the absolute LLBC paths in gates (iii') and (iv'), two
programs each. It is line-for-line identical after substituting the literal
run root. No emitted file or raw report was rewritten to conceal this.

Every differing report line, including nested library tests, is retained in
[all-differing-lines.diff](X7F-results/comparison/all-differing-lines.diff):
128 differing report/log files, 1,044 added/removed lines. This includes
absolute paths, fresh LLBC/analyzer/emissions-input hashes, elapsed/RSS
measurements in native receipts and step tables, and library-table diagnostic
strings truncated after a relocated object path (the differing root lengths
leave different amounts of the path before truncation). Thus literal report
identity except labels, as requested, is also **false**. These are explicit
comparison exceptions, not new gate exceptions or edited gate reports.

The comparison inventories 283 non-cache report files on each side, with equal
inventories. It checks all gate reports after literal root replacement and
replacement of the exact paired input hashes listed in
[provenance-hashes.tsv](X7F-results/comparison/provenance-hashes.tsv). For nested
library telemetry only, it additionally compares native module exit/error
counts without elapsed/RSS fields, step names/exits without elapsed/RSS, and
all library-case columns with only the truncated NOT EVALUATED object-path
text replaced by its diagnostic category. No verdict, error count, case
classification, expected value, evaluated value, or coverage count is dropped.
[The remaining differences](X7F-results/comparison/after-outcome-comparison.diff)
are exactly two one-line table summaries reflecting the new classes:

* Verifier: `runtime wrapper function 1` becomes `return-data boundary (form 5) function 1`.
* Pool: `CPI read boundary function 6` becomes `CPI read boundary function 5` plus `return-data boundary (form 6) function 1`.

Externally visible row changes are **only class column 4**:
[verifier line 39](X7F-results/comparison/externals-verifier.diff),
[Pool line 65](X7F-results/comparison/externals-pool.diff). Every other column
and every other externals.tsv row is identical. The new labels are exactly the
form-5/form-6 strings specified above.

All plant and teeth outcomes are unchanged, including all nested library
steps/cases: write-order 12/12; Y1 24/24; R2I-sites, CPI teeth, RAC teeth and
RAC coverage pass; forms 5/6 negatives reject before the real grammar passes;
190 post-call reads, 0 moved-read uses, 0 without a reason. The historical
information-only Pool text write-order diagnostic still exits 1. The new-list
plants additionally reject omission of each boundary at gate (i), then pass
with the full list; [configs and full output](X7F-results/list-plants/).

The first comparison scan (X7F-finalize-1) correctly stopped on a too-broad
file inventory containing Cargo fingerprints and native timing records.
X7F-finalize-2 stopped on an unpaired emissions.tsv hash: the comparator had
paired the output catalog, while the input ledger hashes `x-lib/src/emissions.tsv`.
The final comparator pairs and checks both catalogs after literal relocation,
then checks their exact hashes. Neither correction changed or reran any gate.
Both failed comparisons and their complete differing lines are retained in
`X7F-results/comparison-first/` and `comparison-second/`. X7F-finalize-3 passes.

### Manifest, attempts, cleanup and handoff

Status: target not yet established

Candidate: `/home/dombarker/project-offloads/future-version-20261111/x7f/bin`.
The [SHA-256 manifest of all 197 files](X7F-results/comparison/bin.sha256) has SHA-256
`7cdb021b5ef39fd49956ed9607e70578d7aee62a7269dc947d81f8377a88f70c`.
Installed trust comparison is empty; rehearsal trust has its own full hash
manifest. `r2i-to-candidate.diff`, installed/R2I/candidate input hash ledgers,
and the original base-to-R2I diff account for the complete candidate.

| attempt (all X7F-) | exit | wall | peak RSS KiB |
|---|---:|---:|---:|
| inspect-1 | 0 | 0:00.03 | 3,344 |
| setup-1 | 0 | 0:00.97 | 24,536 |
| f75314f3394-emit-1 | 0 | 8:22.98 | 2,809,028 |
| f75314f3394-native-1 | 0 | 1:44.70 | 3,381,380 |
| f75314f3394-post-1 | 0 | 37:30.54 | 2,716,948 |
| lean-identity-1 | 0 | 0:00.04 | 19,580 |
| progress-review-1 | 0 | 0:00.00 | 3,344 |
| progress-review-2 | 1 | 0:00.00 | 3,344 |
| finalize-1 | 1 | 0:00.65 | 79,624 |
| finalize-2 | 1 | 0:00.93 | 79,756 |
| finalize-3 | 0 | 0:08.85 | 971,580 |

Every argv, outer exit, time log, cap, scope and memory receipt is in
[X7F-results/receipt-record/](X7F-results/receipt-record/); the full summary
with cgroup peaks is [attempts.tsv](X7F-results/comparison/attempts.tsv).
`progress-review-2`'s nonzero exit is a read of the live receipt's not-yet-written
memory_events file, not a gate failure. Completed build scopes have zero OOM
and max events and no swaps. Emit used 6 GiB, native/post 8 GiB, scans 2 GiB.

The main Cargo target was removed after the completed driver run. The final
scan also removed the lane's planted Cargo target and Python bytecode, with
[cache paths recorded](X7F-results/comparison/compiler-caches-removed.txt).
Native output objects, raw emissions, reports, source tree and receipts remain.

No Rust/program changes, proof work, SBF rebuild, deployment, transaction,
official trust-map edit, key generation/destruction/refund, installed-driver
change, or lead-branch merge was performed. Installation by rename is the
lead's. Literal report identity remains the comparison limitation described
above. Boundary effect contracts and the existing borrow review obligations
remain retained, not discharged.
