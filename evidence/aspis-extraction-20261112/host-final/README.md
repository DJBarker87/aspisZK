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
