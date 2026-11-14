# Aspis X7 clean-emission driver and type-based silent-write-loss gates on aspis-next 0e08c52c3ca (task sc-x7gates)

Status: a tool record. Nothing here is a proof. A translated, elaborated function is not a verified function, and a
passing gate is not a proof of the property it checks. Target not yet established.

Worker of Stream C, lane of zk-73. Host `W` = `~/project-offloads/future-version-20261111`, own directory `W/sc-x7gates`.

## What was run, and which commit

- The brief named 4e8dec876c7. zk-73 then replaced it with the current head 0e08c52c3ca (its ELFs are byte-identical to
  4e8dec876c7's, zk-73's NX7 builds). The 4e8dec876c7 run was cancelled before it started (its receipts do not exist) and
  4e8dec876c7 was not emitted. Everything below is 0e08c52c3ca.
- `git diff --stat 4e8dec876c7 0e08c52c3ca`: only `crates/aspis-r1-cost-probe/Cargo.toml` (two `[[example]]`
  `required-features` lines gain `"trace"`) and `tools/r1-cost-probe/Cargo.toml`. This is under `crates/`, so the brief's
  condition ("if something did, also run on 0e08c52c3ca") applies, and 0e08c52c3ca is the commit run. Nothing under
  `programs/` changed. `--lib` builds do not compile examples.
- Is the 0e08c52c3ca emission identical to 4e8dec876c7's? Not measured directly (4e8dec876c7 was not emitted). Measured
  instead: the Aeneas raw output (`Funs.lean`, `Types.lean`, `FunsExternal_Template.lean`, `TypesExternal_Template.lean`,
  per program, four files each) of 0e08c52c3ca is byte-identical, hash for hash, to that of 4dceeaab48e in
  `W/x7/runs/4dceeaab48e/<program>/result.json` for both programs. 4dceeaab48e..0e08c52c3ca touches `trace.rs` (the 4e8dec876c7
  change, `prover` to `trace` feature) and the Cargo.toml above; neither changes the Lean at the `aspis` feature set. The LLBC
  hashes differ (verifier f678d868... against 803648b5..., Pool e9cfa558... against d9deb525...), so the LLBC is not
  identical to 4dceeaab48e's. Anything about 4e8dec876c7 itself rests on the source diff plus this, not on a run.
- Trees: `git archive 0e08c52c3ca crates programs tools Cargo.toml Cargo.lock | W/fv_frz_tree.sh sc-x7gates/src-0e08c52c3ca 0e08c52c3ca`.
  Archive sha256 9effe4ee9c00f202a118a05e96474d276863b3fca6c0e557e25295d00a1538c0, files sha256
  a21a1d50bf5adcba9b1132b995b4c134c05cab89512169b3a8584e2baa02ef49, 1874 files.

## Deviation from "driver unchanged"

The driver's output directories are hard-coded to `W/x7/...`, a directory this task may not write. A copy of `W/x7/bin` is in
`W/sc-x7gates/x7/bin`, with one change: the text `$W/x7/` became `$W/sc-x7gates/x7/` on four lines (the output, target and
reference paths in `fv_emit_candidate.sh`, `fv_emit_job.sh`, `fv_emit_sbf.sh`; diff in `teeth/misc.txt`). Logic, flags, gates and
configs are as in X7's. The reference run `frz-3d700effcabe` is a symlink to X7's directory, read only. The driver ran in two
calls, `--no-sbf` then `--sbf-only --ref frz-3d700effcabe`, each under `flock W/sc-slot.lock` (scripts in `scripts/`), with a
memory wait before each (sum of MemoryMax over running user scopes plus 8 GiB at most 48 GiB; the logged sums at launch were
31 GiB and below) and a free-disk check of at least 45 GiB (free was 46 GiB, 49 GiB and 53 GiB at the three launches; it fell to 43 GiB
for a few minutes during the emission scope because of other jobs on the host, and no build was started below 45 GiB).
Cargo `--jobs 4`, never online.

## Driver run results (0e08c52c3ca)

| Scope | Exit | Wall | Peak RSS | cgroup peak | memory events |
|---|---|---|---|---|---|
| `X7-0e08c52c3ca-emit` (`MemoryHigh 6G`, `MemoryMax 8G`, `MemorySwapMax=0`) | 1 | 22:28.87 | 3,368,836 kB | 3,031,912,448 B | all 0, swap 0 |
| `X7-0e08c52c3ca-sbf` | 0 | 3:57.34 | 650,104 kB | 1,220,771,840 B | all 0 |

The emit scope exits 1 only because gate (v) of the Pool prints FAIL (`! grep -q ': FAIL'` at the end of `fv_emit_job.sh`); every
step has exit 0 except `g5-pool` (the same gate). Steps and per-step wall and RSS: `0e08c52c3ca/steps.tsv`.

| | verifier program | Pool |
|---|---|---|
| Charon | exit 0, 2:01.27, peak 728,600 kB, LLBC f678d86801dcdb4e92d4ac06e2c674087447312f2b70ccb920e3ce40c58b81f5, 1316 functions, Cargo.lock unchanged | exit 0, 1:46.30, 712,464 kB, LLBC e9cfa558520a7f4dabfa040ef0375280c0a2925b2670c4b02511b7044453eb18, 975 functions |
| Aeneas `-abort-on-error` | exit 0, 6:03.47, 2,485,060 kB, 0 `[Error]` | exit 0, 4:33.96, 2,413,452 kB, 0 `[Error]` |
| native compile of the raw output, zero edits | exit 0 (2:54.02, 3,368,836 kB), `native-errors.tsv` has no error row | exit 0 (1:11.39, 2,110,024 kB), no error row |
| bodiless Aspis declarations | `r1_pool_adapter.write_zero_data`, `write_lamports` (the expected two) | `account_write.write_account_data_v1`, `processor.runtime_stack_height_v1` (the expected two) |
| against the worker's own emission | identical to X1b run G in 1635 declarations | differs from X2c run c9 in `decode_digest_canonical`, `initialize_writes_fit_v1` (candidate only), `process_pair_forest_checkpoint_with_runtime_v1`, `root_page_write_fits_v1` (candidate only), as for 4dceeaab48e (`pool/compare-reference.tsv`) |

SBF builds (`sbf/*/so.sha256`): verifier ELF 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, Pool ELF
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a. They equal the 4dceeaab48e builds and zk-73's NX7 builds
(`W/out/nx7-meas/artifacts/aspis_r1_cost_probe_program.so`, `W/out/PL-nx7/artifacts/aspis_pool.so`); the d78cbfaa403 Pool ELF
differs (009bffb5...). Stack comparison against the frozen tree (`stack-compare.tsv`): 62 rows, all `same`. Tools: Charon
57aa2359..., Aeneas 230ee9f0..., both pinned hashes checked (`tools.tsv`, all pass). Toolchain nightly-2026-09-17; SBF platform-tools v1.52,
cargo-build-sbf 3.1.13.

## Gate table per commit

All three rows are for the same gate scripts (X7's, unchanged). d78cbfaa403 and 4dceeaab48e are reused from X7's runs on the host
(not rerun): `W/x7/runs/d78cbfaa403/gates/` (post5) and `W/x7/runs/4dceeaab48e/gates/` (post1), files `iii-t-types-both.txt`,
`iv-t-types-both.txt`, `gates.txt`. For 0e08c52c3ca the files are `0e08c52c3ca/gates/` here.

| Gate | d78cbfaa403 | 4dceeaab48e | 0e08c52c3ca (this task) |
|---|---|---|---|
| (i) bodiless | pass, both | pass, both | pass, both |
| (ii) completeness | pass, both | pass, both | pass, both (0 FAILURE rows) |
| (iii) reversed mutable iterator, name scan | pass | pass | pass |
| (iii') Rev over a mutable iterator, by type | pass, verifier and Pool (0 failing, 0 information) | pass, verifier and Pool (0, 0) | pass, verifier and Pool (0 failing, 0 information rows) |
| (iv) write route, name scan | pass | pass | pass |
| (iv') core::cell, ptr, account mutation calls, by type | pass, verifier and Pool (0 failing, 0 information) | pass, verifier and Pool (0, 0) | pass, verifier and Pool (0 failing, 0 information rows); boundaries excluded by name: verifier `write_zero_data`, `write_lamports`; Pool `write_account_data_v1` |
| (v) read before write and write order | verifier pass, Pool pass | verifier pass, Pool FAIL | verifier pass, Pool FAIL |
| (vi) boundary grammar | pass | pass | pass |
| (vii) target_os | pass | pass | pass |
| (viii) read after write | pass | pass | pass |

(iii') and (iv') were not run on 4e8dec876c7 (see above). The d78cbfaa403 and 4dceeaab48e rows are as printed in the host
`gates.txt` files; they were read, not rerun.

## Gate (v) of the Pool on 0e08c52c3ca

FAIL, and `v-writeorder-pool.txt` is byte-identical to the 4dceeaab48e output. The check compares the argument text of each
boundary call, per function, against X2c's run c9 emission (the reference). Differences listed:
`process_pair_forest_checkpoint_with_runtime_v1` (the checkpoint write, call text differs), `write_deposit_accounts_v1` and
`write_terminal_accounts_v1` (locals renamed, call text differs), `write_root_page_v1` (absent in the reference),
`write_terminal_page_v1` (in the reference, gone from the emission); `write_initialize_accounts_v1` has the same sequence. The
read-before-write part has only the two flags X2c examined. This is zk-73's item; the gate was not changed or loosened, no
reference was substituted, and the write order of 0e08c52c3ca against the frozen handlers is not checked by this gate.

## Teeth check of (iii') and (iv')

zk-72's five shapes: `evidence/pv-aspis-rev2b-20261112/REVIEW.md` section G, crate `control2/src/lib.rs` on the unpushed local branch
`codex/pv-aspis-rev2b-20261112`, as cited by ASPIS-PIN-RULES.md section 3 (cf9a4bc20e1). Its shapes 2 and 3 (`next_back`,
`rchunks_mut`) keep the write and are scan blind spots only; they are not among the five (X7 plant ids i3 and i4 are those two, and
they are listed as INFORMATION by (iii'), which is the intended outcome; i3 and i4 are not one of the five, so there is no finding
from them).

Mapping onto X7's plant table (`0e08c52c3ca/gates/plant-table.txt`, identical sha256 a987778c... to X7's table at both older commits):

| zk-72 shape | control2 function | X7 plant id | X7 table (crate, dependency, control2 forms) |
|---|---|---|---|
| 1 `(&mut *a).into_iter().rev()` | `w_rev_into_iter` | i2_into_iter_rev | (iii') fires in all three forms |
| 2 `.rev()` on an `IterMut` from a helper | `w_rev_from_helper` | i5_helper_rev | (iii') fires in all three forms |
| 3 `iter_mut` and `rev` split over two functions | `w_rev_split_two_helpers`, `helper_rev` | i6_split | (iii') fires in crate and dependency form; in control2 it fires at `helper_rev` and the wrapper row `w_rev_split_two_helpers` shows `-` in the table |
| 4 `RefCell::replace` | `c_refcell_replace` | s2_refcell_replace | (iv') fires in all three forms |
| 5 `Cell::set` | `c_cell_set` | s6_cell_set | (iv') fires in all three forms |

All five are covered by the table, so by the brief's rule none had to be planted. The table's plants are in a standalone crate
(`x7_plant`, prefix `x7_plant`) and in control2 (`aspis_rev2b_ctl2`), not in a program, and the scan prefix of the real gates is
`aspis_`. To test the gates as they are run on the program, one combined plant was made anyway: a copy of the 0e08c52c3ca tree
(`W/sc-x7gates/src-plant`) with a new module `programs/r1-cost-probe/src/plant.rs` holding zk-72's five bodies verbatim (copy of
the control2 code; `teeth/src-plant/.../plant.rs`) and a call `plant::all();` at the start of both definitions of
`process_r1_cost_probe_instruction` (3 lines changed in `lib.rs`, diff in `teeth/misc.txt`). Charon was run on it with the
verifier command of the real run (`teeth/plant/charon_command.json`: same flags, features `aspis`, overflow checks off, deployment ids),
exit 0, 1:53.52 Charon, scope `SCX7-plant-1` 2:21.13, peak RSS 726,572 kB, cgroup peak 1,329,729,536 B, no memory event. No Aeneas
run (the gates read the LLBC). Then the two gate scripts, unchanged, with the real prefix `aspis_` and the verifier's boundary names.
LLBC sha256 b33d552bdd1651b075fad5e24868af5207062723fc875cea306c7d3d46967b7b (31 MB, kept on the host at `W/sc-x7gates/plant/out.llbc`).

| Shape | Gate | Result on the planted program copy |
|---|---|---|
| 1 | (iii') | FAIL at `plant::w_rev_into_iter` (Rev over `IterMut` with `&mut`; the `rev` and `Rev::next` calls) |
| 2 | (iii') | FAIL at `plant::w_rev_from_helper` (Rev over `IterMut` with `&mut`; `rev` and `Rev::next` calls) |
| 3 | (iii') | FAIL at `plant::helper_rev` (generic over a mutable iterator) AND at the caller `plant::w_rev_split_two_helpers` (call of `helper_rev` instantiating the Rev-wrapped parameter with a mutable iterator) |
| 4 | (iv') | FAIL at `plant::c_refcell_replace` (`core::cell` replace on `RefCell`) |
| 5 | (iv') | FAIL at `plant::c_cell_set` (`core::cell` set on `Cell`) |

(iii') gives 12 failing rows, (iv') 2, nothing else fires; on the unplanted 0e08c52c3ca LLBC both give 0 failing. Outputs:
`teeth/plant/iii-t.txt`, `teeth/plant/iv-t.txt`. Finding: none of the five fails to fire in the program copy. The only
observation on the table: in control2's table row the wrapper `w_rev_split_two_helpers` shows no firing, because there the gate
fires at the helper; on the program copy it also fires at the caller. The generic-helper case was planted with an
`Item = &mut` clause as in control2; the other branch of (iii') (an unconstrained `I` wrapped in `Rev`, X7's i6) was exercised only in
X7's standalone crate, not in the program copy.

Not tested here: shapes beyond the five (the other `core::cell` and `core::ptr` forms are in X7's table, s1 to s13, not retested),
the Pool program (the gates are program independent, but no plant was emitted in the Pool), and the other callers of
the old LLBC reader (`fv_x1b_llbc.py`, the open item in X7's record).

## Not run

- Gates (iii') and (iv') on 4e8dec876c7, and a driver run on it (replaced by 0e08c52c3ca by zk-73's message).
- No rerun of d78cbfaa403 or 4dceeaab48e; their gate results are cited.
- Proof, extraction of Lean beyond Aeneas and the native compile, devnet fidelity run (section 3 of ASPIS-PIN-RULES.md): none.
- X7's open items 3 and 5 (copy of old run outputs; context-aware reader recheck) were not part of this task.

## Cleanup

Own cargo targets under `W/sc-x7gates/x7/target` deleted (4 kB left). Source trees `src-0e08c52c3ca`, `src-plant` (255 MB each),
the run directory `x7/runs/0e08c52c3ca` (emitted Lean, LLBCs, SBF ELFs) and `plant/` stay on the host. Large logs
(`x7/runs/0e08c52c3ca/steps/*.log`) stay on the host.

Target not yet established.
