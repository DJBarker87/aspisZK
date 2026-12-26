# RELEASE1: coherent replay of the V2 proof stack from empty object directories

Target on [V2-PIN-5](V2-PIN-5.md): overall security above 128 bits without grinding, verification and settlement in one transaction. This record concerns the Lean replay only. It adds no axiom, edits no proof and changes no on-chain code. The AUDITFIX record ([AUDITFIX](AUDITFIX.md), fix 14) left the coherent replay open; the run below closes that item for the Lean closure named here, and for nothing else. The open items of [AUDITFIX](AUDITFIX.md) sections 5 and 6 (runtime links as hypotheses, no result-dependent satisfier, no transfer-shape completeness instance, campaign-level statements) are unchanged.

## 1. What was replayed

Source revision `bb296c9dbc4277b912c01a1fdfa7b8b360e057e2` (branch `v2-128-release1`, the merge of archive `128-bit` at the AUDITFIX merge `7b17935839f` with the replay scripts of `release1/`). A later commit adds only this file and `release1/results/`. The checkout on BUILD_HOST was a `git clone` of that revision with a clean working tree; the replay scripts check this before starting. `release1/results/source-revision.txt` records the revision.

The closure is the UNIFY10 cone (`clientproof10/check.sh`: the pinned externals, the balanced B12 hierarchy, the verifier refinement, `compose`, `compose5`, `compose6`, `couple12`, `funds11`, `funds12`, `join10`, `arith10`, the client chain `proof2` to `proof10`, `link10`, `complete10`), the completeness chain `complete/*` including `WalletCaller` and `WalletJoint` (package `fix11`), and the audit modules `AuditUnify10`, `AuditFresh10`, `AuditClientTen` and `AuditComplete11`. The PIN-5 base package, which earlier replays read from a cache, was also compiled again: all 1,209 modules of `port5b/compiled.sha256` were staged from the repository and the raw translations and compiled into a fresh `lib`.

Command, on BUILD_HOST (all variables name read-only inputs except `WORK`, which must be empty):

```
REPO=<clean clone> RAW=<raw translations: AspisV2, AspisV2Prover, AspisV2Pool> WORK=<new empty directory> \
BCHLINK_LIB=<pinned BCHLink lib> AENEAS_LEAN=<pinned Aeneas Lean backend> LEAN_BIN_DIR=<Lean 4.36.0-rc2 bin> \
bash "$REPO/docs/v2-128/release1/replay.sh"
```

`release1/manifest.tsv` lists the steps: environment check, the two pin checkers, staging and compilation of the PIN-5 base, staging of the main tree, the verifier sources and the COUPLING15 sources, the UNIFY10 preflight, the UNIFY10 build with its audits, the completeness chain with `AuditComplete11`, and the collection of results. Every module is compiled by `lean -j1 -M7000 -DElab.async=false` in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`. At most two modules ran at once (`CONE_WORKERS=2`), so at most 16 GB was reserved. Search paths contained only the package's own and the earlier fresh object directories, the pinned BCHLink library and the pinned Aeneas/Mathlib build. No older object directory, `fix11.work` or any earlier replay directory was on any search path.

Read, not rebuilt: the Lean toolchain (4.36.0-rc2, `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`); the Aeneas Lean backend (`0d21a9ec7bbbb110110cacc14464a47fd71c8705`) with Mathlib and its packages; the BCHLink library (315 modules, ArkLib and CompPoly); the three raw Aeneas translations, checked against `pin5/pin5-lean.sha256` (all twelve files). `release1/results/dependencies.tsv` records the module counts and a digest of the BCHLink module list. The BCHLink library is compiled with its own options and is shared with earlier pins; it was not replayed here.

## 2. Result (measured)

All steps exited 0; no module failed; no log contains `sorryAx`, `declaration uses 'sorry'`, `Lean.ofReduceBool`, `Lean.trustCompiler` or an error.

| Package | Modules | Sum of wall (s) | Peak RSS (KiB) | Swaps |
|---|---:|---:|---:|---:|
| `pin5_base` | 1,209 | 4,457 | 6,336,364 | 0 |
| `pin5_below10` | 476 | 1,581 | 5,801,984 | 0 |
| `bal10` | 102 | 480 | 6,338,252 | 0 |
| `pin5_above10` | 9 | 78 | 5,786,220 | 0 |
| `vref10` | 253 | 906 | 6,424,196 | 0 |
| `main_cone10` | 274 | 3,527 | 7,195,236 | 0 |
| `join10` | 64 | 135 | 4,755,520 | 0 |
| `arith10` | 118 | 764 | 6,825,124 | 0 |
| `ext10`, `client`, `main_clean10` | 8, 4, 2 | 103, 50, 3 | 4,332,704 at most | 0 |
| `local`, `proof`, `proof3`, `proof4`, `proof5` | 20, 36, 27, 39, 31 | 29, 100, 75, 80, 82 | 5,185,820 at most | 0 |
| `proof6`, `proof8`, `proof9`, `proof10` | 42, 12, 6, 8 | 165, 46, 23, 136 | 6,262,772 at most | 0 |
| `link10`, `complete10`, `audit10` | 1, 2, 2 | 9, 9, 4 | 5,671,788 at most | 0 |
| `fix11` (complete chain) | 36 | 288 | 5,784,008 | 0 |
| **Total** | **2,781** | **13,129** | **7,195,236** | **0** |

The sum of per-module wall time is 3.65 hours. Elapsed wall time of the steps (`release1/results/steps.tsv`): PIN-5 base 2,404 s, UNIFY10 build with its audits 5,299 s, completeness chain 290 s; the whole run from 02:43 to 04:57 UTC on 24 December 2026. The slowest modules are `compose6.PWrite` (533 s) and `iff.Pin5AlgebraData` (158 s) in `main_cone10`, and `Priv.P14.Measure` (172 s) in the base. The largest peak RSS is 7.2 GB (`CommitC1C2Refine`), below the 8 GB cap. The per-module receipt (exit, wall, peak RSS, swaps, SHA-256 of the source) is `release1/results/runs-release1.tsv`; the per-package totals are `release1/results/totals.tsv`.
The `fix11` package has 36 modules because the 38 files of `complete/` include `RetryBound` and `FreshComplete`, which `clientproof10/check.sh` compiles in `complete10`. The FIX11 record compiled `FreshComplete` a second time inside `fix11`.

## 3. Axioms (measured)

The audit modules print `#print axioms` for 160 distinct declarations (124 from `audit10`, 27 from `AuditUnify10` and `AuditFresh10`, 20 from `AuditComplete11`; some names occur in more than one table). Tables: `release1/results/axioms-audit10.tsv`, `axioms-unify10.tsv`, `axioms-audit11.tsv`. The reference is `auditfix/axioms.tsv`.

* All 45 declarations of `auditfix/axioms.tsv` were reproduced with identical axiom sets.
* The union of the axioms over all 160 audited declarations has 89 names (`release1/results/axioms-union.tsv`): `propext`, `Classical.choice`, `Quot.sound`, and 86 opaque Aeneas external declarations of the translations (for example `alloc.vec.Vec.try_reserve_exact`, `alloc.collections.TryReserveError`, `account_write.*`, `solana_account_info.*`). The union over the 45 reference rows is the same 89 names.
* Names per headline equal the documented UNIFY10 counts: 74 for `Funds11.v2_theoremA5_pin5`, `v2_theoremB6_pin5` and the four `Funds12` headlines and for `SpendLinked10.link_record`; 88 for `Compose.v2_composed_security_pin5`; 89 for the real-wallet, serial-spend and linked-spend theorems; 26 for the two privacy theorems; 19 for `discrepancy_eq_zero` and `fresh_driver_noPublication_bound`. The AUDITFIX headlines have 3 (`Poseidon2OptionB3Game.bound`, `seqPoseidon2Break24_mass_le_game`) and 7 (`Experiment.collision_le`) names. The 20 completeness declarations use at most the 19-name fresh-driver set.
* None of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` occurs in any table. The `AuditComplete11` table is byte-identical to `complete/axioms-audit11.tsv`.

The 86 external names are the opaque functions of the Aeneas translations (Solana account, clock, program-address and borrow functions, `Vec`, `Rc`, `RefCell` and similar). They are the translation's trust boundary, as in [UNIFY10](UNIFY10.md); this replay neither adds nor removes any.

## 4. Pin checks (measured)

`pin_check5.sh` passed 38 of 38 on the development machine at the merged head; on BUILD_HOST it passed 41 of 41, the three extra checks being the Aeneas `.olean` digest and the Aeneas and Mathlib commits. `pin_check15.sh` passed 11 of 11 on BUILD_HOST (it includes the new check 11, the closure-source check of the emitted client translation) and on the development machine. Both ran in the step `pins`, before any compilation, on the clean clone.

## 5. Records that no longer match, and what was done

The committed records `clientproof10/runs.tsv`, `clientproof10/axioms.tsv`, `unify10/runs.tsv` and `unify10/axioms.tsv` were produced before AUDITFIX. `clientproof10/check.sh` compares the staged sources with `clientproof10/runs.tsv` and the audit output with the two axiom tables, and stops on a difference. After AUDITFIX eight staged sources differ from the recorded digests (`compose/Security`, `compose/Compose`, `compose/NonVacuity`, `RealWalletCoupling9`, `RealWalletCoupling10`, `Satisfier10`, `SatisfierSpend10`, `AuditClientTen`; `release1/results/stale-source-hashes.txt`), and the tables lack the new headlines. The replay therefore ran `check.sh` with its own `UNIFY_UPDATE=1`, which rewrites the four records in the work checkout, and the comparison with `auditfix/axioms.tsv` above replaces the comparison with the stale tables. The four committed records were not overwritten here; the regenerated tables are in `release1/results/`. The 115 declarations of `audit10` that are not in `auditfix/axioms.tsv` differ from the committed `clientproof10/axioms.tsv` only by the rows added by AUDITFIX.

## 6. Failures and repairs (all packaging)

1. First attempt, on the head before the AUDITFIX merge. The PIN-5 base package stage wrote every repository module into `pin5_base/src` (the `--compiled-only` flag of `port5b/stage.py` limits the tar and the digest list, not the staged tree: 1,823 files). The cone then took `funds11.RuntimeLinks` from the base sources, and `pin5_below10` failed because `f10.Joint` was not yet built there. Cause: staging, not a proof. Repair: the base stage step now removes every source outside `port5b/compiled.sha256`, leaving 1,209. The 41-minute base build of that attempt was compiled correctly (1,209 of 1,209) and was discarded with the failed attempt.
2. Second attempt, on the merged head (this record): every step passed. The collection script then stopped with a `NameError` in the final summary line after it had written `failures.txt` (empty), the runs table and the axioms union. The script was corrected (one variable name) and rerun on the unchanged results without any build; the committed `release1/collect.py` is the corrected one.

No module failed as a proof, and no proof was edited.

## 7. What this does and does not establish

Established (measured, one run): the Lean closure above compiles from the committed sources into empty object directories with the pinned toolchain, with no module reading an older object directory, within the memory caps and without swap; the audited declarations use no axiom beyond the 89 listed, and reproduce `auditfix/axioms.tsv`.

The statements audited are those of [AUDITFIX](AUDITFIX.md); the replay does not change which premises they take. The BCHLink library, the Aeneas/Mathlib build and the raw translations are inputs that were checked by digest or recorded, not rebuilt. The Rust-to-Lean translations are pinned artefacts and were not re-emitted. The run is one replay of one revision; it does not cover the Rust, SBF or LiteSVM suites, which are outside the Lean closure.

## 8. Reproduction notes

`release1/replay.sh --list` prints the steps. The clean clone needs the repository history, because several staging scripts read earlier revisions with `git show`. `release1/build_modules.py` compiles a package in dependency order and writes the receipts. After a green run the object directories (`lib`, `cone_lib`) were deleted on BUILD_HOST and the logs and receipts kept.
