# Pin Freeze Record (`codex/pin-20261202`, 2026-12-02)

Status: **PASS (all gates a–d + Lean compilation of all 4 packages; tool record, no new Lean theorems proved)**.

## 1. Frozen Source & Relation to Stage-8 (`e56c8f396a8`)
- **Frozen source commit**: `141b8f6681fb64695ad3334d3af3aec08433f838` (`141b8f6681f`) on `codex/pin-20261202` (branched from Pool native-SOL commit `5076d1fcbcd`).
- **Commits on `codex/pin-20261202` above `5076d1fcbcd`**:
  1. `c60cc12d665`: Add linear-time sumcheck source from `7ff31e42179` (`host_sumcheck.rs`, `host_semantic.rs`, `linsum_tests.rs`).
  2. `b07144e1e8f`: Update Kani harness `pool_leaf_salt` fingerprints in `crates/aspis-prover/src/state_only_entropy.rs` to current constants (`0xe07edb1abe0dbb6e`, `0x646001fe5a810b4e`).
  3. `8d513d5a6ac`: Add 1-line comment in `crates/aspis-statement/src/pool_v1/fee_conservation.rs` on partial bit 0 at row 1014 col 3 vs `positive_transfer.rs`.
  4. `141b8f6681f`: Fix `crates/aspis-r1-cost-probe/src/host_sumcheck.rs` (`sha256: 5d003b747baa584b1c24a5d7824873279b86eeb1bb69a305e201e532d52a7854`) so Aeneas-extracted `ProverAspis` typechecks in Lean (`u32` shifts / `8` & `4` literals, `Bool` nested `if/else`, no capturing fallback closure).
- **Relation to `e56c8f396a8`**: `e56c8f396a8` is not an ancestor of `5076d1fcbcd` (merge-base `c3eb9b4f0c8`), but `git diff --stat e56c8f396a8 5076d1fcbcd -- crates/ programs/` touches only the 14 Pool native-SOL files (6 in `crates/aspis-wallet/src/`, 8 in `programs/aspis-pool/src/`). Against `141b8f6681f`, `crates/` and `programs/` differ in exactly 19 files: those 14 Pool native-SOL files, the 3 sumcheck files, `state_only_entropy.rs`, and `fee_conservation.rs`.
- **Source archive**: `OFFLOADS/pin-20261202-v2/pin-20261202-v2-src.tar.gz`, SHA-256 `f6eb1a3053f4db09f98d6c8cf513372614ac95bda2de3fefb5e3147a249cb0dd`.

## 2. Toolchains (`BUILD_USER@BUILD_HOST`, `turn.sh`, 8 GiB cap, `MemorySwapMax=0`)
- SBF: `solana-cargo-build-sbf 3.1.13` (`platform-tools v1.52`, `rustc 1.89.0`), stage-5 recipe.
- Lean: `Lean 4.36.0-rc2` (`commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, Release).
- Charon/Aeneas: `charon` `57aa2359…`, `charon-driver` `6a6552bc…`, `aeneas` `230ee9f0…` (item-29 NODE-C / `fv_emit_run.py` recipes).

## 3. Gates a & b — ELF Builds (Pass `a` on `141b8f6681f`, confirming unchanged from `8d513d5a6ac` two-pass builds)
- `elf-a` scope: exit 0, wall 1:09.39, peak RSS 650,620 KiB, cgroup peak 1,881,649,152 B, swaps 0.
- Verifier (`aspis_r1_cost_probe_program.so`): `a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61` (MATCH).
- Pool (`aspis_pool.so`): `093ce4c23662f16e0576ecbab302db63822723139e62ddb7bbceb20fac017cc4` (MATCH).
- Registry (`aspis_registry.so`): `7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab` (MATCH).
- Upload (`aspis_upload.so`): `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` (MATCH).

## 4. Gate c — Emissions & Lean Compilation (16/16 Modules Exit 0, 0 Swaps)

| Package | `SHA256SUMS` SHA-256 | Emit wall / cgroup peak | Lean compile wall / peak RSS | Comparison vs pin |
|---|---|---|---|---|
| `verifier` (`AspisX1`) | `4938a4cecf82dd7b168bf853e2001ea5070fb045c3e782fa2394f40225e6643d` | 2:56.62 / 3.19 GiB | 0:48.74 / 3,400,004 KiB | Byte-identical to stage-8 `e56c8f396a8` |
| `pool` (`AspisX2`) | `e15fb1d180e52cf507fd725c8f40310db36ab79cb8536892fdda74c797f8bfb4` | 3:33.68 / 2.43 GiB | 0:20.96 / 2,163,804 KiB | Byte-identical to `5076d1fcbcd` |
| `client-default` (`ProverAspis`) | `7e03331425d5d9e55075e0800dc97ca32ab95e17d20df8bf801dd9a2b748f6f6` | 5:54.62 / 4.14 GiB | 1:24.23 / 5,631,388 KiB | Only sumcheck + `build_with_helper_mode` |
| `client-quick` (`ProverAspis`) | `a8518f0f74e1d0a686820876f06e7759b3bed965b18f983287d03bb2d07e8ea8` | 5:23.25 / 4.08 GiB | 1:24.24 / 5,625,340 KiB | Same declaration diff as `client-default` |

Per-module Lean compile receipts (all exit 0, swaps 0):
- `verifier`: `TypesExternal` 0:00.92 (1,444,572 KiB), `Types` 0:03.21 (1,716,892 KiB), `FunsExternal` 0:00.91 (1,462,240 KiB), `Funs` 0:43.59 (3,400,004 KiB).
- `pool`: `TypesExternal` 0:00.84 (1,444,884 KiB), `Types` 0:03.17 (1,676,084 KiB), `FunsExternal` 0:01.01 (1,470,608 KiB), `Funs` 0:15.86 (2,163,804 KiB).
- `client-default`: `TypesExternal` 0:00.82 (1,444,804 KiB), `Types` 0:04.13 (1,881,636 KiB), `FunsExternal` 0:00.93 (1,478,892 KiB), `Funs` 1:18.23 (5,631,388 KiB).
- `client-quick`: `TypesExternal` 0:00.85 (1,444,684 KiB), `Types` 0:04.27 (1,883,152 KiB), `FunsExternal` 0:00.96 (1,479,004 KiB), `Funs` 1:18.06 (5,625,340 KiB).

**Declaration-level diff (`client-default` and `client-quick` vs stage-8 `e56c8f396a8`, `Source:` lines excluded; identical for both)**:
- `TypesExternal.lean` (9 -> 9): 0 added, 0 removed, 0 changed.
- `FunsExternal.lean` (67 -> 67): 0 added, 0 removed, 0 changed.
- `Types.lean` (315 -> 316 default; 316 -> 317 quick):
  - Added (1): `host_sumcheck.Folded`.
  - Changed (1): `host_semantic.build_with_helper_mode.closure_3`.
- `Funs.lean` (3380 -> 3423 default; 3382 -> 3425 quick):
  - Changed (1): `host_semantic.build_with_helper_mode`.
  - Added (57): 4 `host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFn{Mut,Once}PairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error{,.call_mut,.call_once}` + 53 `host_sumcheck.*` (`Folded.fold`, `Folded.new` + loop/body, `carried_claims` + loop/body, `expand_weights` + loop/body, `finish_round`, `fold_lane` + loop/body, `fold_table` + loop/body, `folded_claims`, `folded_round_values` + loop/body, `folded_sample_sum` + loop/body, `full_columns` + loop/body, `gather_lane_claims` + loop/body, `line_values` + loop/body, `line_values_lane` + loop/body, `pack_boolean_suffix` + loop/body, `prefix_weights` + loop/body, `prove_folded_round`, `prove_sumcheck_folded`, `prove_sumcheck_folded_full` + loop/body, `trailing_boolean_count` + loop/body, `weighted_column_sum` + loop/body).
  - Removed (14): 4 old 1-arg `closure_3.Insts.*Tuple*` + 10 now-unreachable `host_sumcheck.*` (`prove_round`, `prove_sumcheck` + loop/body, `round_values` + loop/body, `sample_sum` + loop/body).
- Note on `aspis_r1_cert_*` externals: Stage-8 `client-default` uses `_Template` renamed to `FunsExternal.lean` with 0 `aspis_r1_cert_*` axioms; both certificate crates are extracted into `Funs.lean` by NODE-C. The 9 `Unknown identifier` errors in `PIN3-FOLD.md` came from the `p2_charon.py` smoke recipe omitting those crates.

## 5. Gate d — Workspace Tests (Mac, Release)
- Pool lib (`cargo test --release -p aspis-pool --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --lib`): **128 passed; 0 failed** (22.20 s).
- Wallet lib (`cargo test --manifest-path crates/aspis-wallet/Cargo.toml --release --lib`): **84 passed; 0 failed; 3 ignored** (0.35 s).
- Sumcheck (`cargo test --release -p aspis-r1-cost-probe --features r1p-check,release-quick --lib`, identical `host_sumcheck.rs` `5d003b74…`):
  - `linsum_tests`: **21 passed; 0 failed** (2165.22 s, peak RSS 1.88 GiB, swaps 0; all 16 shard proof-chain digests identical to `runs/linsum-g1c.txt`).
  - Baseline (`build_with_helper_mode_matches_pinned_on_fixture`, `host_sumcheck::lane_b*`, `host_sumcheck::pv_*`): **7 passed; 0 failed** (23.89 s).

## 6. Cleanliness
- Host-identifier grep (build host user, IP address, home path, and offloads path) across `evidence/pin-20261202/`: 0 matches.

## Column lengths at the sumcheck's only production caller (landing lead, read in the Rust, nothing proved)

`prove_sumcheck_folded` returns `Error::Public` when a column does not have 1,024 rows; the earlier fallback to the old prover is gone. The function has one production caller, `build_with_helper_mode` (`crates/aspis-r1-cost-probe/src/host_semantic.rs:373`), and both payment variants go through it. The other call is in `linsum_tests.rs`. At that caller all 29 columns have 1,024 rows:

- the 26 C1 columns: `noncanonical_inputs` (lines 88-112, through `noncanonical_column`, line 116) rejects any column of another length, and the caller returns `Error::Public` on that at lines 318-320, before anything else; `lift_column` (line 154) keeps the length;
- `h1`, `g` and `d` are `&[QM31; 1024]` by type, and `h1` comes from a `Vec` through `try_into` at line 333, which fails on any other length.

So the error branch cannot be reached from production. The privacy lane keeps the shape as a hypothesis and is to prove it at the caller.

## 7. Emission recipe in the tree (added 6 December 2026)

Until 6 December 2026, the four emissions in section 4 could be rebuilt only on the build host. The public tree had the published Lean, but not the scripts, the prover tool crate's manifest, the extraction-root module or the Charon command. `artefact/build/emission/` now holds all of them, with the translator commits and how they were built. `tools/r1-cost-probe` is restored, all 22 files byte-equal to `141b8f6681f`: against the trimmed copy, 16 files are added and `src/bin/devnet_spend/plan.rs` returns to the pin's version. The four `client-quick` Lean files, whose hashes this section's table already listed, are now in `packages/client-quick/src/`.

Check of 6 December 2026: from a `git archive` export of the recipe commit in an empty directory, with nothing taken from the build host but the crate cache and, in the first run, the translator binaries of record, `run_all.sh` gave all 20 packaged files byte-identical to the published sha256 (wall 19:27, peak RSS 3.2 GiB). An independent run by the privacy lead's worker, with Charon and Aeneas built fresh from the public commits in the public image `ocaml/opam:ubuntu-24.04-ocaml-5.2`, gave the same 20 of 20 (wall 21:15, peak 2.9 GiB). The fresh binaries' hashes differ from the binaries of record, as expected.

The prover translation `ProverAspis` (client-default and client-quick) is the translation of the pinned source plus one module, `cemit2_extraction_roots`. The recipe inserts it into a staged copy of `crates/aspis-r1-cost-probe/src/lib.rs`. It holds two wrapper functions, compiled only under feature `prover`, each calling the payment compiler entry once, so that Charon has them as roots. The text is `artefact/build/emission/config/client-lib-overlay.rs`, sha256 `3b66939dcda503426e00aa38aa11987d3492a541a3087305109a6117872bd154`. It defines no behaviour of its own and is in no deployed program and in no build of the demo page. Section 4 did not mention it.

## 8. Path-only repin of 6 December 2026 (the repository layout of `build/`, `proofs/`, `history/`)

Owner, 6 December 2026: "fix it and move the pin". The repository was reorganised by one table-driven move (tidy script, nothing held). The Rust sources changed in file paths only. Nothing in this section changes a theorem, a protocol rule or a deployed program.

**What changed in Rust and Cargo files.**
- 70 lines in 37 files, listed with their old and new text in `REPIN-EDITS-20261206.tsv` beside this record.
- 69 of them change only a quoted path (Cargo `path`, `include!`, `include_str!`, `include_bytes!`, `#[path]`, test and xtask file paths).
- One adds the two relocated standalone workspaces, `crates/aspis-prover-check` and `crates/aspis-prover-cert`, to the root `exclude` list.
- In the prover tool crate, now `build/proofs/emission/r1-cost-probe`, the relative paths to the workspace crates gain two levels.
- `Cargo.lock` is unchanged.

**The new pin's Rust trees** (git tree ids, at the commit that adds this section):

| Path | Tree id |
|---|---|
| `crates` | `7ae6ed24fc9d6fcd546c9331313c2f4848461166` |
| `programs` | `5326e703b698c358baed64f6665f517c3c49b4bf` |
| `xtask` | `921dc6e4eb2020948af4512b7792b2ed4b0ff291` |
| `Cargo.toml` | `5d86d63dc64be6b2798eac59f1853c52c623a425` |
| `Cargo.lock` | `d743083a1d07b5ad8a65c968f792b15b139aa9c1` |
| `build/proofs/emission/r1-cost-probe` | `a4ecda48a9f776bfdd615d80ab4e2c518da1959f` |

**Gates** on the moved tree, all on the build host in capped scopes (6G / 8G, no swap):
- (a) `build/programs/build-programs.sh`: all four programs byte-identical to section 3. Verifier `a4ce4742…`, Pool `093ce4c2…`, Registry `7ad46f0d…`, Upload `9b2ab3d4…`.
- (b) `cargo test --workspace --no-run --offline --locked -j 4`: exit 0.
- (c) `build/proofs/emission/run_all.sh` with the translator binaries of record:
  - verifier and Pool: all 12 packaged files byte-identical to section 4;
  - client-default and client-quick: identical except generated `Source:` comment lines (950 in `Funs.lean`, 29 in `Types.lean`, every other line the same), because the moved source files have new paths;
  - wall 19:08, peak RSS 3.2 GiB.
- `cargo check --bins` of the prover tool crate fails identically on the old and the moved layout. `crates/aspis-r1-cost-probe` does not compile under feature `prover` alone (`r1_wire::Error::ActivePole` needs `r1p-check`). The emission builds it with `r1p-check` and is unaffected. This is recorded, not repaired, since no repair is allowed in a path-only pin.

**Prover translation of the new pin.**
- The re-emitted `ProverAspis.Types` and `ProverAspis.Funs` replace the earlier bytes in the selection: client-default `780b7afe…` and `ad21070b…`, in place of `609a92c9…` and `8ee0b198…`.
- The client-quick package files are replaced the same way. Both `SHA256SUMS` files hold the new hashes.
- The selection rows point at the new files.

**Proof rebuild** (`build/proofs/frozen-pin/repin-20261206/`):
- The 9,257-module selection was staged from this tree. The staged inputs equal those of `6ae7a248b5d` module for module, except the two `ProverAspis` files: same names, sha256, imports and flags.
- From the clean replay of section 4's pin, the 7,703 modules whose source, flags and imports are unchanged were kept, checked by hash. The 1,554 modules that import `ProverAspis.Types` or `ProverAspis.Funs`, directly or transitively, were compiled from source.
- Result: 9,257 of 9,257 passed, 0 failed, 0 blocked; wall 4,744 s; largest module 132.9 s; peak RSS 6.43 GiB; swap 0. `OBJECTS.sha256` checks.
- The 26 audit modules of the landing ran against this build: all exit 0, no `sorryAx`. Each printed output is byte-identical to the one published in `../audits/`.
- In the first audit run, eight audits stopped before elaborating. The audit `contracts.AccountWriteBoundary_transferLamports` puts an object under `contracts/` in the audit output directory, and Lean then looks for every `contracts.*` module there. Run 2 compiled those eight in a separate output directory. `AUDITS.tsv` gives the run of each row.

**Which receipts belong to which pin.**
- Sections 1 to 7, `../RECEIPTS.tsv`, `../OBJECTS.sha256` and `../audits/` belong to the earlier layout: source `141b8f6681f`, as published on main up to `f339cc1138b`.
- `repin-20261206/` belongs to the layout of this section.
- The theorems and their printed statements and axioms are the same in both.

## 9. Release of 8 December 2026: the prover the browser runs, its proofs, and the quantum-safe notes

Owner, 7 December 2026: one landing for the Rust-prover release and the quantum-safe notes. Owner, 8 December 2026: keep the prover build the browser page uses (feature `release-quick`) and retire the other build (`client-default` in the emission), from this landing on, with no Rust change today; then "Yes: start now without completeness". Source: archive `wip/release-unified` at `09914f3f685`. This section records what entered the build, how it was rebuilt and audited, and what was left out.

**What the build contains.**
- The selection is `build/proofs/selection/SELECTION-RELEASE-20261208.tsv`: 9,881 modules, one Lean environment per module closure, staged by `build/proofs/release-20261208/stage_unified.py` (`--effective` reproduces the plan from that table alone).
- It is the 7 December selection with the prover pin step, the pin-repair hash table and the quantum-safe notes changes applied, minus 444 modules listed with their reason in `build/proofs/selection/RELEASE-20261208-ARCHIVED.tsv`: 106 whose import closure reaches the retired build's prover translation, and 338 under `proofs/completeness`. Seven completeness-interface modules that the privacy proofs import stay.
- The retired build's translation (`proofs/extracted/{frozen-pin,relayer-base}/client-default`, `build/proofs/frozen-pin/pin/packages/client-default`, three `CompilerRow*` modules at their default paths) is not in this tree. `build/proofs/emission/run_all.sh` emits the verifier, the Pool and the browser's prover only.
- The headline table `HEADLINES.tsv` keeps its 18 rows for the browser's prover; its 22 rows for the retired build leave with it, and the page theorems state those results for the code that runs. `HEADLINES-REDIRECT-PAGE.tsv` has 12 rows.
- The prover's Rust source still contains the retired build's self-check (`prover::CoreCheck`, selected when `release-quick` is off). The browser page and the wallet build it uses select the other check, the relayer does not call the prover, and no theorem here covers `CoreCheck`. Removing it is the next pin step, together with the shared-code rewrites.

**Rebuild.** On the build host, one directory, capped scopes (MemoryHigh 6G, MemoryMax 8G, swap 0), six workers.
- Base: the clean replay of section 8 (`cone-repin-20261206`), objects kept only when source, flags, imports and object hash all match.
- First run on `e860d10a290` (11:41 UTC): one failure, `AspisHonestDigestBindings`, 1,263 modules blocked behind it. That module was one of seven shared soundness modules replaced on 7 December by versions with extra declarations for the completeness model; only a static name check had been run on them, and the replacement uses names from `AspisHonestLinkedTrace` without importing it. With completeness outside this build, `09914f3f685` returns all seven to their published versions (deletions only) and removes their rows from the completeness delta.
- Second run on `09914f3f685` (12:16 UTC), continuing in a hardlinked copy of the stopped directory under the same keep rule: 7,587 kept, 2,294 compiled, 11 discarded.
- Result: 9,881 of 9,881 passed, 0 failed, 0 blocked; wall 2,165 s; largest module 101.3 s (`ValidJoin44e`); peak RSS 6.37 GiB (`AspisRR317ChainRoute`); swap 0. `OBJECTS.sha256` checks.

**Audit** (`build/proofs/release-20261208/audits/`, one capped `lean` per file against the rebuilt objects; `AUDITS.tsv` has exit, wall, RSS, swap and source hash per file).
- The ten headline files (one per headline module) exit 0; no theorem depends on `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The privacy page theorems depend on 41 axioms each, the redirect contract theorems on 65, the numeric bounds on 3.
- Against the 3 December audit (`AXIOM-DIFF-20261203.tsv`): 172 theorems have identical axiom lists. Nine change by the prover pin step only: each loses some of `Vec::reserve`, `Array::map`, `Range(Inclusive)::contains`, `Option::eq`, `Option::and_then`, `Vec::as_slice`, `TryFrom<Vec>`, `Option::as_ref`, `prover.r1p_verdict_or_reject`, and the only addition is `Vec::try_reserve_exact` with `TryReserveError`. Fourteen are not in this build: the real-payment trace check and the model-level many-payments theorem with its two-payment example (privacy), the redirect table's two-payment example, and three prover companion corollaries.
- The privacy page chain (`WireMultiStartPrivacy`) and the redirect page chain (`MultiStartPrivacy`) both declare `ManySpend.MultiStartPrivacy.privacy_starts`, with different statements, so the two chains compile and are audited in separate environments. A namespace rename is on the next pin step.

**Library rows adopted for this landing.** On 7 December the owner adopted the verifier-bridge rows `PASliceArrayNe`, `PAIteratorAnyChunksExactU8`, `X1OptionEqU64` and the row `StdChunksExact16EnumerateU8Row`; on 8 December the 32-bit rows `StdPairNeU32`, `StdSortUnstableU32`, `StdVecDedupU32`, which are used by the completeness link and so stand outside this build until completeness returns.

**Completeness.** The completeness theorem for the prover (an honest first payment from a new wallet is published except with probability at most 33/10,000, and what is published is accepted by the translated verifier) was compiled against the retired build. It stays in the archive with the G32 to G39 chain and is being recompiled against the browser's prover. Two corrections from that work are recorded here because they change earlier statements: G32's folded commitment tree wrapped leaves at or above 65,536 where the Rust prover pads with zeros (fixed by G39, `foldedPadded`); and G38's note that G32 and G36 do not reach the prover's translation was wrong (corrected in the G39 record).

**Workspace tests before and after the 6 December move.** `cargo test --workspace` gave the same 11 failures before and after the path-only move of section 8 (`build/proofs/release-20261208/MOVE-TESTS-20261207.txt`); none is in a crate this landing changes.

**Devnet.** The devnet Pool has run the notes build since 7 December 2026, 21:09 UTC (sBPFv3 `daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`, upgraded in place), and the page served with it is the wasm `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`, which `build/page/build-page.sh` rebuilds at its fixed build path. A deposit, a private transfer, a scan and a withdrawal were made through a real Solflare wallet after the upgrade.

**Build-time limits.** Eight privacy files in this tree set a file-wide `maxHeartbeats` above 1,000,000 (the completeness link had 65 more, and they left with completeness). None is changed by this landing; scoping them to single declarations is listed for later.

**Fresh-tree gates** (`build/proofs/release-20261208/landing_gates.sh`, on the build host from a `git archive` of the tree of this commit before this paragraph was added, 8 December 2026, 13:22 to 13:46 UTC, capped scopes, cargo `-j4`): all pass.
- Programs: `build/programs/build-programs.sh` gives the four programs of section 3 byte for byte; `build-programs-devnet.sh` gives the devnet Pool `daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`.
- Emissions: `run_all.sh` with freshly built translators (`ASPIS_TOOL_HASHES=record`); the verifier, the browser's prover and the Pool are byte-identical to their published files, the Pool against `proofs/extracted/pool-v2-notes`. The script's own check still compares the Pool with the 3 December package and lists `AspisX2/Funs.lean` and `AspisX2/Types.lean` as different, which is the quantum-safe notes change.
- Page wrapper: `build/proofs/emission/page-wrapper/emit.sh` reproduces the four emitted `WrapD` files byte for byte.
- Page: `build/page/build-page.sh` gives `demo_solflare_browser_bg.wasm` `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`, the wasm the devnet page serves.
- Tests: `cargo test --workspace --release --locked --no-run` compiles.
An earlier run of the same gates on a previous draft of this tree failed four steps because the gate script did not put the Solana 3.1.13 tools and `wasm-bindgen` 0.2.130 on its path, passed the wrong tool-hash mode and called the page-wrapper recipe without its variables; the script in this commit has those fixes.

## 10. Pin of 9 December 2026 (pin-next): the next Rust, the repaired proofs, completeness in the page's build, and the wallet's duplicate-nullifier check

Rust tree: `61f7a4126a5` (levels 1 and 2 and rewrite groups (i) and (ii), as the owner decided on 8 December 2026), plus the wallet's duplicate-nullifier check `ae318b175b7` (`crates/aspis-wallet/src/received.rs`, `demo-solflare-browser/src/{balance,balance_summary}.rs`; no `Cargo.lock` change). Integration commit `aa2750c1a9c` (archive), merged onto `61abe449c8f` and landed as one commit.

Selection: `build/proofs/selection/SELECTION-PIN-NEXT.tsv`, 10,207 modules: the 9,881 of the 8 December release, less the 12 contract modules whose premises were removed (their files are deleted), plus 338 completeness modules, now compiled against the page's (quick) translation. The headline table keeps its 18 quick rows.

Replay: every selected module compiled from source in one new empty object directory (`OFFLOADS/pnland-ed79a5b0bb9/stage`; 5 workers, each compile in its own scope with MemoryMax 8G, MemoryHigh 6G, swap 0): 10,207 of 10,207, no failures, wall time 2:49:44, peak RSS of one compile 7.0 GB (`REPLAY-SUMMARY.txt`).

Audit (`audits/`): the 32 audit files of 8 December, regenerated against this selection and compiled against the replay's objects. 27 exit 0. The other 5 (`CompanionAudit`, `ManyPaymentsAudit`, `RedirectAudit`, `SatAudit`, `SatStoreAudit`) fail as they did on 8 December, byte for byte the same source, because they name theorems of modules retired with the default build. `AXIOM-DIFF-20261208.tsv` compares every `#print axioms` result with the 8 December audit: 85 identical, 85 changed, 30 new, none archived. Every changed theorem only lost axioms (the opaque Rust library functions behind the removed contract premises), no theorem gained one, no axiom appears that the 8 December audit did not already contain, and no output contains `sorryAx`.

Gates on the landing tree, from a git archive (`GATES.txt`): the four on-chain programs rebuild to the hashes of record, which now are the binaries the adversarial gate passed on 8 December (verifier `66159f41…`, Pool `7066b088…`, Registry `5e128d77…`, upload `9b2ab3d4…`); the devnet-format Pool rebuilds to `31ad377c…`; the verifier, Pool and client-quick emissions are byte-identical to the Lean in the tree, and the page wrapper's emission to its published files; the page wasm built at the fixed path is `79343d0b3ad1c5d6ba3d7ec03f07e429be3bbb82f8555713fb0597bb11f0dc13`, the same in two clean builds; the workspace tests compile. The hashes of record in `build/programs/build-programs.sh` and the package `SHA256SUMS` files were updated at landing to these values; the Lean files they describe did not change.

Not in this pin: devnet still runs the build of 7 December (Pool `daae4b10…`, page `c969b643…`) until the redeploy; the circuit change that makes each nullifier unique to its note; the HVZK fix (separate pin, owner 8 December).

## 11. HVZK landing of 10 December 2026: the pole fix, and the pool sequence results

What changed. The Rust of the pin of 9 December plus the HVZK change (`HVZK-PIN-STEP1.md` to `STEP3.md`): the copy check of the payment statement is multiplied through by its producer and consumer denominators (`copy_residual`, `aspis-statement`), and the prover's copy helper is total, so the prover no longer refuses an attempt at a pole of the helper; `r10_semantic_cut` asserts degree 18 for the muted multiplier. The verifier and client-quick translations were re-emitted (`AspisX1`, `ProverAspis`); the Pool translation `AspisX2` is byte-identical. Soundness was re-proved for the muted verifier with the same bound (per-variable degree 27, the pole bad-event term unchanged). Privacy: the one-spend headlines are restated as `privacy_one_spend_final_np`, `privacy_one_spend_final_quick_np` and the V1 `_np` theorems, whose bound has no `1/2^108` term (`Q1/2^186 + (Q2 + 1256)/2^159 + 1/2^200 + 56/2^190`); the superseded statements stay valid and looser; the many-payments bound `(q + k + n + p)/2^100` is unchanged (its proof no longer spends a per-call pole term); the redirect-resistance pole constants `Kpole`, `KpolePageOut` are `0`. Merged with the HVZK pin: the end-to-end lines f13, f16, f17 and exh and the ds-inv line (`build/proofs/hvzk-landing-20261210/MERGE-DECISIONS.md`), giving the results listed in `build/proofs/selection/HEADLINES-POOL-SEQUENCE.tsv`: native SOL custody over whole transactions with debits backed by accepted proofs (`native_debits_backed_unaided_exhausted_faithful_multiIx`, unaided attacker, `(Q + k)/2^100`), no repeated nullifier per pool account across any number of pool accounts (`pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`), accepted roots recorded by earlier checkpoints and their leaves inserted by earlier deposits and outputs (`checkpoint_root_sequence_invariant_from_initialize`, `checkpoint_tree_sequence_invariant`), and conservation of value relative to the soundness, extraction and nullifier-uniqueness hypotheses and the adopted Poseidon2 assumptions (`m_f1_7_utxo_conservation_unaided`). Each keeps the premises its record lists; none is an end-to-end funds-safety theorem. The ds-inv helper repairs made at merge remove only the retired `rowE` hypothesis (statement review in `MERGE-DECISIONS.md`).

Selection: `build/proofs/selection/SELECTION-HVZK-20261210.tsv`, 10,334 modules (the 10,264 rows of the HVZK pin plus 70 end-to-end and sequence-invariant modules, `make_selection_hvzk.py`). Left out: `PoolMultiMasterFrame9` (imports a retired contract row), `E2EPoolCostT2` (unimported scratch file). Headline tables: `HEADLINES.tsv` gains the five privacy rows above (23 rows), `HEADLINES-POOL-SEQUENCE.tsv` is new (8 rows); every row is in the axiom audit.

Replay: every selected module compiled from source in one new empty object directory (`OFFLOADS/hvland-1fe32599635/stage`, revision `1fe32599635`; 6 workers, each compile in its own scope with MemoryHigh 6G, MemoryMax 8G, swap 0): 10,334 of 10,334, no failures, wall time 2:37:45, peak RSS of one compile 7,084,196 KiB (`AspisRefusalGuard3CloseG36`), no memory event in any scope (`build/proofs/hvzk-landing-20261210/LANDING-RECORD.md`, `replay/`).

Audit: the 32 audit files of 9 December plus eight HVZK audit files, compiled against the replay's objects; 35 exit 0, and the same 5 as on 8 and 9 December fail on retired module names. Against the 9 December audit: 200 theorems identical, 0 changed, 501 new; no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The new outputs name 71 axioms absent from the 9 December outputs, all opaque externals of the `AspisX1`/`AspisX2` translations used by the end-to-end and sequence theorems (`replay/AXIOMS-NOT-IN-PINNEXT.txt`), not new proof axioms.

Gates on the landing tree, from a git archive of `1b8496e8f33` (`build/proofs/hvzk-landing-20261210/GATES.txt`, script `landing_gates.sh`): the four on-chain programs rebuild to the hashes of record, with only the verifier changed, to the HVZK build `47b183cd…` (Pool `7066b088…`, Registry `5e128d77…`, upload `9b2ab3d4…` unchanged); the devnet-format Pool rebuilds to `31ad377c…`, unchanged; the verifier, Pool and client-quick emissions are byte-identical to the Lean in the tree, and the page wrapper's emission to its published files; the page wasm built at the fixed path is `c1aaff1a1d560827a295365432709b98fcc5374dd16554af9982079106e3d916` (JS `77a89e42…` unchanged), the same in two clean builds; the workspace tests compile and fail only in the 11 tests known to fail on main, the program adapter tests give the same 56 passed and 57 failed as on main, and the HVZK tests pass (`mute_tests` 4 of 4 including the forced pole, the pole tests 5 of 5, `r10_semantic_cut` 4 of 4 with degree 18).

Hashes of record changed at this landing: `build/programs/build-programs.sh` verifier `66159f41…` to `47b183cd78c8de86f88758e2a2532036c1d13d37148b1d2ac3c1d2686883dcb1` (Pool, Registry and upload unchanged); `build/programs/build-programs-devnet.sh` from `daae4b10…` (the devnet Pool of 7 December) to `31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba`, the Pool on devnet since 9 December (the script still named the older binary).

Correction to section 10. Section 10 recorded the verifier hash of record `66159f41…` and the README kept the sentence that anyone can rebuild the deployed verifier from the repository. The devnet verifier `EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ` is the binary `a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61` (964,880 bytes, read from devnet on 10 December 2026 with `solana program dump`), which is the hash of record from 6 to 8 December (release `61abe449c8f`); `66159f41…` was never deployed. Since 9 December the theorems about the Rust verifier therefore cover a later verifier than the one on devnet. The README and `docs/OVERVIEW.md` of this landing say so.

Deployment (not done; needs the owner's word). The Pool finds the verifier through the master account's verifier policy and the registry: the master of each mint is the PDA `["aspis-pair-forest-master-v1", mint]` of the Pool program, its policy names the registry program and requires an immutable registry and an immutable loader-v3 verifier, and the registry entry PDA `["aspis-verifier-entry-v2", master, profile, release]` names the one verifier program the Pool will call; the verifier itself checks the same entry against its own program id and its compiled-in Pool and registry program ids. The devnet native-SOL master's registry is frozen and its entry names `EEw9HF…`, so the HVZK verifier cannot serve the existing devnet native-SOL pool without a change to the Pool program. Plan, in order: (1) owner decision between a fresh Pool program id with the unchanged Pool binary (recommended) and a Pool upgrade; (2) for a fresh Pool id, set it in `build-programs.sh`, `build-programs-devnet.sh` and the verifier emission config, rebuild the verifier (its hash changes from `47b183cd…`, only the compiled-in Pool id differs), re-emit `AspisX1` and recompile its importers, and record the new hashes; (3) deploy the Pool binary `31ad377c…` at the new id; (4) deploy the verifier with loader v3 at a new id and remove its upgrade authority, and record its programdata hash (`VERIFIER_HASH` in `setup_sol.rs` and `relayer_devnet.rs`); (5) with the unchanged registry program `9pWw…`: initialise a v2 registry for the new master, schedule the entry naming the new verifier (same profile and release bindings), wait the activation delay, activate, freeze; (6) initialise the native-SOL master, vault and eight lanes and publish the first checkpoint (`setup_sol setup` and `checkpoint` with `--pool`, `--verifier`); (7) relayer configuration (`pool`, `verifier`) and the demo's `demo.json` deployment block, served page wasm `c1aaff1a…` (the page reads the deployment from the configuration, so the wasm needs no rebuild); (8) rehearse on a local validator, then deploy, then the visible Solflare acceptance (deposit, two private sends, scan, withdrawal). Notes held in the old pool can be spent only by the old page and the old verifier, which stay deployed. The immutable verifier's rent (about 6.7 SOL for 969,088 bytes) cannot be recovered.
