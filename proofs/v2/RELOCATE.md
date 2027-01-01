# Relocating V2 to the main layout

`relocate/relocate.py` turns the V2 branch into the tree that replaces V1 on `main`. It starts from the tree of `origin/main`, removes the V1-only paths, applies the V2 source payload and the V2-PIN-6 and client R12 overlays, moves four standalone crates to ordinary locations, and writes the Lean material, the replay and the pin records to `proofs/v2`. The output is a plain directory; committing it to `main` is a separate step that this note does not take. The V2-PIN-6 programs built from the output have the ELF hashes of [pin18/pin18-elf.tsv](pin18/pin18-elf.tsv), and the files that the Charon and Aeneas runs read are the pinned ones (section 3).

## 1. Layout

| Path on main | Content | Source |
|---|---|---|
| `programs/` | `aspis-pool`, `r1-cost-probe` (the verifier), `aspis-registry`, `aspis-upload`, and the V1 `aspis-verifier` (kept, section 4) | `origin/main` plus the V2 payload and `pin18/v2_pin6.py` |
| `crates/` | `aspis-core`, `aspis-statement`, `aspis-prover`, `aspis-r1-cost-probe` (verifier and prover sources), `aspis-wallet`, `aspis-pq-notes`, `aspis-trace-writers`, `aspis-v2-hardening` and the V1 helper crates of section 4 | same |
| `v2-browser-wallet/` | browser wallet, WebAssembly module, `wallet_v2` command line, end-to-end scripts | V2 payload, client R12 |
| `v2-wallet-service/` | `relayer_v2`, `cosigner_v2`, `setup_v2`, `keeper_v2` | V2 payload, client R12 |
| `cli-wallet/` | Rust command-line wallet with encrypted store | moved from `docs/v2-128/cli-wallet` |
| `indexer/` | standalone finalised indexer | moved from `docs/v2-128/indexer` |
| `tools/litesvm-rpc/` | LiteSVM RPC stand-in used by the signed test suites | moved from `docs/v2-128/wallet/litesvm-rpc`; lock file from `relocate/inputs/` |
| `crates/aspis-v2-hardening/` | relayer and CLI hardening modules, a workspace member | moved from `docs/v2-128/hardening` |
| `build/programs/` | `build-v2-programs.sh` (four SBF builds) and `build-v2-client.sh` | `relocate/` |
| `proofs/v2/` | the tree that was `docs/v2-128` on the V2 branch, without the four moved crates: Lean sources, generated translations, replay (`release1/`), pin scripts and records, and the relocation files in `relocate/` | `git archive` of the V2 revision |
| `docs/v2-128` | symbolic link to `../proofs/v2` | `relocate.py` |

The root `Cargo.toml` and `Cargo.lock` are the V2 branch's. The root manifest is an input of the client translation (`xclient6/closure-sources6.sha256` hashes it), so the workspace member list is unchanged, and the V1 members `programs/aspis-verifier`, `xtask` and `history/probes/poseidon-pair-probe` stay. Prose files at the root (`README.md`, `REVIEWERS.md`, `TRUST.md`) and everything under `docs/` other than the link are left as `origin/main` has them.

### Why `proofs/v2` is the old directory as it stands, and why `docs/v2-128` remains as a link

The replay and its staging scripts name about 5,000 files through tables and receipts (`replay/SELECTION-V2.tsv`, `replay/HEADLINES.tsv`, `lean/P*-receipts.tsv`, `port5b/compiled6.sha256` and others), and several generators write the prefix `docs/v2-128/` into text that is hashed afterwards. Rewriting the prefix would change hashed bytes, and which of them the replay hashes can only be found by running it, which is the single run reserved for the release point. The directory is therefore moved as one piece, the replay entry points that matter are edited, and the link keeps every recorded path valid. The edits to the moved tree are exactly these:

* `release1/common.sh`: `V2="$REPO/proofs/v2"`.
* `release1/step_pins.sh`: calls `pin_check_main.sh` instead of `pin_check19.sh`.
* `d1sound/stage.py` and `d1route/stage.py` read the pre-UNLINK2 versions of `unlink/Campaign.lean`, `Rows.lean` and `Bound.lean` with `git show <commit>:docs/v2-128/unlink/...`. The two commits are on the V2 branch but not on `main`, so the staging would fail on any checkout without that history. `relocate.py` writes the six blobs next to the scripts (`d1sound/frozen/unlink-e164f3ded258/`, `d1route/frozen/unlink-ab5bbb9d3931/`) and replaces the two `git show` calls by reads of those files. The blobs are byte-identical to the git output, and neither script is hashed by any table.
* `relocate/` (new): the script, its input lists and the recorded manifests; `pin_check_main.sh` sits beside `pin_check18.sh`.

## 2. The script

```
python3 docs/v2-128/relocate/relocate.py --out DIR [--origin origin/main] [--v2 HEAD] [--wasm-integrity SRI] [--record]
```

`DIR` must be empty. The steps, in order:

1. Export the tree of `--origin`.
2. Remove the paths of `relocate/v1-removed.txt`; every path has to exist.
3. Apply the V2 payload: the diff from the pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` to `--v2` over `Cargo.toml`, `Cargo.lock`, `crates`, `programs`, `v2-browser-wallet`, `v2-wallet-service` and the four standalone crates, using `git apply`. If `origin/main` changed one of those files since the base, `git apply` stops. At the time of writing `main` has changed two such files (a doc comment of `crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs` and a line of `crates/aspis-wallet/README.md`); neither is touched by the payload, and both are kept.
4. Apply the rows of `relocate/overlays.tsv` to that tree in development layout. The one row today runs `pin18/v2_pin6.py --mode client --wasm-integrity SRI`, which gives the V2-PIN-6 Pool and verifier sources, the registry-format and width-8 changes and client R12; `SRI` is the integrity value of the WebAssembly module (`relocate/wasm-integrity.txt`). A later client revision is added as another row; if it is already contained in the V2 revision's sources, the row is removed.
5. Move the four crates (`relocate/layout.tsv`) and edit their manifests: seven path dependencies of `cli-wallet`, four of `indexer`, and the `[workspace]` and `[profile.release]` tables of the hardening crate, which becomes an implicit member of the root workspace. `v2-wallet-service/Cargo.toml` points at the new location. The lock file of the LiteSVM RPC stand-in is copied from `relocate/inputs/litesvm-rpc.Cargo.lock`; it is the lock that the R12 builds used and was not tracked.
6. Export `docs/v2-128` of `--v2` without the moved crates to `proofs/v2`, apply the edits listed in section 1, and create the link.
7. Check that every path in `relocate/v1-kept.txt` exists, that every `#[path]`, `include!`, `include_str!` and `include_bytes!` target of the kept Rust sources exists (four references inside `crates/aspis-builder-reference/records.rs` do not resolve against the file's directory on the V2 branch either and are listed in the script), and that the translation closure differs from `xclient6/closure-sources6.sha256` in one file only (section 3).
8. With `--record`, write `relocate/main-files.sha256` (SHA-256 of the 791 Rust-side files) and `relocate/closure-sources-main.sha256` (the 419 files of the translation closure) into the working tree; the same files are always written to `proofs/v2/relocate/` of the output.

Two runs on the same inputs give identical trees (`rsync -rcn` shows no difference). The script never edits an output file by hand; each textual edit is an assertion on the exact old text and stops the run if the text is not there.

## 3. Equivalence with the V2-PIN-6 pin

All builds ran on BUILD_HOST in `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j3`, release profile, from a fresh target directory, on the output tree committed to a scratch repository (a commit on top of the base commit, not pushed).

**Programs (measured).** `relocate/build-v2-programs.sh` builds the pool with the pinned default profile and the verifier, registry and upload programs with ELFSIZE variant N (fat LTO, one codegen unit, opt-level 2), from fresh target directories, and compares with `pin18/pin18-elf.tsv`. All four hashes are identical to the pin:

| ELF | bytes | SHA-256 |
|---|---|---|
| `aspis_pool.so` | 313088 | `74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486` |
| `aspis_r1_cost_probe_program.so` (verifier) | 979976 | `e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed` |
| `aspis_registry.so` | 179312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| `aspis_upload.so` | 19512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

Wall time was 45 s, 39 s, 35 s and about 18 s; peak resident set 0.64 GiB. The pool build prints the 28 frame diagnostics that the pinned build prints.

**Translation inputs (measured).** The client translation reads the root `Cargo.toml` and the crates `aspis-core`, `aspis-statement`, `aspis-prover` and `aspis-r1-cost-probe`: 419 files, listed in `xclient6/closure-sources6.sha256`. In the relocated tree 418 are byte-identical to that list. The one difference is `crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs`, where `origin/main` has changed one doc-comment line after the base commit; the file is a test that neither `cargo build --lib` nor Charon compiles. `pin_check_main.sh` records both facts (`relocate/closure-sources-main.sha256`). Source paths are unchanged, so the paths Aeneas writes into the translation are unchanged.

**Translation outputs (measured).** The three emissions (`pin5/emit_v2_pin5.sh verifier|pool|prover`) were rerun on the relocated Rust sources with the pinned Charon, Aeneas and Lean 4.36 tools. The raw Lean output is byte-identical to the pinned run for all three (`raw.sha256` of each emission equals the pinned one; the verifier's `Funs.lean` is `6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4`, as in `pin18-lean.sha256`). The path-normalised LLBC hash is identical for the verifier (`a4d81cbc...`) and the pool (`2e1b3849...`). For the prover it is `8e0ccdd4...` against the pinned `7c493102...`, with identical raw Lean output; the same difference appeared at PIN-5R and comes from the wrapper that the prover emission appends. The raw `out.llbc` hashes differ for all three because Charon records the working directory.

**Client builds (measured).** `relocate/build-v2-client.sh` (services, `wallet_v2`, command-line wallet, LiteSVM RPC, library and service tests, WebAssembly) exits 0 for every step on the relocated tree, with `--locked`. `wallet_v2`, `v2-litesvm-rpc`, the WebAssembly module (`b717ef30...`) and its JavaScript glue (`1938483b...`) are byte-identical to the R12 client build. The command-line wallet, relayer, cosigner, setup and keeper binaries differ from that build; their sources now sit at other paths (`cli-wallet/`, `tools/litesvm-rpc/`) and the Rust panic locations embedded in the binaries change with them, so equality is not expected and was not established for these five.

**Replay entry points (measured).** On the relocated tree in a scratch git repository: `replay.sh --only env pins pin5_base_stage main_stage unify_preflight` exits 0 for all five steps (`pin_check_main.sh`: 8 passed, 0 failed; the staging steps verify 1209 compiled Lean files with 0 mismatches and stage the main tree and the unify sources). The Lean builds (`pin5_base_build` onwards) were not run; they are the release-point clean replay.

**Proof-source tables.** The relocation changes no Lean source and no table that the replay hashes. The Rust-side manifest `relocate/main-files.sha256` covers 791 files; against the PIN-6 manifests, 675 of the 681 `crates/` and `programs/` files in `pin18-sources.sha256` and `pin18-prover-sources.sha256` are identical, and the six that differ are the ones that the pins record on the V2 branch before the overlay (root and two crate manifests, `f5w24_prover.rs`, `f5w24_trace.rs`, `poseidon24.rs`); `pin_check18.sh` rebuilds those from the base commit and passes.

**Findings that predate the relocation.**

* `xclient6/closure_check6.py --client-apply` fails on a clean checkout: its source copy omits `docs/v2-128/wallet/litesvm-rpc`, which the client overlay edits.
* `pin18/pin18-client-r12.sha256` records `810ffc4f...` for `cli-wallet/test_cli_wallet_matrix.py`, while the committed overlay produces `7e178f1a...` (it adds one comment line, `# the SOL run rekeyed Wallet B above`). It also records the `v2-wallet-service/Cargo.toml` of the development layout. The relocated tree has its own manifest, and the 73 other client files match the record.
* The overlay is not idempotent: each edit asserts the exact PIN-5 text, so it applies once to a fresh tree.
* `build-v2-client.sh` leaves the generated `v2-browser-wallet/web/pkg/` files in the tree; `pin_check_main.sh` fails its Rust-side check if it is run afterwards in the same tree. Run it before the client build, or build in a copy.

## 4. V1 paths

Both lists are in `relocate/`: `v1-removed.txt` (path per line) and `v1-kept.txt` (path, reason). `pin_check_main.sh` checks that every removed path is absent and every kept path present. V1 stays reachable through the tag `v1` and the archive branch; no history is deleted.

**Removed** (16,030 tracked files of `origin/main`'s 16,906):

| Path | Files |
|---|---|
| `proofs/{completeness, custody, end-to-end, extracted, foundations, privacy, prover-rust, redirect-resistance, sequence-invariants, soundness}` | 11,539 |
| `build/proofs`, `build/page`, `build/programs/build-programs.sh`, `build/programs/build-programs-devnet.sh` | 1,087 |
| `history/{audits, builds, papers, research, runs, w32-records, sources, working-notes-20261210}`, `history/probes/{sparse-coded-g, devnet-scripts}` | 3,218 |
| `demo-solflare-browser/{Cargo.lock, Cargo.toml, devnet, src, test, web}` | 55 |
| `tools/*` (twelve V1 pin and e2e tool directories) | 109 |
| `review/`, `review.sh` | 22 |

**Kept** (every entry has its reason in `v1-kept.txt`):

* Workspace members of the root manifest, which is a hashed translation input: `programs/aspis-verifier`, `xtask`, `history/probes/poseidon-pair-probe`.
* V2 dependencies: `crates/aspis-prover`, `aspis-prover-check`, `aspis-prover-cert`, `aspis-trace-writers`, `aspis-pq-notes`, `aspis-wallet`; `programs/aspis-registry` (the Registry V1 format is the deployed format) and `programs/aspis-upload`.
* Reached by `#[path]`, `include_str!` or `include_bytes!` from kept Rust sources: `crates/aspis-pool-wallet-v1` (one file, used by `aspis-wallet`; the remainder can be trimmed later), `crates/aspis-builder-reference`, `crates/aspis-shared-point-test`, `history/test-vectors`, `history/v5-mainnet-release`, `history/earlier-versions`, `demo-solflare-browser/vendor`.
* `build/base`, `AGENTS.md`, and the prose files `README.md`, `REVIEWERS.md`, `TRUST.md` and `docs/`, which belong to the main-prose job. Prose in `docs/` that describes V1 will refer to removed paths until that job replaces it.

Static analysis of which files under the old `docs/v2-128` the replay reads was not reliable (manifests list directories as bare relative paths), so `proofs/v2` is not pruned. Whether to prune it is a decision for the release step.

## 5. Commands

Produce the tree (on any machine with git, the `origin/main` and V2 revisions, and Python 3):

```
git fetch origin
python3 -B docs/v2-128/relocate/relocate.py --out /path/to/main-tree --origin origin/main --v2 HEAD
```

The V2 revision must contain the V2-PIN-6 overlay and the client R12 sources as in this branch. After a later client change, add its overlay row to `relocate/overlays.tsv` (or advance `--v2`), run with `--record` and commit the two manifests it writes.

Verify the tree, on BUILD_HOST, in a git checkout of it (the staging steps need a repository), with `WASM_TOOLS_BIN` set for the WebAssembly step:

```
bash proofs/v2/pin_check_main.sh .
bash build/programs/build-v2-programs.sh WORKDIR .            # four ELFs, compared with pin18-elf.tsv
bash build/programs/build-v2-client.sh WORKDIR2 bins cli litesvm lib-test service-test wasm
bash proofs/v2/release1/replay.sh --only env pins pin5_base_stage main_stage unify_preflight
```

Both build scripts use `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j3` and the release profile. `replay.sh` reads its environment (`REPO`, `RAW`, `WORK`, `BCHLINK_LIB`, `AENEAS_LEAN`, `LEAN_BIN_DIR`) from the host's PIN-6 workspace. The full Lean replay is `replay.sh` without `--only`, at the release point.

Open points for the lead: `proofs/v2` keeps the whole former `docs/v2-128` (152 MB of the 205 MB result); `crates/aspis-pool-wallet-v1` is kept for one file; the three prose files are untouched.

## 6. V2-PIN-8 relocation

For V2-PIN-8 and client R16 (source revision `1ab752f86e4ee20df58fef906208022bfafd7f55`), `relocate/overlays.tsv` applies the six-step overlay stack (`v2_pin6.py`, `v2_wallet13.py`, `v2_wallet14.py`, `vaultbump/client.py`, `v2_wallet15.py`, `pin24/v2_wallet16.py`) with the pinned WebAssembly integrity digest in `relocate/wasm-integrity.txt` (`sha256-nGoSvFeL1+H0sCdaQY6h/x+LOlapYuMbOEvkkBmAEjE=`), and `relocate/layout_pin8.py` preserves all published `main` records while importing the V2-PIN-8 additions (`V2-PIN-8.md`, `NKMODEL.md`, `CLOSEOUT8.md`, `REPLAY8.md`, `DEVNET8.md`, `pin_check24.sh`, `pin24/`, `nkmodel/`, `nkrefine/`, `nkwallet/`, `devnet8/`, and the PIN-8 files under `replay/`) and excluding `PQZCASH-GOALS.md`.

The Rust-side manifest [relocate/main-files.sha256](relocate/main-files.sha256) covers 794 files and matches all 38 V2-PIN-8 source files in [pin24/pin24-sources.sha256](pin24/pin24-sources.sha256) (with `cli-wallet/src/main.rs` at the repository root) and all seven untouched V2-PIN-7 Pool files in [vaultbump/src6.sha256](vaultbump/src6.sha256). The translation closure [relocate/closure-sources-main.sha256](relocate/closure-sources-main.sha256) covers 419 files, differing from `xclient6/closure-sources6.sha256` only in the 20 V2-PIN-8 circuit/prover files, `pair_forest_accounts.rs`, `aspis_one_tx_statement_binding.rs`, and four Markdown files whose relative links were repaired.

Because the alias `docs/v2-128 -> ../proofs/v2` keeps every path prefix unchanged, relocation modifies zero Lean source files and zero Lean imports. [relocate/replay8-lean-hashmap.tsv](relocate/replay8-lean-hashmap.tsv) maps all 248 repository-backed Lean sources in [replay/SELECTION-PIN8.tsv](replay/SELECTION-PIN8.tsv) plus [replay/AuditPin8.lean](replay/AuditPin8.lean) (249 files total) from their REPLAY8 digests at revision `3a9ab2deeb9989780f4949cae84bd600c1629f43` (`1ab752f86e4`) to their relocated paths under `proofs/v2/`, confirming 249 of 249 byte-identical hashes and zero import changes. `bash proofs/v2/pin_check_main.sh .` verifies the layout, exclusions, manifests, `pin_check24.sh`, `replay/build_manifest.py --check`, and `relocate/replay8-lean-hashmap.tsv` (8 passed, 0 failed), and `python3 -B proofs/v2/relocate/linkcheck.py .` verifies all relative Markdown links with zero broken targets.

## 7. V2-PIN-9 relocation

For V2-PIN-9 and client R16 (source revision `103bbd998c56046f287377a177fa97e0a28583d7`), `relocate/overlays.tsv` applies the seven-step overlay stack (`v2_pin6.py`, `v2_wallet13.py`, `v2_wallet14.py`, `vaultbump/client.py`, `v2_wallet15.py`, `pin24/v2_wallet16.py`, `pin9/overlay_pin9.py`) with the pinned WebAssembly integrity digest in `relocate/wasm-integrity.txt` (`sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM=`), and `relocate/layout_pin9.py` preserves all published `main` records while importing the V2-PIN-9 additions (`V2-PIN-9.md`, `REPLAY9.md`, `COMPLETE9.md`, `CUCEIL8.md`, `REDBL.md`, `DEVNET9.md`, `EDGENET8.md`, `EDGENET9.md`, `EDGENETPQ.md`, `RELAYFACTS.md`, `pin_check9.sh`, `pin9/`, `complete9/`, `cuceil8/`, `redbl/`, `devnet9/`, `edgenet8/`, `edgenet9/`, `edgenetpq/`, `relayfacts/`, the ported `nkrefine/` and `nkwallet/` modules, and the PIN-9 files under `replay/`) while excluding `PQZCASH-GOALS.md`.

The Rust-side manifest [relocate/main-files.sha256](relocate/main-files.sha256) covers 794 files and matches all 39 V2-PIN-9 source files in [pin9/pin9-sources.sha256](pin9/pin9-sources.sha256) (with `cli-wallet/src/main.rs` at the repository root) and all seven untouched V2-PIN-7 Pool files in [vaultbump/src6.sha256](vaultbump/src6.sha256). The translation closure [relocate/closure-sources-main.sha256](relocate/closure-sources-main.sha256) covers 419 files, differing from `xclient6/closure-sources6.sha256` only in the 21 V2-PIN-9 field/circuit/prover files (`crates/aspis-core/src/field/quintic.rs` plus the 20 V2-PIN-8 files), `pair_forest_accounts.rs`, `aspis_one_tx_statement_binding.rs`, and four Markdown files whose relative links were repaired.

Because the alias `docs/v2-128 -> ../proofs/v2` keeps every path prefix unchanged, relocation modifies zero Lean source files and zero Lean imports. [relocate/replay9-lean-hashmap.tsv](relocate/replay9-lean-hashmap.tsv) maps all 291 repository-backed Lean sources in [replay/SELECTION-PIN9.tsv](replay/SELECTION-PIN9.tsv) plus [replay/AuditPin9.lean](replay/AuditPin9.lean) (292 files total) from their REPLAY9 digests at revision `179ed6e674fb3f600cb673b9f25c690931dece12` (`103bbd998c5`) to their relocated paths under `proofs/v2/`, confirming 292 of 292 byte-identical hashes and zero import changes. `bash proofs/v2/pin_check_main.sh .` verifies the layout, exclusions, manifests, `pin_check9.sh`, `replay/build_manifest.py --check`, and `relocate/replay9-lean-hashmap.tsv` (8 passed, 0 failed), and `python3 -B proofs/v2/relocate/linkcheck.py .` verifies all relative Markdown links with zero broken targets.

## 8. Client R17 relocation

For Client R17 on top of V2-PIN-9 ([NORELAY.md](NORELAY.md), [RUN-A-RELAYER.md](RUN-A-RELAYER.md), archive revision `1785d7d2122`), `relocate/overlays.tsv` appends `r17/v2_wallet17.py` with the production Client R17 WebAssembly integrity digest in `relocate/wasm-integrity.txt` (`sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0=`, [r17/evidence/wasm-prod-r17.tsv](r17/evidence/wasm-prod-r17.tsv)). All 22 V2-PIN-9 files under `crates/` and `programs/`, all seven V2-PIN-7 Pool files in [vaultbump/src6.sha256](vaultbump/src6.sha256), the 419-file translation closure [relocate/closure-sources-main.sha256](relocate/closure-sources-main.sha256), and all 292 relocated Lean sources in [relocate/replay9-lean-hashmap.tsv](relocate/replay9-lean-hashmap.tsv) remain byte-identical. The Rust-side manifest [relocate/main-files.sha256](relocate/main-files.sha256) covers 797 files (adding `v2-browser-wallet/src/self_submit_v1.rs`, `v2-browser-wallet/web/relayer-config.js` and `v2-browser-wallet/test/relayer-config.test.mjs`, and updating the 13 modified client/relayer files of [r17/r17-sources.sha256](r17/r17-sources.sha256) with `cli-wallet/src/main.rs` at the repository root plus the two workspace lockfiles), verified by `bash proofs/v2/pin_check_main.sh .` (calling both `pin_check9.sh` and `pin_check_r17.sh`).

## 9. V2-PIN-10 and Client R19 relocation

For V2-PIN-10 ([V2-PIN-10.md](V2-PIN-10.md), [DEVNET10.md](DEVNET10.md), [EDGENET10.md](EDGENET10.md), archive revision `9e8414b9088`) and Client R19 ([CLIENT-R19.md](../../docs/CLIENT-R19.md), archive revision `4356dc1604c`), the relocated tree applies the four V2-PIN-10 overlays (`poolswap`, `poolcap`, `foldpin`, `vercrate_full`) followed by `vercrate/switch_verifier_to_crates_io.py` so `programs/aspis-pool/Cargo.toml`, `crates/aspis-core/Cargo.toml`, `Cargo.lock`, `cli-wallet/Cargo.lock`, and `crates/aspis-pay/Cargo.lock` pin the published `solmath-fields = "=0.1.0"` crate (`82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354`), while retaining the 90-file vendored `crates/solmath-fields` snapshot (`5f8c09c49c0c3167e4a7260cab6d06dee4cf056d4657344b6b32f8bc377251cc`, verified by [swapgates/check_solmath_vendor.py](swapgates/check_solmath_vendor.py)) and the Client R19 libraries, wallets, SDK, public demo, and reproducible WebAssembly recipe (`build/programs/build-v2-wasm.sh`, `relocate/wasm-integrity.txt` `sha256-G3ntWp+99yp01CR2SnaRBE7J/iKURZLVxokA5Wov8XE=`).

The Rust-side manifest [relocate/main-files.sha256](relocate/main-files.sha256) covers 913 files, [relocate/pin10-sources.sha256](relocate/pin10-sources.sha256) records the 15 V2-PIN-10 overlaid source, manifest, and lock files, and the 419-file translation closure [relocate/closure-sources-main.sha256](relocate/closure-sources-main.sha256) differs from `xclient6/closure-sources6.sha256` only in the 26 V2-PIN-8/9/10 field, circuit, and prover files plus `pair_forest_accounts.rs`, `aspis_one_tx_statement_binding.rs`, and four link-repaired Markdown files. [relocate/replay10-lean-hashmap.tsv](relocate/replay10-lean-hashmap.tsv) maps all 321 repository-backed Lean sources in [pin10rc/SELECTION-PIN10.tsv](pin10rc/SELECTION-PIN10.tsv) plus [pin10rc/AuditPin10.lean](pin10rc/AuditPin10.lean) and [pin10rc/AuditSolmath10.lean](pin10rc/AuditSolmath10.lean) (323 files total), confirming 323 of 323 byte-identical hashes and zero import changes, while all 292 historical REPLAY9 files in [relocate/replay9-lean-hashmap.tsv](relocate/replay9-lean-hashmap.tsv) also remain byte-identical. `bash proofs/v2/pin_check_main.sh .` verifies the layout, exclusions, manifests, crates.io `solmath-fields = "=0.1.0"` lock pins, `pin10rc/pin_check10.sh`, `pin_check_r19.sh`, `replay/build_manifest.py --check`, and both Lean hash maps.
