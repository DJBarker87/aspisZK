# Relocating V2 to the main layout

`relocate/relocate.py` turns the V2 branch into the tree that replaces V1 on `main`. It starts from the tree of `origin/main`, removes the V1-only paths, applies the V2 source payload and the V2-PIN-6 and client R13 overlays, moves four standalone crates to ordinary locations, and writes the Lean material, the replay and the pin records to `proofs/v2`. The output is a plain directory; committing it to `main` is a separate step that this note does not take. The V2-PIN-6 programs built from the output have the ELF hashes of [pin18/pin18-elf.tsv](pin18/pin18-elf.tsv), and the files that the Charon and Aeneas runs read are the pinned ones (section 3).

## 1. Layout

| Path on main | Content | Source |
|---|---|---|
| `programs/` | `aspis-pool`, `r1-cost-probe` (the verifier), `aspis-registry`, `aspis-upload`, and the V1 `aspis-verifier` (kept, section 4) | `origin/main` plus the V2 payload and `pin18/v2_pin6.py` |
| `crates/` | `aspis-core`, `aspis-statement`, `aspis-prover`, `aspis-r1-cost-probe` (verifier and prover sources), `aspis-wallet`, `aspis-pq-notes`, `aspis-trace-writers`, `aspis-v2-hardening` and the V1 helper crates of section 4 | same |
| `v2-browser-wallet/` | browser wallet, WebAssembly module, `wallet_v2` command line, end-to-end scripts | V2 payload, client R13 |
| `v2-wallet-service/` | `relayer_v2`, `cosigner_v2`, `setup_v2`, `keeper_v2` | V2 payload, client R13 |
| `cli-wallet/` | Rust command-line wallet with encrypted store | moved from `docs/v2-128/cli-wallet` |
| `indexer/` | standalone finalised indexer | moved from `docs/v2-128/indexer` |
| `tools/litesvm-rpc/` | LiteSVM RPC stand-in used by the signed test suites | moved from `docs/v2-128/wallet/litesvm-rpc`; lock file from `relocate/inputs/` |
| `crates/aspis-v2-hardening/` | relayer and CLI hardening modules, a workspace member | moved from `docs/v2-128/hardening` |
| `build/programs/` | `build-v2-programs.sh` (four SBF builds) and `build-v2-client.sh` | `relocate/` |
| `proofs/v2/` | the tree that was `docs/v2-128` on the V2 branch, without the four moved crates: Lean sources, generated translations, replay (`release1/`), pin scripts and records, and the relocation files in `relocate/` | `git archive` of the V2 revision |
| `docs/v2-128` | symbolic link to `../proofs/v2` | `relocate.py` |

The root `Cargo.toml` and `Cargo.lock` are the V2 branch's. The root manifest is an input of the client translation (`xclient6/closure-sources6.sha256` hashes it), so the workspace member list is unchanged, and the V1 members `programs/aspis-verifier`, `xtask` and `history/probes/poseidon-pair-probe` stay. Section 6 lists the replacements for the V1 documents.

### Why `proofs/v2` is the old directory as it stands, and why `docs/v2-128` remains as a link

The replay and its staging scripts name about 5,000 files through tables and receipts (`replay/SELECTION-V2.tsv`, `replay/HEADLINES.tsv`, `lean/P*-receipts.tsv`, `port5b/compiled6.sha256` and others), and several generators write the prefix `docs/v2-128/` into text that is hashed afterwards. Rewriting the prefix would change hashed bytes, and which of them the replay hashes can only be found by running it, which is the single run reserved for the release point. The directory is therefore moved as one piece, the replay entry points that matter are edited, and the link keeps every recorded path valid. The changes to the replay entry points are listed below.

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
4. Apply the rows of `relocate/overlays.tsv` to that tree in development layout. The first row runs `pin18/v2_pin6.py --mode client --wasm-integrity SRI`, which gives the V2-PIN-6 Pool and verifier sources, the registry-format and width-8 changes and client R12; `SRI` is the integrity value of the WebAssembly module (`relocate/wasm-integrity.txt`). The second row runs `pin20/v2_wallet13.py`, which gives client R13 ([WALLET13.md](WALLET13.md)). Each overlay script is exported together with its directory, because R13 reads its file lists and replacement files from `pin20/`. A later client revision is added as another row; if it is already contained in the V2 revision's sources, the row is removed.
5. Move the four crates (`relocate/layout.tsv`) and edit their manifests: seven path dependencies of `cli-wallet`, four of `indexer`, and the `[workspace]` and `[profile.release]` tables of the hardening crate, which becomes an implicit member of the root workspace. `v2-wallet-service/Cargo.toml` points at the new location. The lock file of the LiteSVM RPC stand-in is copied from `relocate/inputs/litesvm-rpc.Cargo.lock`; it is the lock that the R12 builds used and was not tracked.
6. Export `docs/v2-128` of `--v2` without the moved crates to `proofs/v2`, apply the edits listed in section 1, and create the link.
7. Check that every path in `relocate/v1-kept.txt` exists, that every `#[path]`, `include!`, `include_str!` and `include_bytes!` target of the kept Rust sources exists (four references inside `crates/aspis-builder-reference/records.rs` do not resolve against the file's directory on the V2 branch either and are listed in the script), and that the translation closure differs from `xclient6/closure-sources6.sha256` in one test and four README files (section 3).
8. Prune `proofs/v2`, install the top-level documents and repair relative links (`relocate/finalize.py`, section 6).
9. With `--record`, write `relocate/main-files.sha256` (SHA-256 of the 794 Rust-side files) and `relocate/closure-sources-main.sha256` (the 419 files of the translation closure) into the working tree; the same files are always written to `proofs/v2/relocate/` of the output.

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

**Translation inputs (measured).** The client translation reads the root `Cargo.toml` and the crates `aspis-core`, `aspis-statement`, `aspis-prover` and `aspis-r1-cost-probe`: 419 files, listed in `xclient6/closure-sources6.sha256`. In the relocated tree 414 are byte-identical to that list. Four README files have revised links. The only difference outside Markdown is `crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs`, where `origin/main` has changed one doc-comment line after the base commit; the file is a test that neither `cargo build --lib` nor Charon compiles. `pin_check_main.sh` records both facts (`relocate/closure-sources-main.sha256`). Source paths are unchanged, so the paths Aeneas writes into the translation are unchanged.

**Translation outputs (measured).** The three emissions (`pin5/emit_v2_pin5.sh verifier|pool|prover`) were rerun on the relocated Rust sources with the pinned Charon, Aeneas and Lean 4.36 tools. The raw Lean output is byte-identical to the pinned run for all three (`raw.sha256` of each emission equals the pinned one; the verifier's `Funs.lean` is `6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4`, as in `pin18-lean.sha256`). The path-normalised LLBC hash is identical for the verifier (`a4d81cbc...`) and the pool (`2e1b3849...`). For the prover it is `8e0ccdd4...` against the pinned `7c493102...`, with identical raw Lean output; the same difference appeared at PIN-5R and comes from the wrapper that the prover emission appends. The raw `out.llbc` hashes differ for all three because Charon records the working directory.

**Client builds (measured).** `relocate/build-v2-client.sh` (services, `wallet_v2`, command-line wallet, LiteSVM RPC, library and service tests, WebAssembly) exits 0 for every step on the relocated tree, with `--locked`. `wallet_v2`, `v2-litesvm-rpc`, the WebAssembly module (`b717ef30...`) and its JavaScript glue (`1938483b...`) are byte-identical to the R12 client build. The command-line wallet, relayer, cosigner, setup and keeper binaries differ from that build; their sources now sit at other paths (`cli-wallet/`, `tools/litesvm-rpc/`) and the Rust panic locations embedded in the binaries change with them, so the five binaries differ.

**Replay entry points (measured).** On the relocated tree in a scratch git repository: `replay.sh --only env pins pin5_base_stage main_stage unify_preflight` exits 0 for all five steps (`pin_check_main.sh`: 8 passed, 0 failed; the staging steps verify 1209 compiled Lean files with 0 mismatches and stage the main tree and the unify sources). The [release replay](MAINCAND.md#lean-replay) includes all the Lean builds.

**Proof-source tables.** The relocation preserves the Lean sources in the release closure. The Rust-side manifest `relocate/main-files.sha256` covers 794 files; against the PIN-6 manifests, 675 of the 681 `crates/` and `programs/` files in `pin18-sources.sha256` and `pin18-prover-sources.sha256` are identical, and the six that differ are the ones that the pins record on the V2 branch before the overlay (root and two crate manifests, `f5w24_prover.rs`, `f5w24_trace.rs`, `poseidon24.rs`); `pin_check18.sh` rebuilds those from the base commit and passes.

**Findings that predate the relocation.**

* `xclient6/closure_check6.py --client-apply` failed on a clean checkout because its source copy omitted `docs/v2-128/wallet/litesvm-rpc`, which the client overlay edits. WALLET13 fixed it, and `pin_check19.sh` passes 6 of 6 on a clean checkout.
* `pin18/pin18-client-r12.sha256` records `810ffc4f...` for `cli-wallet/test_cli_wallet_matrix.py`, while the committed overlay produces `7e178f1a...` (it adds one comment line, `# the SOL run rekeyed Wallet B above`). WALLET13 corrected that entry. The list also records the `v2-wallet-service/Cargo.toml` of the development layout and ten files that client R13 replaced. In the main layout `pin20/pin_check20.sh` takes the R13 hashes for those ten and checks the other 65 entries in place, accepting for the manifest its one hardening path.
* The overlay is not idempotent: each edit asserts the exact PIN-5 text, so it applies once to a fresh tree.
* `build-v2-client.sh` left the generated `v2-browser-wallet/web/pkg/` files in the tree, and `pin_check_main.sh` failed its Rust-side check if it ran afterwards. The WebAssembly step now writes the module and glue to `WORK_DIR/pkg`; no step writes into the source tree.

## 4. V1 paths

Both lists are in `relocate/`: `v1-removed.txt` (path per line) and `v1-kept.txt` (path, reason). `pin_check_main.sh` checks that every removed path is absent and every kept path present. V1 stays reachable through the tag `v1` and the archive branch; no history is deleted.

**Removed** (16,038 tracked files of `origin/main`'s 16,906):

| Path | Files |
|---|---|
| `proofs/{completeness, custody, end-to-end, extracted, foundations, privacy, prover-rust, redirect-resistance, sequence-invariants, soundness}` | 11,539 |
| `build/proofs`, `build/page`, `build/programs/build-programs.sh`, `build/programs/build-programs-devnet.sh` | 1,087 |
| `history/{audits, builds, papers, research, runs, w32-records, sources, working-notes-20261210}`, `history/probes/{sparse-coded-g, devnet-scripts}` | 3,218 |
| `demo-solflare-browser/{Cargo.lock, Cargo.toml, devnet, src, test, web}` | 55 |
| `tools/*` (twelve V1 pin and e2e tool directories) | 109 |
| `review/`, `review.sh` | 22 |
| Historical RPC reconstruction archive | 8 |

**Kept** (every entry has its reason in `v1-kept.txt`):

* Workspace members of the root manifest, which is a hashed translation input: `programs/aspis-verifier`, `xtask`, `history/probes/poseidon-pair-probe`.
* V2 dependencies: `crates/aspis-prover`, `aspis-prover-check`, `aspis-prover-cert`, `aspis-trace-writers`, `aspis-pq-notes`, `aspis-wallet`; `programs/aspis-registry` (the Registry V1 format is the deployed format) and `programs/aspis-upload`.
* Reached by `#[path]`, `include_str!` or `include_bytes!` from kept Rust sources: `crates/aspis-pool-wallet-v1` (one file, used by `aspis-wallet`; the remainder can be trimmed later), `crates/aspis-builder-reference`, `crates/aspis-shared-point-test`, `history/test-vectors`, `history/v5-mainnet-release`, `history/earlier-versions`, `demo-solflare-browser/vendor`.
* `build/base` and `AGENTS.md`.

`proofs/v2` is pruned by `relocate/finalize.py` (section 6 and [MAINCAND.md](MAINCAND.md)).

## 5. Commands

Produce the tree (on any machine with git, the `origin/main` and V2 revisions, and Python 3):

```
git fetch origin
python3 -B docs/v2-128/relocate/relocate.py --out /path/to/main-tree --origin origin/main --v2 HEAD
```

Run this command on the development revision listed in [MAINCAND.md](MAINCAND.md), which includes the R12 sources and the R13 overlay. After a later client change, add its overlay row to `relocate/overlays.tsv` (or advance `--v2`), run with `--record` and commit the two manifests it writes.

Verify the tree, on BUILD_HOST, in a git checkout of it (the staging steps need a repository), with `WASM_TOOLS_BIN` set for the WebAssembly step:

```
bash proofs/v2/pin_check_main.sh .
bash build/programs/build-v2-programs.sh WORKDIR .            # four ELFs, compared with pin18-elf.tsv
bash build/programs/build-v2-client.sh WORKDIR2 bins cli litesvm lib-test service-test wasm
bash proofs/v2/release1/replay.sh --only env pins pin5_base_stage main_stage unify_preflight
```

Both build scripts use `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j3` and the release profile. `replay.sh` reads its environment (`REPO`, `RAW`, `WORK`, `BCHLINK_LIB`, `AENEAS_LEAN`, `LEAN_BIN_DIR`) from the host's PIN-6 workspace. The full Lean replay is `replay.sh` without `--only`, at the release point.

## 6. Pruning, documents and links

`relocate/finalize.py` runs after the layout is built. It removes the entries of `relocate/proofs-pruned.txt` from `proofs/v2` and the first-version documents of `relocate/docs-removed.txt` from `docs/`, installs the top-level documents from `relocate/main-docs/` (`README.md`, `REVIEWERS.md`, `TRUST.md`, `docs/COVERAGE.md`, `docs/V1.md`) and the index `proofs/v2/README.md`, and repairs relative links with `relocate/linkcheck.py`. A link written for the development layout is rewritten when its target exists in the main layout; a link whose target does not exist in the tree is replaced by its text; a fragment that matches no heading is dropped. `relocate/link-repairs.tsv` lists every repair. [MAINCAND.md](MAINCAND.md) records the result.
