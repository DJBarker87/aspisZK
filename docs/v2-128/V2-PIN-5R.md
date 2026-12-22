# Aspis V2-PIN-5R: relocated workspace crates reproducing V2-PIN-5

This pin records the relocation of Aspis V2 (`V2-PIN-5`, Option B3 explicit second-slot occupancy bit and Option D1 parallel output-salt squeezes) out of the Python source-overlay chain into ordinary Rust crates on the `v2-128-relocate` branch. All historical overlay scripts, manifests, and records under `docs/v2-128/` remain intact, and `bash docs/v2-128/pin_check5.sh .` continues to pass all 38 checks. The relocated tree rebuilds both SBF v3 ELFs and all twelve emitted Charon and Aeneas Lean `4.36.0-rc2` modules byte-identically to `V2-PIN-5`, and builds and passes the test suites for the browser wallet, spend relayer, deposit cosigner, setup tool, and checkpoint keeper.

Target not yet established for the complete security contract of more than 128 bits of classical attack-work security without grinding within 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. Relocating the source tree leaves the protocol, proof layout, cryptographic parameters, and open formal obligations unchanged from [V2-PIN-5.md](V2-PIN-5.md); remaining obligations include re-proving verifier, prover, and Pool refinement against the `V2-PIN-5` Aeneas extractions, completing the `213`-active-row Lean rank certificates and witness-child pair-leaf assumptions, proving a multi-submission campaign soundness bound over shared hash logs, and proving correspondence across the Solana runtime, SBF compiler, and settlement boundary.

All build timings, memory peaks, artefact hashes, and runtime figures below are **measured** inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups on `BUILD_HOST` with zero swap.

## 1. Layout of the relocated workspace

Five existing workspace crates (`crates/aspis-core`, `crates/aspis-statement`, `crates/aspis-r1-cost-probe`, `programs/aspis-pool`, and `programs/r1-cost-probe`) now contain the unified `V2-PIN-5` source files on branch `v2-128-relocate`, and two standalone sub-workspaces (`v2-browser-wallet/` and `v2-wallet-service/`) sit at the repository root and depend directly on those crates via relative path dependencies. Both standalone directories appear in `exclude` in root `Cargo.toml` so the root `Cargo.lock` stays byte-identical to base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Neither `programs/r1-cost-probe/src/lib.rs.bak` nor `crates/aspis-r1-cost-probe/src/lib.rs.bak` was copied into the relocated tree. The complete list of 144 added and modified files outside `docs/v2-128/` is pinned in [pin6/pin6-sources.sha256](pin6/pin6-sources.sha256).

Where the historical `V2-PIN-5` verifier-pool and prover overlay trees differed, the unified workspace keeps every verifier-side file from the verifier-pool overlay (`f5_format.rs`, `f5_one_tx.rs`, `f5_verify.rs`, `f5_terminal.rs`, and `transcript.rs`) and every prover-side file from the prover overlay (`crates/aspis-r1-cost-probe/Cargo.toml` adding `dep:getrandom` to `prover` and `deterministic-test-seed`, `crates/aspis-r1-cost-probe/src/lib.rs`, `f5w24_prover.rs`, `f5w24_rank.rs`, `speed_kernels.rs`, `f5w24_one_tx.rs`, `f5w24_weights.rs`, `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`, `examples/speed_bench.rs`, `examples/v2_record_fixture.rs`, and `examples/v2_zkfix_tests.rs`). The `programs/aspis-pool` directory is identical across the verifier-pool and wallet overlays. In `f5w24_prover.rs`, the browser wallet's `prove_f5w24_with_nonce_store` wrapper is appended at the end of the file after line 2,052 rather than inserted before `prove_f5w24_with_ranks`, which leaves every line number referenced by `AspisV2Prover/Funs.lean` unchanged.

## 2. SBF v3 ELFs and Charon, Aeneas, and Lean `4.36.0-rc2` reproductions (**measured**)

All tools matched `V2-PIN-5` (`extract/tools.sha256`, `Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`, Lean `4.36.0-rc2`, Solana `cargo-build-sbf 2.3.0` with `--tools-version v1.57 --arch v3`, host Rust `1.94.1`, and Charon Rust `nightly-2026-09-17`). Both SBF v3 ELFs rebuilt byte-identically from the relocated crates with identical stack-frame diagnostic counts (`28` for the Pool and `34` for the verifier). All twelve emitted Lean modules matched `pin5/pin5-lean.sha256` byte-for-byte and compiled with zero errors, zero `sorry`, zero `axiom`, and zero `opaque` declarations in `Funs.lean` and `Types.lean` (external templates match `V2-PIN-5` identically).

| Artefact | Size or decls | SHA-256 | Wall (s) | Peak RSS (KiB) | Swaps | Match vs `V2-PIN-5` |
|---|---:|---|---:|---:|---:|---|
| `aspis_pool.so` | `505,272` B (`28` stack diags) | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | `28.78` | `640,260` | `0` | Byte-identical |
| `aspis_r1_cost_probe_program.so` | `1,761,064` B (`34` stack diags) | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | `34.68` | `636,428` | `0` | Byte-identical |
| `AspisV2` normalised LLBC | `1,555` decls | `359128264a90b0ac5381bfa050bcae3e6d5f36da8c8c5ec5a40c6811613b7ae9` | `50.89` | `708,896` | `0` | Byte-identical |
| `AspisV2/Funs.lean` (Aeneas / Lean) | `0` errors | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` | `334.70` / `62.13` | `4,952,500` / `4,267,312` | `0` | Byte-identical |
| `AspisV2Prover` normalised LLBC | `1,008` decls | `1b55d446242dbb9280e053455d699126138a78c538e1dee7b2bc1a5f2c755dc5` | `64.86` | `757,532` | `0` | Differs from `3f875716...` (note below) |
| `AspisV2Prover/Funs.lean` (Aeneas / Lean) | `0` errors | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` | `502.78` / `51.36` | `4,034,532` / `3,520,580` | `0` | Byte-identical |
| `AspisV2Pool` normalised LLBC | `1,262` decls | `53e5dec26cdcacc5ed186c446abbd4441f6223e99c93de779414ced101f36352` | `76.22` | `809,288` | `0` | Byte-identical |
| `AspisV2Pool/Funs.lean` (Aeneas / Lean) | `0` errors | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` | `241.18` / `25.62` | `4,042,764` / `2,480,804` | `0` | Byte-identical |

The prover normalised LLBC hash is `1b55d446242dbb9280e053455d699126138a78c538e1dee7b2bc1a5f2c755dc5` rather than `3f8757167e5bee7bae35805a055c75b1d025e25f3863a36fa6af4a1a9b6f3b1e` because `prove_f5w24_with_nonce_store` is appended to `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` (the entry point `prove_f5w24_with_ranks` does not call it, so the declaration count remains `1,008` and all four emitted `AspisV2Prover/*.lean` files match `V2-PIN-5` byte-for-byte). All twelve Lean module hashes are recorded in [pin6/pin6-lean.sha256](pin6/pin6-lean.sha256), and all three LLBC records appear in [pin6/pin6-llbc.tsv](pin6/pin6-llbc.tsv).

## 3. Browser wallet, relayer, cosigner, and keeper builds and tests (**measured**)

The standalone `v2-wallet-service` and `v2-browser-wallet` crates built directly from the relocated root workspace with `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, and `--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$REPO=/aspis-v2`. Path-string scans confirmed zero `/home/`, zero `BUILD_USER`, and zero workspace strings across all six artefacts ([pin6/pin6-wallet.tsv](pin6/pin6-wallet.tsv)). The resolved `v2-browser-wallet/Cargo.lock` and `v2-wallet-service/Cargo.lock` files are committed in the relocated tree.

| Artefact | Bytes | SHA-256 | `/home/` / user / workspace |
|---|---:|---|---|
| `setup_v2` | `1,099,792` | `20c497410323a90df530750021171f008bd726c5074f3739e07a93d3f37821e9` | `0 / 0 / 0` |
| `relayer_v2` | `2,222,320` | `ccaa323e3c81dede22f101cfb40677a81a57e6695a10b10304a98e9d033c9d58` | `0 / 0 / 0` |
| `cosigner_v2` | `1,207,928` | `d492e68967a7d8d659460b00b6e06c8669a4d8660e7264606bc2aaaecf66e3d3` | `0 / 0 / 0` |
| `keeper_v2` | `1,292,920` | `9464d5bd5ad0bd3bd8647edc7659d4d6adfb7346aee5a7b74481f98727fab532` | `0 / 0 / 0` |
| `v2_browser_wallet_bg.wasm` | `1,884,597` | `7f3d6e5831a46569f6095c168bdd6cf7c6e1581afd3ce286f0818a7e2bb73703` | `0 / 0 / 0` |
| `v2_browser_wallet.js` | `47,274` | `0c1e089889998b30df31fd3ef274f98a488d0467f7f7cf0f02d47063c4c65972` | `0 / 0 / 0` |

| Suite | Result | Wall (s) | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|
| Node unit suite (`v2-browser-wallet/test/*.test.mjs`) | `18/18` PASS | `0.07` | — | `0` |
| `v2-wallet-service` release build (`--bins`) | PASS (`4` binaries) | `72.46` | `545,684` | `0` |
| `v2-wallet-service` unit tests (`keeper_v2` `4/4`, `relayer_v2` `14/14`) | `18/18` PASS | `2.21` | `292,456` | `0` |
| `v2-browser-wallet --lib` unit tests | `15/15` PASS | `36.56` | `458,248` | `0` |
| `v2-browser-wallet` WASM release build (`+simd128,+bulk-memory`) | PASS (`1,884,597` B) | `58.72` | `637,652` | `0` |
| `test_keeper_v2.py` ([pin6/v2-keeper-evidence.json](pin6/v2-keeper-evidence.json)) | PASS (SOL + SPL + persist `429`, `0` leaks) | `6.27` | `35,384` | `0` |
| `v2_wallet_e2e.py` ([pin6/v2-wallet-e2e-evidence.json](pin6/v2-wallet-e2e-evidence.json)) | PASS (peak `1,268,398` CU, `40/40` receipts, `176/176` txs, `0` leaks) | `122.86` | `99,276` | `0` |

The first invocation of `v2_wallet_e2e.py` timed out in `connect_tab(sol1)` with empty status before initial sync completed; re-running on a clean gate directory passed all SOL and SPL flows, OPFS isolation (`hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, `encRows = 31`), fresh-device rescan (`[800, 763, 650, 563]`, `2.776 SOL` in `1.318` s), and vault reconciliation (`4,084,890,880` lamports for SOL including `890,880` rent minimum and `634,000` raw SPL units) against the newly rebuilt relocated ELFs (`48502802...` and `72256713...`). Build-host outputs were deleted after collecting hashes and logs.

## 4. Verification and reproduction

Run the local integrity checks from the repository root:

```bash
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check6.sh .
```

To rebuild the SBF v3 ELFs from the relocated workspace inside capped scopes on `BUILD_HOST`:

```bash
cargo-build-sbf --manifest-path programs/aspis-pool/Cargo.toml \
  --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint \
  --tools-version v1.57 --arch v3 --offline -j 3 --sbf-out-dir <elf-dir> -- --locked

cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml \
  --features aspis \
  --tools-version v1.57 --arch v3 --offline -j 3 --sbf-out-dir <elf-dir> -- --locked
```

To build the service binaries and browser WebAssembly module from the relocated crates (`rustc 1.94.1` and `wasm-bindgen 0.2.130`, with `wasm32-unknown-unknown` installed on `+stable`):

```bash
cargo +1.94.1 build --manifest-path v2-wallet-service/Cargo.toml --release --locked --offline -j3 --bins
cargo +stable build --manifest-path v2-browser-wallet/Cargo.toml --release --locked --offline -j3 --target wasm32-unknown-unknown --lib
wasm-bindgen --target web --no-typescript --out-dir v2-browser-wallet/web/pkg <target>/wasm32-unknown-unknown/release/v2_browser_wallet.wasm
```

## 5. Where this comes from

Branch `v2-128-relocate`, forked from `128-bit` (`5a0edb06a35`) over base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Manifests and redacted LiteSVM receipts live under `docs/v2-128/pin6/`, verified by [pin_check6.sh](pin_check6.sh).
