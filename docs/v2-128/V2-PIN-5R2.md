# Aspis V2-PIN-5R2: unified client workspace and H1 through H5 hardening integration

This pin integrates the two client-side overlays described in [INDEXER.md](INDEXER.md) directly into the repository root on branch `v2-128-pin5r2`. Applying `indexer/overlays/workspace_unify.py` moves `crates/aspis-pq-notes`, `crates/aspis-wallet`, `v2-browser-wallet`, and `v2-wallet-service` into the root Cargo workspace, while applying `indexer/overlays/hardening_integrate.py` wires `docs/v2-128/hardening` (`aspis-v2-hardening`) into `v2-wallet-service` with HTTPS endpoint validation on startup in `relayer_v2` and `cosigner_v2`. Both SBF v3 ELFs and all twelve emitted Charon and Aeneas Lean modules rebuild byte-identically to `V2-PIN-5` and `V2-PIN-5R`, while all wallet, service, hardening, indexer, and Node test suites pass and the browser WebAssembly artefact rebuilds cleanly under `wasm-bindgen 0.2.130`.

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical attack-work security without grinding, with verification and Pool settlement (including Pool operations) in one Solana transaction within 1,300,000 compute units (CU) after proof staging. This client-side pin leaves the protocol, proof format, on-chain programs, and translated crates unchanged, so the open formal and runtime obligations remain those listed in [V2-PIN-5.md](V2-PIN-5.md) and [INDEXER.md](INDEXER.md), including prover-to-model refinement, multi-submission campaign soundness over shared hash logs, quantitative bounds for `PairLeafCR` and `PairLeafZeroPreimage`, and correspondence with the compiled SBF binaries and Solana runtime.

All build timings, memory peaks, artefact hashes, and test counts below are **measured** on `BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups with `-j3` and zero swaps.

## 1. Applied overlays and Cargo resolution

Applying `docs/v2-128/indexer/overlays/hardening_integrate.py` added `aspis-v2-hardening = { path = "../docs/v2-128/hardening" }` to `v2-wallet-service/Cargo.toml`, re-exported `hardening` from `v2-wallet-service/src/lib.rs` alongside `validate_service_rpc_url`, `rpc_call_validated`, `validate_service_signer_socket`, and four integration tests, and enforced `validate_service_rpc_url` on `rpc_url` at startup in `v2-wallet-service/src/bin/relayer_v2.rs` and `v2-wallet-service/src/bin/cosigner_v2.rs` (requiring `https://` unless `allow_loopback_http: true` is set explicitly). Applying `docs/v2-128/indexer/overlays/workspace_unify.py` added `crates/aspis-pq-notes`, `crates/aspis-wallet`, `v2-browser-wallet`, and `v2-wallet-service` to root `Cargo.toml` `members`, removed `v2-browser-wallet` and `v2-wallet-service` from `exclude`, and stripped `[workspace]`, `[profile.release*]`, and `[patch.crates-io]` blocks from those four child manifests. The standalone `v2-browser-wallet/Cargo.lock` and `v2-wallet-service/Cargo.lock` files remain untouched in the tree and are unused by the unified root workspace.

Two build-level adjustments were required after running the overlays. First, `workspace_unify.py` originally appended a root `[patch.crates-io]` entry redirecting `solana-system-interface` to `demo-solflare-browser/vendor/solana-system-interface-1.0.0`. Because that patch changes the crate's source from the crates.io registry to a local path across all targets, rebuilding `programs/aspis-pool` with that patch produced a different `aspis_pool.so` (`53270f6210980b384364e0c52e0ae5646b8f2cca952445fa51cc2690380cabb8`, still `505,272` bytes, with `103,497` differing bytes from shifted call offsets). Removing `[patch.crates-io]` from root `Cargo.toml` restores byte-identical `aspis_pool.so` (`48502802...`). On `wasm32-unknown-unknown`, the unpatched crates.io `solana-system-interface 1.0.0` compiles through rustc, but `wasm-bindgen 0.2.130` rejects its `src/wasm.rs` output (`class SystemInstruction referenced by an impl block does not match any exported struct`). Building the browser WebAssembly artefact therefore passes `--config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'` only for that `wasm32-unknown-unknown` invocation, preserving root `Cargo.toml` and `Cargo.lock`.

Second, retaining the existing root `Cargo.lock` kept both `spin 0.12.1` (yanked upstream, cached locally) and `pin-project-lite 0.2.17` locked without re-resolving them, leaving a single version conflict between `v2-browser-wallet`'s `wasm-bindgen = "=0.2.130"` (required to match the installed `wasm-bindgen 0.2.130` CLI) and `aspis-xtask`'s `reqwest 0.12.28`, whose `wasm32` target dependency pulled `wasm-bindgen-futures 0.4.77` (`wasm-bindgen = "=0.2.127"`). Running `cargo +1.94.1 update -p wasm-bindgen-futures --precise 0.4.80 --offline` aligned the workspace lockfile to `wasm-bindgen 0.2.130`, `js-sys 0.3.107`, and `web-sys 0.3.107` (all already cached), plus `serde_json 1.0.151` (cached, required by `aspis-wallet`). Because `cargo-build-sbf` invokes `cargo metadata` across the workspace, `wasm-bindgen-futures 0.4.80` was fetched from crates.io via `cargo +1.94.1 fetch --locked`; it was the single missing crate in the offline cache, and `Cargo.lock` did not change during the fetch (`1446ee3c5493e2fa588e3f017a15743e8c01b5457e448e7b327f0bc3f641b721`). No crate was removed from `Cargo.lock`, eight existing entries were replaced, and 68 workspace client entries were added ([pin7/pin7-cargo-lock.txt](pin7/pin7-cargo-lock.txt)).

All nine modified files outside `docs/v2-128/` are `Cargo.toml`, `Cargo.lock`, `crates/aspis-pq-notes/Cargo.toml`, `crates/aspis-wallet/Cargo.toml`, `v2-browser-wallet/Cargo.toml`, `v2-wallet-service/Cargo.toml`, `v2-wallet-service/src/lib.rs`, `v2-wallet-service/src/bin/relayer_v2.rs`, and `v2-wallet-service/src/bin/cosigner_v2.rs`. The remaining `138` of `144` files in [pin6/pin6-sources.sha256](pin6/pin6-sources.sha256), including `f5w24_prover.rs` and every file under `crates/aspis-core`, `crates/aspis-statement`, `crates/aspis-r1-cost-probe`, `programs/aspis-pool`, and `programs/r1-cost-probe`, remain byte-identical.

## 2. SBF v3 ELFs and Charon and Aeneas reproductions (**measured**)

Both SBF v3 ELFs rebuilt byte-identically from the unified workspace using `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3 --offline -j 3 -- --locked`), and all three Charon and Aeneas extractions rebuilt using the exact tool binaries pinned in [extract/tools.sha256](extract/tools.sha256) with `nightly-2026-09-17`. Every normalised LLBC matched [pin6/pin6-llbc.tsv](pin6/pin6-llbc.tsv) and all twelve emitted `.lean` files matched [pin5/pin5-lean.sha256](pin5/pin5-lean.sha256) byte-for-byte. The `aspis-xtask` dependency graph resolved cleanly offline; compiling `aspis-xtask` itself stopped on two pre-existing `V2-PIN-5R` feature-gate errors in `crates/aspis-statement/src/pool_v1/f5w24_trace.rs` (`super::f5w24_copy` requires `r0`), which was left untouched to preserve the pinned crate.

| Artefact | Size or decls | SHA-256 | Wall (s) | Peak RSS (KiB) | Swaps | Match vs `V2-PIN-5R` |
|---|---:|---|---:|---:|---:|---|
| `aspis_pool.so` | `505,272` B | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | `60.23` | `640,668` | `0` | Byte-identical |
| `aspis_r1_cost_probe_program.so` | `1,761,064` B | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | `44.24` | `636,832` | `0` | Byte-identical |
| `AspisV2` LLBC (Charon) | `1,555` decls | `359128264a90b0ac5381bfa050bcae3e6d5f36da8c8c5ec5a40c6811613b7ae9` | `94.18` | `745,108` | `0` | Byte-identical |
| `AspisV2/Funs.lean` (Aeneas) | `4` modules | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` | `384.94` | `4,957,832` | `0` | Byte-identical |
| `AspisV2Prover` LLBC (Charon) | `1,008` decls | `1b55d446242dbb9280e053455d699126138a78c538e1dee7b2bc1a5f2c755dc5` | `72.54` | `752,764` | `0` | Byte-identical |
| `AspisV2Prover/Funs.lean` (Aeneas) | `4` modules | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` | `596.02` | `4,030,968` | `0` | Byte-identical |
| `AspisV2Pool` LLBC (Charon) | `1,262` decls | `53e5dec26cdcacc5ed186c446abbd4441f6223e99c93de779414ced101f36352` | `95.99` | `811,936` | `0` | Byte-identical |
| `AspisV2Pool/Funs.lean` (Aeneas) | `4` modules | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` | `207.13` | `4,043,488` | `0` | Byte-identical |

Because the twelve emitted `.lean` files are byte-identical to [pin5/pin5-lean.sha256](pin5/pin5-lean.sha256), the Lean `4.36.0-rc2` compilation and zero-`sorry` checks recorded in [V2-PIN-5.md](V2-PIN-5.md) carry over directly without modifying any Lean proof package. Records appear in [pin7/pin7-elf.tsv](pin7/pin7-elf.tsv), [pin7/pin7-llbc.tsv](pin7/pin7-llbc.tsv), and [pin7/pin7-lean.sha256](pin7/pin7-lean.sha256).

## 3. Client builds, test suites, and WebAssembly artefact (**measured**)

All client binaries and the browser WebAssembly bundle built from the unified root workspace with `rustc 1.94.1` (host) and `+stable` (`wasm32-unknown-unknown`, `+simd128,+bulk-memory`), `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, and `--remap-path-prefix`. Path-string scans confirmed zero `/home/`, zero `BUILD_USER`, and zero workspace strings across all six artefacts ([pin7/pin7-wallet.tsv](pin7/pin7-wallet.tsv)).

| Artefact | Bytes | SHA-256 | `/home/` / user / workspace |
|---|---:|---|---|
| `setup_v2` | `1,094,536` | `af9972d789c782ebacbc9b63007d8a62fe5fd11907fe24221eafef977ebb7a5f` | `0 / 0 / 0` |
| `relayer_v2` | `2,234,344` | `3405b8455587ea19a2018ba4372b7b7a23b90c9a8480c5defcb2ff071c232289` | `0 / 0 / 0` |
| `cosigner_v2` | `1,222,832` | `7c0404619b81fb4624993dc853cc102ed538d6ed623d2095c663f9e4e81aeccc` | `0 / 0 / 0` |
| `keeper_v2` | `1,298,992` | `c8be69a8f9e9fa6ffec4942a6872f71e10d6341da31638b3b6182aa80c1a3cfc` | `0 / 0 / 0` |
| `v2_browser_wallet_bg.wasm` | `1,891,715` | `9044fa11cff04b8f67eb74b0df76a2c05be1c64ee8ae8cbef7f12a0bfbb567d5` | `0 / 0 / 0` |
| `v2_browser_wallet.js` | `47,274` | `0c1e089889998b30df31fd3ef274f98a488d0467f7f7cf0f02d47063c4c65972` | `0 / 0 / 0` |

| Suite | Result | Wall (s) | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|
| `v2-wallet-service` release `--bins` (`4` binaries) | PASS | `97.55` | `543,428` | `0` |
| `v2-wallet-service` release tests (`4` H1–H5, `4` keeper, `14` relayer) | `22/22` PASS | `2.47` | `291,744` | `0` |
| `v2-browser-wallet --lib` release tests | `15/15` PASS | `31.25` | `460,080` | `0` |
| `aspis-v2-hardening` release tests | `9/9` PASS | `7.72` | `336,864` | `0` |
| `aspis-v2-indexer` release tests (lockfile seeded from root `Cargo.lock`) | `5/5` PASS | `64.84` | `634,976` | `0` |
| `indexer_v2` release binary build (lockfile seeded from root `Cargo.lock`) | PASS | `1.05` | `201,980` | `0` |
| Node unit suite (`v2-browser-wallet/test/*.test.mjs`) | `18/18` PASS | `0.29` | `51,672` | `0` |
| `v2-browser-wallet` WASM build (`wasm32-unknown-unknown`, `--config` patch) | PASS | `10.03` | `344,520` | `0` |
| `wasm-bindgen 0.2.130` (`--target web --no-typescript`) | PASS | `0.12` | `110,584` | `0` |

The standalone `docs/v2-128/indexer/Cargo.toml` crate has no committed `Cargo.lock`, so running `cargo test --offline` without a lockfile stops on yanked `pin-project-lite 0.2.16/0.2.17`. Seeding a temporary `docs/v2-128/indexer/Cargo.lock` from the unified root `Cargo.lock` lets `aspis-v2-indexer` build and pass offline without changing any tracked indexer file. The `v2_browser_wallet.js` binding file (`47,274` bytes, `0c1e0898...`) matches [pin6/pin6-wallet.tsv](pin6/pin6-wallet.tsv) byte-for-byte. LiteSVM end-to-end and keeper evidence files under `docs/v2-128/pin6/` remain valid for the unchanged ELFs (`48502802...` and `72256713...`); note that local harnesses launching `relayer_v2` or `cosigner_v2` against `http://127.0.0.1` must now pass `"allow_loopback_http": true` in their service JSON configuration because H1 rejects plain HTTP endpoints by default.

## 4. Verification and reproduction

Run the historical `V2-PIN-5` gate and the new `V2-PIN-5R2` gate from the repository root:

```sh
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check7.sh .
```

To rebuild the service binaries, run the unified client tests, and build the browser WebAssembly bundle on `BUILD_HOST`:

```sh
cargo +1.94.1 build -p v2-wallet-service --release --locked --offline -j3 --bins
cargo +1.94.1 test -p v2-wallet-service --release --locked --offline -j3
cargo +1.94.1 test -p v2-browser-wallet --lib --release --locked --offline -j3
cargo +1.94.1 test --manifest-path docs/v2-128/hardening/Cargo.toml --release --offline -j3

cp Cargo.lock /tmp/Cargo.lock.saved
RUSTFLAGS='-C target-feature=+simd128,+bulk-memory' \
  cargo +stable build -p v2-browser-wallet --release --offline -j3 --target wasm32-unknown-unknown --lib \
  --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
mv /tmp/Cargo.lock.saved Cargo.lock
wasm-bindgen --target web --no-typescript --out-dir v2-browser-wallet/web/pkg \
  target/wasm32-unknown-unknown/release/v2_browser_wallet.wasm
```

## 5. Where this comes from

Branch `v2-128-pin5r2`, forked from `archive/128-bit` (`e240101196c`) over base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Manifests and lockfile diff summary live under `docs/v2-128/pin7/`, verified by [pin_check7.sh](pin_check7.sh). Build-host scratch directories, target caches, and temporary lockfiles were deleted after collecting hashes and logs.
