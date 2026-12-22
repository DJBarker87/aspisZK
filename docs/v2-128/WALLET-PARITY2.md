# Aspis V2 multi-threaded browser proving and Rust CLI wallet on `V2-PIN-5`

This note records the second batch of `V2-PIN-5` wallet parity work under `docs/v2-128/wallet/`, adding multi-threaded `SharedArrayBuffer` Web Worker proving with single-threaded fallback to the browser wallet, a Rust CLI width-24 wallet (`wallet_v2`) backed by a persistent witness store, and CPU-throttled mobile-class emulation timings in headless Chromium. Every source change remains inside the reproducible Python overlay under `docs/v2-128/wallet/` targeting pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and pinned `V2-PIN-5` SBF v3 ELFs (`aspis_pool.so` `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` and `aspis_r1_cost_probe_program.so` `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`). On the local worktree, `bash docs/v2-128/pin_check5.sh .` passed 38 of 38 checks.

Target not yet established for the complete Aspis V2 security contract of more than 128 bits of classical attack-work security without grinding within 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. The work described here adds client engineering parity on `V2-PIN-5` and leaves every on-chain program, proof layout, and formal theorem unchanged. Remaining formal, infrastructure, and hardware-testing obligations are listed in Section 5.

All numerical results below are labelled as **measured** (observed directly from release builds, unit tests, headless Chromium 1228, or local signed LiteSVM 0.16.0 JSON-RPC on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes with `-j3`, `--offline`, and zero swap) or **proved** (established by deterministic fixed-seed equivalence checks or source inspection).

## 1. Multi-threaded `SharedArrayBuffer` Web Worker proving

The previous browser prover (`WALLET-PARITY.md`) ran `prove_f5w24_with_nonce_store` sequentially inside one Web Worker. In `f5w24_prover.rs`, all three Merkle commitment sweeps (`commit_c1_f5`, `commit_c2_f5`, and `commit_folded_g`) evaluate independent blocks of `1,024` fibres (`4` subtrees of `256` leaves) into an `8,192`-entry `top_leaves` array (`262,144` bytes). Because each subtree root depends only on the packed polynomial coefficients, the commitment salt seed, and the subtree index, parallelising those three sweeps produces byte-identical proofs across thread counts.

Rather than switching the wallet module to a nightly `-Z build-std` shared-memory WebAssembly binary (which fails to instantiate when `SharedArrayBuffer` is disabled and would force clients without cross-origin isolation to download a second module), the overlay keeps one stable `rustc 1.94.1` WebAssembly binary compiled with `+simd128,+bulk-memory`. `docs/v2-128/wallet/prover_session_patch.rs` is appended to `f5w24_prover.rs` by `wallet_v2_overlay.py` without editing any existing pinned function body. It exposes three stateless subtree evaluators (`c1_subtrees_range_24`, `c2_subtrees_range_24`, and `folded_subtrees_range_24`) backed by a per-worker `WorkerScratch24` cache so each worker allocates its `SharedLoPoints` and `BlockDomainF5` buffers once, together with a three-stage session state machine (`ProverSessionC1`, `ProverSessionC2`, and `ProverSessionFolded`).

On the browser side, `demo_server_v2.py` now sets `Cross-Origin-Opener-Policy: same-origin`, `Cross-Origin-Embedder-Policy: require-corp`, and `Cross-Origin-Resource-Policy: same-origin` by default. Inside `web/flow-worker.js`, `BrowserPaymentSession` allocates a `393,312`-byte `SharedArrayBuffer` holding atomic control words, the `32`-byte salt seed, the `262,144`-byte `top_leaves` output array, and up to `131,072` bytes of packed polynomial coefficients. It spawns `threads - 1` helper workers (`web/prove-subworker.js`) using dynamic `Atomics.add` work-stealing chunks (`16` blocks for `C1`, `32` blocks for `C2`, and `64` subtrees for folded `G`) while the coordinator worker participates on its own WebAssembly instance. The coordinator reserves `(SHA-256(public_statement), seed)` in durable OPFS `nonces.bin` before starting every attempt, verifies the finished `65,372`-byte proof locally with `verify_unobserved`, and shuts down helper workers when proving ends. If `self.crossOriginIsolated` is false, `SharedArrayBuffer` is unavailable, `threads` is `1`, or helper worker creation fails before any nonce is reserved, `flow-worker.js` falls back to the existing single-threaded `BrowserPayment` constructor using the exact same `.wasm` binary. Test-only fixed-seed exports (`bench_single_seeded`, `BenchSeededSession`, and `BenchFixture`) are gated behind the optional `bench-seed` Cargo feature and are absent from the production WebAssembly binary.

### 1.1 Fixed-seed byte-identical check and Chrome scaling (measured)

`docs/v2-128/wallet/test_sab_chrome.py` compiled the `bench-seed` module and executed headless Chromium 1228 (`hardwareConcurrency = 22`) against one live `V2-PIN-5` LiteSVM SOL transfer statement, reusing one `BenchFixture` so every desktop run shared identical `delivery_digest`, statement, trace, and `32`-byte seed (`2a` repeated). All eight desktop runs across `1` (single-threaded fallback), `2`, `4`, and `8` threads produced the exact same `65,372`-byte proof (`8bd5147e48c1defbd9ba531a0423f963e9e4c8cb7bdb2bef415a2b57f6ff03f9`, **proved** byte-identical and accepted by `verify_unobserved`).

| Profile (`test_sab_chrome.py`) | Mode | Threads | Total (ms) | Worker spawn (ms) | `C1` (ms) | `C2` (ms) | Folded (ms) | Proof SHA-256 prefix |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Desktop COOP/COEP, run 1 / run 2 | `single-fallback` | `1` | `8,482.6` / `10,706.2` | `0.0` | — | — | — | `8bd5147e48c1defb` |
| Desktop COOP/COEP, run 1 / run 2 | `sab-mt` | `2` | `5,550.1` / `5,429.9` | `11.2` / `9.4` | `1,847.2` / `1,850.5` | `985.5` / `955.4` | `612.3` / `586.2` | `8bd5147e48c1defb` |
| Desktop COOP/COEP, run 1 / run 2 | `sab-mt` | `4` | `3,337.9` / `3,162.0` | `10.2` / `15.7` | `953.6` / `856.8` | `487.2` / `432.3` | `280.7` / `259.9` | `8bd5147e48c1defb` |
| Desktop COOP/COEP, run 1 / run 2 | `sab-mt` | `8` | `2,560.3` / `2,627.9` | `17.5` / `13.3` | `520.6` / `518.9` | `262.7` / `284.4` | `163.4` / `170.9` | `8bd5147e48c1defb` |
| Non-COOP/COEP origin (`isolated = false`, `hasSab = false`) | `single-fallback` | `1` | `7,452.5` | `0.0` | — | — | — | `ba617acd91903a8b` |

At `8` threads the three parallel commitment sweeps summed to `946.7` ms (run 1) while the remaining `1,613.6` ms went to serial setup, copy-helper construction, `PrunedArityTree::from_top_leaves`, sumcheck, rank guards, opening assembly, and local `verify_unobserved`. Compared against the `8.48` s single-threaded run on the same fixture, `4` threads ran `2.54` to `2.68` times faster and `8` threads ran `3.23` to `3.31` times faster.

### 1.2 Full browser wallet end-to-end verification with COOP/COEP (measured)

Running `docs/v2-128/wallet/v2_wallet_e2e.py` with the production `v2_browser_wallet_bg.wasm`, COOP/COEP headers, `keeper_v2`, `relayer_v2`, and `cosigner_v2` completed in `92.77` s (down from `121.64` s single-threaded in `WALLET-PARITY.md`), with `100,480` KiB peak RSS and zero swap. All eight private payments settled in one atomic `[ASC8, ASQ2]` transaction below `1,299,999` CU with proving times reduced from `6.64–7.44` s (`WALLET-PARITY.md`) to `2.87–3.72` s.

| Operation | Asset | Fee | Proof (s) | Step (s) | On-chain CU | Headroom below `1,299,999` |
|---|---|---:|---:|---:|---:|---:|
| Shield #1 / #2 (`AS2D` v2) | SOL | `0` | — | `0.594` / `0.598` | `738,553` / `740,090` | `559,909` |
| Private transfer (`ASQ2` + X-Wing `ASC8`) | SOL | `37` | `3.721` | `5.312` | `1,237,288` | `62,711` |
| Withdraw to fresh address (`ASQ2`) | SOL | `37` | `2.947` | `4.630` | `1,246,162` | `53,837` |
| Equal withdraw #1 / #2 (`ASQ2`) | SOL | `0` | `3.191` / `3.349` | `4.881` / `4.962` | `1,244,492` / `1,241,570` | `55,507` |
| Private transfer from change (`ASQ2`) | SOL | `0` | `2.870` | `4.460` | `1,238,011` | `61,988` |
| Shield (`AS2D` v2, sponsored 2-signer) | SPL | `0` | — | `0.643` | `744,111` | `555,888` |
| Private transfer (`ASQ2` + X-Wing `ASC8`) | SPL | `37` | `3.315` | `4.890` | `1,250,110` | `49,889` |
| Withdraw (`ASQ2`) | SPL | `37` | `3.117` | `4.759` | `1,262,392` | `37,607` |
| Withdraw (`ASQ2`) | SPL | `0` | `3.574` | `5.216` | `1,250,666` | `49,333` |

All privacy and accounting checks passed: fresh-device rescan recovered `[800, 763, 650, 563]` (`2.776 SOL`) and Wallet 3 (`0.750 SOL`) in `1.332` s, OPFS isolation passed (`hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, `encRows = 31`), `40/40` receipts had `0` secret leaks, `176/176` relayer transactions (`8` fund, `160` upload/close, `8` verify) had `0` user public-key leaks, and both vaults reconciled identically (`4,084,890,880` lamports for SOL and `634,000` raw units for SPL).

## 2. Rust CLI width-24 wallet (`wallet_v2`)

`docs/v2-128/wallet/src/bin/wallet_v2.rs` adds a native Rust CLI wallet inside `v2-browser-wallet` reusing `note_format_v2`, `envelope_v2`, `pq_address_v2`, `local_payment_v2`, `received_v2`, `balance_summary_v2`, and `aspis-pq-notes` directly with zero duplicated cryptographic code and zero new dependencies. Key derivation calls `derive_identity_key_24`, `derive_change_key_from_account_seed`, and `derive_xwing_key_from_account_seed` from a `32`-byte account seed, matching `flow_identity_from_seed` in the browser wallet byte for byte.

The wallet stores state inside a `0o700` directory with `0o600` files guarded by an exclusive POSIX `flock` lock: `identity.json` (zeroised in memory on drop), `witness-store.bin` (`ASW2` v1 magic, version byte, zero reserved bytes, domain-separated SHA-256 checksum over `aspis:v2:cli-witness-store:w24:v1`, identity/pool/mint/domain/genesis binding, atomic temp-write plus `fsync` plus rename, recovered notes stored without `nullifier_key`, and pending withdrawal change salts encrypted with `opfs_seal_bytes`), and `nonces.bin` (`ASNS` v1 append-only log reserving `(SHA-256(public_statement), seed)` with `fsync` before every prover attempt). It never prints secret material or `rpc_url` (supporting `--rpc @path`).

Supported commands are `init`, `address`, `balance` (offline read after checksum validation), `scan` (bulk `getProgramAccounts` for all `8` `ASPF24L1` v3 lanes and all `ASNF24V1` markers, incremental `getSignaturesForAddress` cursor, `ASC8` v2 carrier decoding, X-Wing and symmetric decryption, full forest reconstruction checking all `8` lane leaf counts and roots against the finalised snapshot, and Q6 A duplicate-nullifier grouping), `deposit` (direct native SOL or sponsored `2`-signer SPL via `cosigner_v2`), `transfer` (private X-Wing transfer via `relayer_v2`, local `verify_unobserved`, and on-chain `verify_settlement_24`), and `withdraw` (public withdrawal refusing the pool vault and fee payout address, checking rent minimum for empty SOL accounts and mint equality for SPL accounts, and persisting encrypted pending change salts until settlement).

`docs/v2-128/wallet/test_cli_wallet_v2.py` exercised `wallet_v2` against signed LiteSVM with `relayer_v2`, `cosigner_v2`, and `keeper_v2` (`34.34` s wall time, `42,748` KiB peak RSS, zero swap):

| Pool | `deposit` (`AS2D` v2) CU / time | `transfer` fee `37` proof / CU | `withdraw` fee `37` proof / CU | Final Wallet A / B | Vault reconciled | `nonces.bin` delta |
|---|---:|---:|---:|---|---:|---:|
| SOL (direct) | `738,581` / `0.138` s | `5.176` s / `1,245,255` | `5.223` s / `1,243,114` | `563` / `163` | `734,890,880` lamports | `+64` B |
| SPL (sponsored) | `747,151` / `0.210` s | `5.851` s / `1,249,792` | `5.843` s / `1,261,280` | `563` / `163` | `734,000` raw | `+64` B |

All negative and privacy checks passed: corrupt checksum, bad magic, and truncated `witness-store.bin` failed closed with the file left unchanged; vault and payout withdrawal destinations were refused; `witness-store.bin` contained zero `nullifier_key` strings; `pending_changes` cleared after withdrawal settlement; and zero secret or `rpc_url` values appeared in stdout or stderr.

## 3. Phone-class emulation measurements (labelled as emulation)

Testing CDP `Emulation.setCPUThrottlingRate` on headless Chromium 1228 showed that page-level throttling does not propagate to dedicated Web Workers: a pure-JS worker loop ran in `928.25` ms unthrottled and `923.29` ms with `4×` page throttling, and attaching directly to the worker target via `Target.setAutoAttach` returned CDP error `-32000: Operation is only supported for pages, not workers`. Consistent with that limitation, the CDP `4×` and `6×` runs recorded in `v2-sab-chrome-evidence.json` executed unthrottled inside workers (`9,897.9` ms and `7,438.4` ms at `t=1`; `3,222.7` ms and `3,281.3` ms at `t=4`) and produced identical `65,372`-byte proofs between `t=1` and `t=4` for each fixture.

To obtain actual throttling across Web Workers, we launched headless Chromium inside `systemd-run --user --scope` with OS-level cgroup CPU quotas (`v2-mobile-emul-evidence.json`). This is **OS cgroup CPU-quota emulation** on x86_64 (`BUILD_HOST`), not a measurement on physical mobile ARM silicon: it does not model mobile memory bandwidth, thermal throttling, big.LITTLE scheduling, or iOS WebKit behaviour.

| Emulation scope (`BUILD_HOST`, Chromium 1228) | Mode | Threads | Total (ms) | `C1` (ms) | `C2` (ms) | Folded (ms) | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| `CPUQuota=25%` (`0.25` core) | `single-fallback` | `1` | `33,911.6` | — | — | — | `4.00×` slower than `8,482.6` ms desktop `t=1` |
| `CPUQuota=100%` (`1.00` core total) | `sab-mt` | `4` | `8,561.0` | `3,313.5` | `1,785.4` | `1,063.2` | `3.96×` faster than `25%` `t=1` (serial sections receive up to `100%` of one host core) |

## 4. Built artefacts and test summary (measured)

All binaries were built on `BUILD_HOST` with `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, and `RUSTFLAGS` path remapping inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes with zero swap. `Cargo.lock` remained unchanged.

| Artefact | Bytes | SHA-256 | `/home/` | `BUILD_USER` | Workspace strings |
|---|---:|---|---:|---:|---:|
| `wallet_v2` | `2,820,728` | `c68f7f3f86876fa793d7c033f1d015908203e11f79cba310124fa5fad2cdb746` | `0` | `0` | `0` |
| `keeper_v2` | `1,288,112` | `e14d8d5629fd7313f769a2e78a2b4c0c4e184e3641afc820d6a8b7f2dac86f04` | `0` | `0` | `0` |
| `relayer_v2` | `2,226,664` | `9e4569ae8ad8921723fc2b2f7f32375ae54077923f9115cc7d66444d6fa1dcfa` | `0` | `0` | `0` |
| `cosigner_v2` | `1,207,176` | `cb2aed4474815d0f48c197e996415bbfc3c69174041994b27a02cc225e889e4f` | `0` | `0` | `0` |
| `setup_v2` | `1,098,792` | `f919a9f1a1eec9c78fe289d9d1bdbf4bd408edda28751f34d8d1f2a42118f968` | `0` | `0` | `0` |
| `v2_browser_wallet_bg.wasm` | `2,043,582` | `594aaf5c02ed4fb036137cc054b56146a2609e4c6910af67b17240f162a2ba21` | `0` | `0` | `0` |
| `v2_browser_wallet.js` | `56,481` | `a46dc30be845c01a120e5a1d14898835d39f8e0f07d745be9c70cf3db5b20f66` | `0` | `0` | `0` |

| Suite | Result | Wall time | Peak RSS | Swaps |
|---|---|---:|---:|---:|
| WASM prod release build (`+simd128,+bulk-memory`) | PASS (`2,043,582` B) | `23.44` s | `668,480` KiB | `0` |
| WASM `bench-seed` build | PASS | `3.22` s | `354,468` KiB | `0` |
| `wallet_v2` release build | PASS (`2,820,728` B) | `3.24` s | `325,236` KiB | `0` |
| `v2-browser-wallet --lib` (release) | `15/15` PASS | `1.79` s | `293,368` KiB | `0` |
| `v2-wallet-service --bins` (release) | PASS | `40.89` s | `480,276` KiB | `0` |
| Assembled Node unit tests (`test/*.test.mjs`) | `18/18` PASS | `0.12` s | — | `0` |
| `test_sab_chrome.py` ([v2-sab-chrome-evidence.json](wallet/v2-sab-chrome-evidence.json)) | PASS (byte-identical `t=1,2,4,8` + fallback) | `78.63` s | `90,708` KiB | `0` |
| `test_cli_wallet_v2.py` ([v2-cli-evidence.json](wallet/v2-cli-evidence.json)) | PASS (SOL + SPL + corrupt/refusal) | `34.34` s | `42,748` KiB | `0` |
| `v2_wallet_e2e.py` with COOP/COEP + SAB ([v2-wallet-e2e-sab-evidence.json](wallet/v2-wallet-e2e-sab-evidence.json)) | PASS (peak `1,262,392` CU, `40/40` receipts, `176/176` txs) | `92.77` s | `100,480` KiB | `0` |

## 5. What remains

Items remaining open after this branch are promotion of the `docs/v2-128/` overlays into root Cargo workspace crates (handled by a separate relocation task), testing on physical iOS and Android phones plus QR camera test-kit updates, production infrastructure (TLS, per-IP reverse-proxy rate limiting, monitoring alerts on `relayer_v2` and `keeper_v2` `/health` endpoints, immutable registry deployment scripts, and rent-recovery sizing for `V2-PIN-5`), live Solana devnet validation once sBPF v3 and SIMD-0385 Transaction V1 are active, an independent security audit, and the open formal-proof obligations listed in [V2-PIN-5.md](V2-PIN-5.md) and [README.md](README.md).

## 6. Where this comes from

Branch `v2-128-wallet2` (fast-forwarded from `v2-128-walletpar` `8f8b5fae450` over pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`), adding `docs/v2-128/wallet/prover_session_patch.rs`, `docs/v2-128/wallet/web/prove-subworker.js`, `docs/v2-128/wallet/src/bin/wallet_v2.rs`, `docs/v2-128/wallet/test_sab_chrome.py`, and `docs/v2-128/wallet/test_cli_wallet_v2.py`, with redacted evidence in [v2-sab-chrome-evidence.json](wallet/v2-sab-chrome-evidence.json), [v2-mobile-emul-evidence.json](wallet/v2-mobile-emul-evidence.json), [v2-cli-evidence.json](wallet/v2-cli-evidence.json), and [v2-wallet-e2e-sab-evidence.json](wallet/v2-wallet-e2e-sab-evidence.json). Build-host scratch output was removed after collecting the measured artefacts.
