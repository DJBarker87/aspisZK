# Aspis V2 wallet parity on `V2-PIN-5`

This note records the completion of the width-24 periodic checkpoint keeper (`keeper_v2`) and persistent hourly relayer rate-limit window under `docs/v2-128/wallet/`, alongside a complete end-to-end verification of the `V2-PIN-5` browser wallet, X-Wing note encryption and scanning, spend relayer, standalone deposit cosigner, and checkpoint keeper against local signed LiteSVM. Every source change stays inside the reproducible Python overlay under `docs/v2-128/wallet/` targeting pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and pinned `V2-PIN-5` SBF v3 ELFs (`aspis_pool.so` `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` and `aspis_r1_cost_probe_program.so` `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`). On the local worktree, `bash docs/v2-128/pin_check5.sh .` passed 38 of 38 checks.

Target not yet established for the complete Aspis V2 security contract of more than 128 bits of classical attack-work security without grinding within 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. The work reported here closes operational client parity items on `V2-PIN-5` and does not modify any on-chain program, proof format, or formal theorem. Remaining formal and deployment obligations are listed in Section 5.

All figures below are labelled as **measured** (observed directly from release compilation, unit suites, headless Chromium, or local signed LiteSVM 0.16.0 JSON-RPC on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes with `-j3`, `--offline`, and zero swap) or **proved** (established by deterministic unit tests or source inspection).

## 1. What was already running on `V2-PIN-5`

Before this change, items (1) to (3) of the wallet parity sequence already ran under `docs/v2-128/wallet/` on `V2-PIN-5` (Option B3 explicit occupancy bit and Option D1 parallel output-salt squeezes, documented in [V2-PIN-5.md](V2-PIN-5.md) Section 6 and [WALLET-PIN3.md](WALLET-PIN3.md)):

1. The browser wallet runs the pinned `V2-PIN-5` Circle STARK prover (`prove_f5w24_with_nonce_store`, with CSPRNG seeding, unbiased rejection sampling, private rank guard, and OPFS durable nonce reservation) in a Web Worker compiled to WebAssembly with `+simd128,+bulk-memory`. It handles native SOL and legacy SPL deposits, private transfers, and withdrawals in one atomic settlement transaction after proof staging.
2. Note scanning and X-Wing post-quantum encryption for width-24 notes run through `src/pq_address_v2.rs`, `src/envelope_v2.rs`, `src/balance_v2.rs`, `src/received_v2.rs`, `src/balance_summary_v2.rs`, and `web/balance.js`. The overlay reuses `dupnf.js`, `progress.js`, `qr-scan.js`, `ui.css`, `preview.js`, `pq-address.js`, `provider-test.js`, `worker.js`, and `vendor/` directly from `demo-solflare-browser/web/` and reuses `aspis-pq-notes` for X-Wing and symmetric change-key derivation while domain-separating the wallet sign-in message and HKDF salt (`aspis-wallet-seed-v2`) from V1.
3. The spend relayer (`relayer_v2`) and standalone sponsored-deposit cosigner (`cosigner_v2`) execute proof staging, preflight verification, B1 nullifier-marker checks, crash recovery sweeps, cross-process persistent cosigner limits (`R1` to `R4`, `R6`), deposit-race cleanup (`F1`), and atomic `(lane_id, expected_leaf_index)` reservation (`F2`).

## 2. Changes added in this branch

Two parity items remained open in [PARITY.md](PARITY.md), [RELAYER.md](RELAYER.md), and [WALLET-PIN3.md](WALLET-PIN3.md) and are closed here inside `docs/v2-128/wallet/` without modifying any pinned release source or V1 crate:

1. **Width-24 periodic checkpoint keeper (`service/src/bin/keeper_v2.rs`).** The new `keeper_v2` binary models the safety checks of the V1 checkpoint operator (`crates/aspis-pool-wallet-v1/src/lane_forest_checkpoint_operator_v2.rs`) for `V2-PIN-5` (`ASM8` v4 master, `ASPF24L1` v3 lanes, `ASPF24C3` checkpoints, and `AS2C`). It offers `once <config.json>` for single reconciliation ticks and `run <config.json>` for continuous polling with signal-handled shutdown and an optional loopback `GET /health` endpoint exposing tick, finalised, no-progress, superseded, expired, error, sequence, CU, and pending fields. It never prints key material or `rpc_url`. Every check matches its V1 counterpart: non-default fee payer (`:804-806`), optional genesis-hash pin, coherent finalised master and eight-lane `getMultipleAccounts` snapshot with owner, non-executable, PDA, bump, version, and lane-mask validation (`:542-585`), no-lane-regression (`:587-593`), skip-if-no-progress while still creating checkpoint 0 when `!has_checkpoint` (`:602-608`, matching `setup_v2.rs:542`), `SetComputeUnitLimit(1_299_999)` with optional capped `SetComputeUnitPrice` (`<= 100,000` lamports), exact Ed25519 signature verification before `simulateTransaction` (`sigVerify: true`, matching strict validators and LiteSVM) and before journaling (`:655-674`, `:866-874`), a durable `ASJ24V1` journal with `0o700` directory, `0o600` file, exclusive POSIX `flock`, and domain-separated SHA-256 integrity checksum (`:167-514`), verbatim replay of `Signed` records without re-signing (`:813-840`), `Superseded` and `Expired` recovery when another operator advances the sequence or a blockhash expires, and finalised post-state authentication covering `master_static_binding`, `has_checkpoint`, `next_checkpoint_sequence`, checkpoint PDA, bump byte at offset 184, `lane_sequences`, and recomputed `global_root` (`:676-736`).
2. **Persistent relayer hourly submit and spend window (`service/src/bin/relayer_v2.rs`, `service/src/lib.rs`).** `service/src/lib.rs` exports `file_lock::FileLockGuard` so `cosigner_v2`, `relayer_v2`, and `keeper_v2` share the same advisory lock implementation. `relayer_v2` now persists `LimitWindow` (`window_start_ms`, `submits`, and `start_funding_total`) to `recovery_dir/submit-window.json` (or explicit `submit_state_path`) using `0o600` `durable_write` inside a `0o700` directory guarded by `flock`, so restarting `relayer_v2` no longer resets `submit_per_hour` or `spend_lamports_per_hour`. Corrupt state files and unsupported versions fail closed at startup.
3. **Optional `keeper_v2` integration in `demo_server_v2.py` and `v2_wallet_e2e.py`.** When `keeper_binary` is supplied in the server config, `demo_server_v2.py` invokes `keeper_v2 once` with a `0o600` config and durable journal instead of `setup_v2 checkpoint`, keeping `setup_v2` as the fallback. `v2_wallet_e2e.py` passes `keeper_binary` automatically when `keeper_v2` is present in `BIN_DIR`. Three stale `V2-PIN-4` comments in `wallet_v2_overlay.py`, `src/browser_payment_v2.rs`, and `web/flow-worker.js` were updated to `V2-PIN-5`.
4. **Live LiteSVM test suite (`test_keeper_v2.py`).** Exercises `keeper_v2` on both native SOL and legacy SPL pools (`no_progress`, one-shot `AS2C` checkpoint 1 after `AS2D` v2 deposit, repeated `no_progress`, genesis-hash mismatch, corrupt journal, daemon `run` mode auto-publishing checkpoint 2 after a new deposit with `/health` verification, `0o700`/`0o600` permissions, and zero secret or `rpc_url` leaks) and tests `relayer_v2` persistent `submit_per_hour` enforcement (`HTTP 429` across restart and non-zero exit on corrupt JSON).

## 3. Built artefacts and path-string audit (measured)

All artefacts were built in a fresh sibling directory on `BUILD_HOST` with `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, and `RUSTFLAGS` remapping `$HOME` to `BUILD_HOME` and workspace paths to `/aspis-v2`. Every build ran inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with zero swap.

| Artefact | Bytes | SHA-256 | `/home/` | `BUILD_USER` | Workspace strings |
|---|---:|---|---:|---:|---:|
| `keeper_v2` | `1,292,952` | `a5de91cb8864f9e82dbf81943aee054d296f036852ebb2d163be9c8c207f0ba9` | `0` | `0` | `0` |
| `relayer_v2` | `2,222,240` | `e04f58dd9549d0264973e09db2e88c086551ac5f4a636ebf4155349c1ec15498` | `0` | `0` | `0` |
| `cosigner_v2` | `1,207,912` | `56731124f8e44655c1fe532d7123ffd9e811ed888f1b1d8d1eacd6fa68f53aa8` | `0` | `0` | `0` |
| `setup_v2` | `1,099,792` | `23d8999add37d89a9e352414a66ff629ddb55131f16241b3a36eec456aa32fb5` | `0` | `0` | `0` |
| `v2_browser_wallet_bg.wasm` | `1,884,291` | `ee7cc3fc46001317346c47196a8f27546931b99fe825dfaca137d6a456cd3f31` | `0` | `0` | `0` |
| `v2_browser_wallet.js` | `47,323` | `4bb559e5bbdeba255ab69b59d9a2c94e29d203480bdc1e2fd352e2a8bb9a4a3a` | `0` | `0` | `0` |

## 4. Measured verification results

Every test ran on `BUILD_HOST` with throwaway keys and local LiteSVM 0.16.0 (`sigverify = true`, `1,299,999`-CU budget, `262,144`-byte heap), zero deployments, and zero network transactions.

| Suite | Result | Wall time | Peak RSS | Swaps |
|---|---|---:|---:|---:|
| Node unit tests (`deposit-reconcile`, `dupnf`, `ordinary`, `poll-status`) | `18/18` PASS | `0.11` s | — | `0` |
| `v2-wallet-service --bins` (`keeper_v2` `4/4`, `relayer_v2` `14/14`) | `18/18` PASS | `1.37` s | `248,992` KiB | `0` |
| `keeper_v2` rebuild and unit test after `sigVerify: true` reorder | `4/4` PASS | `1.01` s | `249,724` KiB | `0` |
| `v2-browser-wallet --lib` (release) | `15/15` PASS | `32.36` s | `462,932` KiB | `0` |
| WASM release build (`+simd128,+bulk-memory`, `wasm-bindgen 0.2.130`) | PASS (`1,884,291` B) | `57.26` s | `632,176` KiB | `0` |
| `test_keeper_v2.py` ([v2-keeper-evidence.json](wallet/v2-keeper-evidence.json)) | PASS (SOL + SPL + persist) | `6.26` s | `34,808` KiB | `0` |
| `v2_wallet_e2e.py` with `keeper_v2` ([v2-wallet-e2e-evidence.json](wallet/v2-wallet-e2e-evidence.json)) | PASS (peak `1,258,947` CU, `40/40` receipts, `176/176` txs) | `121.64` s | `97,932` KiB | `0` |

### 4.1 `keeper_v2` and persistent relayer limiter (measured)

In `test_keeper_v2.py`, `keeper_v2` skipped unchanged pools (`no_progress` at `next_sequence = 1`), published checkpoint 1 after one `AS2D` v2 deposit (`267,189` CU for SOL and `267,176` CU for SPL), rejected a mismatched genesis hash and a corrupted `ASJ24V1` journal with state unchanged, and in daemon `run` mode automatically detected a second deposit and finalised checkpoint 2 (`265,688` CU for SOL and `268,687` CU for SPL, `/health` reporting `total_finalized = 1`, `total_no_progress = 1`, `total_errors = 0`, `pending = false`). Journal directories had mode `0o700`, journal files had mode `0o600`, and both pools had `0` `rpc_url` or payer-key leaks. During `v2_wallet_e2e.py`, `demo_server_v2.py` wrote `0o600` journals for both pools (`14,132` bytes for SOL and `8,644` bytes for SPL).

In the `relayer_v2` restart test, pre-seeding an exhausted `submit_per_hour = 1` window caused `relayer_v2` to reject a bogus `POST /submit/async` request with `HTTP 429` immediately after boot (`0o700` directory, `0o600` file), and corrupting `submit-window.json` caused a non-zero exit at startup.

### 4.2 End-to-end browser wallet timings and compute units (measured)

All private payments in `v2_wallet_e2e.py` generated a `65,372`-byte `V2-PIN-5` Circle STARK proof inside the single-threaded headless Chromium WebAssembly worker and settled in one atomic `[ASC8, ASQ2]` transaction below `1,299,999` CU.

| Operation | Asset | Fee | Proof (s) | Step (s) | On-chain CU | Headroom below `1,299,999` |
|---|---|---:|---:|---:|---:|---:|
| Setup `AS2I` / `AS2D` peak / `AS2C` | SOL | `0` | — | — | `93,240` / `750,716` / `265,639` | `549,283` |
| Shield #1 / #2 (`AS2D` v2) | SOL | `0` | — | `0.587` / `0.539` | `741,597` / `744,528` | `555,471` |
| Private transfer (`ASQ2` + X-Wing `ASC8`) | SOL | `37` | `7.170` | `8.748` | `1,245,217` | `54,782` |
| Withdraw to fresh address (`ASQ2`) | SOL | `37` | `6.804` | `8.447` | `1,245,825` | `54,174` |
| Equal withdraw #1 / #2 (`ASQ2`) | SOL | `0` | `6.923` / `6.669` | `8.599` / `8.305` | `1,243,366` / `1,244,443` | `55,556` |
| Private transfer from change (`ASQ2`) | SOL | `0` | `6.643` | `8.232` | `1,242,877` | `57,122` |
| Setup `AS2I` / `AS2D` peak / `AS2C` | SPL | `0` | — | — | `96,474` / `753,790` / `265,624` | `546,209` |
| Shield (`AS2D` v2, sponsored 2-signer) | SPL | `0` | — | `0.682` | `744,140` | `555,859` |
| Private transfer (`ASQ2` + X-Wing `ASC8`) | SPL | `37` | `7.435` | `9.014` | `1,251,239` | `48,760` |
| Withdraw (`ASQ2`) | SPL | `37` | `7.121` | `8.747` | `1,258,947` | `41,052` |
| Withdraw (`ASQ2`) | SPL | `0` | `7.162` | `8.796` | `1,251,490` | `48,509` |

Fresh-device rescan recovered `[800, 763, 650, 563]` (`2.776 SOL`) and Wallet 3 (`0.750 SOL`) in `1.317` s. OPFS isolation passed (`hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, `encRows = 31`). All `40/40` receipts had `0` secret leaks, all `176/176` relayer transactions (`8` fund, `160` upload/close, `8` verify) had `0` user public-key leaks, and vault balances reconciled identically (`4,084,890,880` lamports for SOL including `890,880` rent minimum, and `634,000` raw units for SPL).

## 5. What remains

All four items listed in the parity sequence now run end to end on `V2-PIN-5` against local signed LiteSVM. Parity and production items that remain open are:

- Multi-threaded `SharedArrayBuffer` Web Worker proving (behind COOP/COEP headers) for lower browser and mobile proving latency, plus mobile phone timing and QR test-kit updates.
- Promotion of the `docs/v2-128/` Python overlay crates and programs into first-class root Cargo workspace crates, plus removal of legacy V1 dispatch arms on the production pin.
- A Rust CLI width-24 wallet and durable witness store replacing the V1 `aspis-pool-wallet-v1` CLI client.
- Production deployment infrastructure: TLS termination, reverse-proxy per-IP rate limiting, monitoring alerts on `relayer_v2` `GET /health` `retained_orphans` and `keeper_v2` `GET /health` `total_errors`/`pending`, immutable registry deployment scripts, and updated rent-recovery scripts for `V2-PIN-5` sizes.
- Live Solana devnet testing with Solflare and hardware wallets once sBPF v3 and SIMD-0385 Transaction V1 are active on devnet, followed by an independent security audit and the remaining formal-proof items recorded in [V2-PIN-5.md](V2-PIN-5.md) and [README.md](README.md).

## 6. Where this comes from

Branch `v2-128-walletpar` over pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via `docs/v2-128/wallet/prepare_v2_wallet.sh`, adding `docs/v2-128/wallet/service/src/bin/keeper_v2.rs`, `docs/v2-128/wallet/test_keeper_v2.py`, and persistent `LimitWindow` storage in `docs/v2-128/wallet/service/src/bin/relayer_v2.rs`, with redacted evidence in [v2-keeper-evidence.json](wallet/v2-keeper-evidence.json) and [v2-wallet-e2e-evidence.json](wallet/v2-wallet-e2e-evidence.json). Build-host scratch targets were removed after collecting the measured outputs.
