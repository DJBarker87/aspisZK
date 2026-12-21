# Independent Audit of the Hardened Aspis V2 Relayer and Cosigner (`V2-PIN-2`)

## Verdict: ACCEPT-WITH-SCOPE

We assign the verdict **ACCEPT-WITH-SCOPE** to the hardened Aspis V2 relayer and standalone cosigner overlay merged into `128-bit` at commit `b5ff02e27bd` (hardening commit `edb3f9ca695`, documented in [RELAYER.md](RELAYER.md) and implemented under `docs/v2-128/wallet/`).

Independent reconstruction from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in a fresh sibling workspace on `BUILD_HOST`, clean release compilation of all binaries and the WebAssembly bundle, independent re-execution of `run_suite_a.py`, `run_suite_b.py`, and `test_relayer_hardening.py`, and five new adversarial attack campaigns confirm that all six defects `W1` through `W6` from [REFEREE-WALLET2.md](REFEREE-WALLET2.md) are resolved for single-process local LiteSVM operation with zero critical or high-severity defects. Across all five `SIGKILL` stage boundaries we tested, startup recovery closed every staging account and returned 100% of staging rent with zero leftover `.base` records and zero secret leakage beyond the ephemeral staging key material needed to close accounts.

Acceptance carries explicit pre-deployment scope conditions for multi-process or restart-tolerant public operation. Our new attacks identified two medium-severity operational defects (`R1` and `R2`) and four low-severity defects (`R3` through `R6`): `CosignLimiter` keeps hourly spend and per-ATA reservations solely in process RAM, allowing restarts (`2.2x` cap over four restarts) and multi-process replicas (`1.65x` cap across three instances) to bypass both limits (`R1`); `sweep_orphan_staging` runs once at startup with no background retry loop, leaving `478,213,200` lamports stranded after an RPC outage at boot until a manual second restart (`R2`); a `SIGKILL` after Stage-3 finalisation misclassifies the settled payment as `"unknown"` with `closed_on_failure = true` even when `status/{id}.json` already holds the finalised verify signature (`R3`); `preflight_submission` runs RPC queries and full host STARK verification (`13.25` ms) before `submit_per_hour` rate limiting, while `demo_server_v2.py` returns HTTP `500` on oversized `72,001`-byte bodies (`R4`); the native binaries built as documented embed `21` to `153` host and workspace path strings and differ in hash across sibling directories, while [WALLET.md](WALLET.md) retains a stale WASM hash (`R5`); and `recovery_dir` and `recovery_dir/status` are created with mode `0o775` rather than `0o700` (`R6`).

**Security objective status: Target not yet established.** The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) the sum of the STARK and interactive oracle proof error terms gives `133.546341` bits per submission without grinding, [ZK128.md](ZK128.md) bounds single-proof statistical distance below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, and SHA-256 binding sits at the generic `2^128` birthday scale. Establishing the complete contract for the compiled on-chain path still requires accepted-run refinement of `AspisV2/Funs.lean` (`d43f8547`) to the soundness model, prover refinement of `AspisV2Prover/Funs.lean` (`4dced9af`) to the privacy model, Pool funds-preservation refinement of `AspisV2Pool/Funs.lean` (`19acebaa`), a multi-session campaign bound covering shared hash logs and binding assumptions, migration of the wallet to `V2-PIN-3` salt derivation (`FAERIE-V2.md`), remediation of `R1` through `R6` before public exposure, and correspondence across the Solana runtime, SBF compiler, and settlement boundary.

Throughout this report we label quantities as **measured** (observed directly from our fresh sibling-workspace rebuild, unit tests, suite re-runs, and adversarial scripts on `BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, throwaway keys, and local `LiteSVM 0.16.0` JSON-RPC) or **proved** (established by deterministic unit tests or direct source inspection). Both `bash docs/v2-128/pin_check2.sh .` (`33 passed, 0 failed`) and `bash docs/v2-128/pin_check.sh .` (`28 passed, 0 failed`) passed against the pinned `V2-PIN-2` Pool ELF (`af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`) and Verifier ELF (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`).

## 1. Independent Rebuild and Baseline Suite Re-Runs (Measured)

We cloned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` into a new sibling directory on `BUILD_HOST`, synchronised `docs/v2-128/`, ran `docs/v2-128/wallet/prepare_v2_wallet.sh` (all intermediate file hashes passed), compiled all artefacts under `6G/8G` scopes with zero swap, and re-ran every baseline unit and live suite:

| Target | Result (measured) | Wall time | Peak RSS | Swaps |
|---|---|---:|---:|---:|
| `cargo +1.94.1 test --release --offline -j3 --bin relayer_v2` | `6/6` PASS (`d1_d8`, `d4`, `w1`, `w2`, `w3`, `w4`) | `1:03.52` | `541,100` KiB | `0` |
| `cargo +1.94.1 build --release --offline -j3 --bins` | PASS (`relayer_v2`, `cosigner_v2`, `setup_v2`) | `1.98` s | `268,492` KiB | `0` |
| WASM build (`rustc 1.94.1`, `wasm-bindgen 0.2.130`, `$HOME` then `$SRC`) | PASS (`1,879,362` B, `0` host/workspace path leaks) | `56.62` s | `637,704` KiB | `0` |
| Node unit suite (`dupnf`, `ordinary`, `poll-status`) | `14/14` PASS | `0.12` s | — | `0` |
| `run_suite_a.py` (original `REFEREE-WALLET2` Suite A, fresh ports) | PASS (`0` leaks across `16` secrets, `11` hostile `AS2D`, `orig_d1 = 404`, `hasV1 = false`) | `48.91` s | `98,240` KiB | `0` |
| `run_suite_b.py` (Attack `(a)` on `cosigner_v2`, Attack `(d)` on `relayer_v2`) | PASS (`A11`, `A12`, `A17`, `A18`, `D-2`–`D-5` blocked; `D8` `200` finalised; `0` lamports lost) | `6.79` s | `39,064` KiB | `0` |
| `test_relayer_hardening.py` (real Chrome proofs for `W2`/`W3`, plus `W1`/`W6`) | PASS (`0` orphaned lamports on Stage-1 `SIGKILL`, `[200, 409]` concurrent dup, `1,247,442` CU settle) | `25.24` s | `96,708` KiB | `0` |
| Independent adversarial suite (`referee_relayer_attacks.py`, Attacks 1–4) | PASS (`0` crashes, all findings measured below) | `1:25.90` | `97,680` KiB | `0` |

## 2. Independent Adversarial Attack Results (Measured)

### 2.1 Attack 1: Concurrent Cosign Bursts Across Processes and Restarts

We tested `cosigner_v2` against `cosign_spend_lamports_per_hour = 200,000` with `110,000`-lamport SPL deposit transactions (`10,000` base fee plus `100,000` priority fee at `1,000,000` CU limit) and against a `1`-unit `tiny_ata` (`1,000` raw tokens):

1. **Single-process 10-thread simultaneous burst (`1a`).** Ten threads synchronised on a barrier hit one `cosigner_v2` instance simultaneously. `CosignLimiter`'s `gate` mutex admitted exactly `1` request (`HTTP 200`) and rejected `9` (`HTTP 429`). Within a single running process, the TOCTOU spend-cap race from `W1` is closed.
2. **Cross-restart spend-cap and `tiny_ata` bypass (`1b`).** Across `4` sequential restarts of `cosigner_v2` under `cap = 200,000`, each fresh process accepted `1` `110,000`-lamport request (`HTTP 200`) and rejected the second (`HTTP 429`). Broadcasting all `4` collected cosignatures finalised `4/4` on LiteSVM and debited **`440,000` lamports (`2.2x` the `200,000` cap)**. Under a `10,000,000` cap across `3` restarts, the same `1`-unit `tiny_ata` received `[200, 200, 200]` (`3` cosignatures for one unit). This establishes Defect **`R1`**.
3. **Cross-process concurrent burst (`1c`).** Three `cosigner_v2` processes sharing `deposit_sponsor_key_path` (`cap = 200,000` each) received simultaneous requests across a barrier and returned `[200, 200, 200]`. Broadcasting all `3` finalised `3/3` and debited **`330,000` lamports (`1.65x` cap)**. The `1`-unit `tiny_ata` likewise received `[200, 200, 200]` across the three processes. This confirms Defect **`R1`** for multi-replica deployments.

### 2.2 Attack 2: `SIGKILL` at Every Stage Boundary and Startup Sweep with RPC Down

Using fresh Chrome-generated valid `67,023`-byte `AS2REL01` withdrawal proofs routed through a deterministic RPC interceptor proxy, we delivered `SIGKILL` at five stage boundaries beyond `test_relayer_hardening.py`'s Stage-1 test and tested startup recovery under an RPC outage:

| Scenario | Kill point | Leftover `.base` after restart | Staging & base accounts after restart | Lamports swept / net delta | Status after restart (`GET /status/{id}`) | Finding |
|---|---|---:|---|---:|---|---|
| `2a` | After `.base` write, before Stage-1 `fund` tx | `0` | `[null, null, null]` | `0` swept / `0` net delta | `unknown`, `closed_on_failure: true` | Clean |
| `2b` | Mid-Stage-2 (after `5/19` upload chunks) | `0` | `[null, null, null]` | `478,168,200` / `45,000` fees | `unknown`, `closed_on_failure: true` | Clean |
| `2c` | Stage-2/3 boundary (after `19/19` uploads, before `ASQ2`) | `0` | `[null, null, null]` | `478,098,200` / `115,000` fees | `unknown`, `closed_on_failure: true` | Clean |
| `2d` | Stage-3/4 boundary (after `ASQ2` finalised `1,249,338` CU, before Stage 4) | `0` | `[null, null, null]` | `476,868,240` / `1,344,960` (marker rent + fees) | **`unknown`, `closed_on_failure: true`** (despite finalised `verify` tx in `txs` and `+500,000,000` to recipient) | Rent clean; **Defect `R3`** |
| `2e` | Mid-Stage-4 (after `close_ixs` closed staging, before `sweep_ix` on `base_pk` holding `476,873,240`) | `0` | `base_pk` drained to `0` | `476,868,240` swept | **`unknown`, `closed_on_failure: true`** | Rent clean; **Defect `R3`** |
| `2f` | Mid-Stage-2 kill -> boot with RPC returning `503` -> RPC recovers (`4` s wait, no restart) -> 2nd restart | `1` while running -> `0` on 2nd restart | Both open without restart -> `[null, null]` on 2nd restart | **`478,213,200` stranded while running** -> `30,000` fees after 2nd restart | `GET /fees = 200` while orphan stays open | **Defect `R2`** |

### 2.3 Attack 3: `/submit/async` Stale Proofs, Restarts, Oversized Bodies, and Preflight Ordering

1. **Valid-but-stale proofs (`3a`).** Advancing all eight SOL lanes by one `AS2D` deposit after capturing a valid Chrome proof produced `HTTP 409 {"outcome": "reprove", "error": "stale output lane 6: live_seq=4 != expected=3"}` with **`0` lamports lost**. Flipping `checkpoint_sequence` on a valid proof produced `HTTP 409 {"outcome": "reprove", "error": "checkpoint account missing"}` with **`0` lamports lost**.
2. **Duplicate proofs and rate caps across restarts (`3b`).** Resubmitting the unspent proof from `2c` after crash recovery settled cleanly in `2d`. Resubmitting `2d`'s settled proof after restart returned `HTTP 409 {"outcome": "already_spent", "error": "nullifier marker already exists on chain"}` with **`0` lamports lost**. Under `submit_per_hour = 1`, settling one valid proof exhausted the quota so a second valid proof returned `HTTP 429 {"error": "rate limit"}`; restarting `relayer_v2` reset the in-memory window and admitted that same proof (`HTTP 200`, `outcome = "settled"`).
3. **Pre-rate-limit preflight execution (`3d`).** With `submit_per_hour = 1` already exhausted, sending a framed submission with one flipped proof byte returned `HTTP 400 {"error": "host proof verification failed: Semantic"}` in `13.25` ms instead of `HTTP 429`, proving that `preflight_submission` executes RPC queries and host STARK verification before `Limiter::admit_submit` checks rate or concurrency caps (**Defect `R4`**).
4. **Oversized bodies and malformed HTTP framing (`3c`).** `relayer_v2` rejected `Content-Length: 75001` and `Content-Length: 10485760` immediately with `HTTP 400 body too large`, rejected `75,000` garbage bytes with `HTTP 400 invalid V2 submission framing`, dropped an `85` KiB unterminated header (`0` bytes replied), rejected `Transfer-Encoding: chunked` without `Content-Length` and `Content-Length: 99999999999999999999999` with `HTTP 400`, and remained healthy (`200 /fees`). `cosigner_v2` likewise rejected `Content-Length: 16385`, `Content-Length: 1048576`, and `8,194`-char `message` hex with `HTTP 400` and remained healthy. In contrast, `demo_server_v2.py` returned **`HTTP 500 Internal Server Error`** on `Content-Length: 72001` at `POST /relay/submit/async` because `ValueError('body')` falls into its generic `except Exception` handler (**Defect `R4`**).

### 2.4 Attack 4: Crash-Record Permissions and Contents

Inspecting `recovery_dir` immediately after `SIGKILL` in `2a`–`2f` confirmed that `{base_pk}.base` (`454` bytes, mode `0o600`) contains strictly the nine keys `["base_pk", "base_seed", "job_id", "proof_pk", "seed_str", "upload", "vcheck_pk", "verifier", "version"]` and `status/{job_id}.json` (mode `0o600`) contains zero secret material. Byte scans confirmed `0` leaks of `funding.key`, `sponsor_spl.key`, `user.key`, `payer.key`, or proof bytes in either file, and `0` leaks of `base_seed` or `seed_str` in `status/{job_id}.json`. However, `recovery_dir` and `recovery_dir/status` both carried mode **`0o775`** rather than `0o700` (**Defect `R6`**).

### 2.5 Attack 5: Path Strings Across All Built Artefacts

Scanning every freshly built artefact in our sibling workspace with `strings` (and cross-checking the binaries from the hardening workspace) confirmed that `W5` eliminated host and workspace paths from the browser bundle while leaving them embedded in every native binary:

| Built artefact | Size (bytes) | Measured SHA-256 (fresh workspace) | Host `/home/<BUILD_USER>` strings | Workspace path strings | Remapped `/aspis-v2` / `BUILD_HOME` |
|---|---:|---|---:|---:|---|
| `v2_browser_wallet_bg.wasm` | `1,879,362` | `a29c54326e1114c15684227f1b3d36d819e7ffbce9b568498119cff03dba47d0` | **`0`** | **`0`** | `15` / `26` |
| `v2_browser_wallet.js` | — | — | **`0`** | **`0`** | `0` / `0` |
| `relayer_v2` | `2,134,560` | `208d697fe140e0a31649d41787cd40ef40ab68630da6e7a52f6821a0965de6d6` | **`37`** | **`8`** | `0` / `0` |
| `cosigner_v2` | `1,119,216` | `9b5401c4328b6da5c42860a4e0cb5726341b450f2265d18bd34c62ce04224143` | **`21`** | `0` | `0` / `0` |
| `setup_v2` | `1,101,208` | `45af5047db2d3ef6b85528374cbcd80be25ccf37511c0ac3f18eae5111f74b97` | **`24`** | **`1`** | `0` / `0` |
| `v2-litesvm-rpc` | `8,728,264` | `f3b1584965ed3f75b0c9614efdc1603a41817e6a7e4d2341389fc5fb5f0c4212` | **`153`** | `0` | `0` / `0` |

## 3. Numbered Defects (`R1`–`R6`)

### R1 (Medium): `CosignLimiter` State Is Process-Local and Non-Durable, Permitting Spend-Cap and `tiny_ata` Bypasses Across Restarts or Multiple Processes

- **Location:** `docs/v2-128/wallet/service/src/lib.rs:681-894`; `docs/v2-128/wallet/service/src/bin/cosigner_v2.rs:94-97`.
- **Cause:** `CosignWindow` (`cosigns`, `start_sponsor_total`, `committed_lamports`, and `pending_sources`) resides solely in an in-memory `Mutex<CosignWindow>` with no durable backing file and no cross-process lock.
- **Measured impact (`Attack 1b`, `1c`):** Restarting `cosigner_v2` four times under `cosign_spend_lamports_per_hour = 200,000` granted `4` finalised cosignatures debiting `440,000` lamports (`2.2x` cap) and `3` cosignatures on a `1`-unit `tiny_ata` across `3` restarts. Running `3` concurrent `cosigner_v2` instances sharing one sponsor key granted `[200, 200, 200]` simultaneously, debiting `330,000` lamports (`1.65x` cap) and granting `[200, 200, 200]` on `tiny_ata`.
- **Required fix:** Persist the active hourly window and pending reservations atomically under an advisory file lock (or shared store) keyed by sponsor pubkey, or document and enforce a strict single-process deployment with an on-chain sponsor hot-wallet balance cap.

### R2 (Medium): `sweep_orphan_staging` Runs Only Once at Boot Without Background Retry After RPC Outages

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:1408-1491, 2032-2037`.
- **Cause:** `main()` invokes `sweep_orphan_staging` synchronously once before `TcpListener::bind` and spawns no periodic reconciliation thread (unlike V1's `reconcile_loop` at `origin/main:crates/aspis-wallet/src/bin/relayer.rs:748`). In addition, each uncleaned `.base` file invokes up to three `curl --max-time 45` calls synchronously before the HTTP port binds.
- **Measured impact (`Attack 2f`):** Booting `relayer_v2` while RPC returned `503` retained the `.base` record safely (`1` file), but after RPC recovered while `relayer_v2` remained online (`200 /fees`), both staging accounts stayed open and `478,213,200` lamports remained stranded until a manual second restart swept them (`30,000` fees only).
- **Required fix:** Spawn a periodic background sweep thread (matching V1 `reconcile_loop`) that retries retained `.base` files on a bounded backoff interval and exposes retained-orphan counts in a health metric or log alert.

### R3 (Low): `SIGKILL` After Stage-3 Finalisation Misclassifies a Settled Payment as `"unknown"` and `closed_on_failure = true`

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:513-518, 1480-1489, 1734-1767`.
- **Cause:** `BoardStore::load` sets `outcome = "unknown"` and `error = "relayer restarted while job in flight"` for every status file with `outcome == null` without inspecting `txs` for a finalised `"verify"` entry, and `sweep_orphan_staging` unconditionally sets `p.closed_on_failure = true` whenever it sweeps a `.base` record.
- **Measured impact (`Attack 2d`, `2e`):** Killing `relayer_v2` after Stage 3 finalised (`1,249,338` CU, `+500,000,000` lamports delivered to the recipient, and `"stage": "verify", "state": "finalized"` already persisted to `status/{id}.json`) caused `GET /status/{id}` after restart to report `outcome = "unknown"` and `closed_on_failure = true`.
- **Required fix:** Either persist `outcome = "settled"` (with `verify_cu` and `return_data_sha256`) immediately after Stage 3 finalises before entering Stage 4, or inspect `txs` for a finalised `"verify"` record in `BoardStore::load` and skip `closed_on_failure = true` when `outcome == Some("settled")`.

### R4 (Low): Unrate-Limited Preflight CPU/RPC Amplification on `/submit/async` and HTTP `500` on Oversized `demo_server_v2.py` Bodies

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:1843-1893, 2039-2045`; `docs/v2-128/wallet/demo_server_v2.py:195-198, 307-310`.
- **Cause:** `handle_client` calls `preflight_submission` (multiple `curl` RPC forks plus full host `verify_unobserved`) before `limiter.admit_submit` checks `submit_per_hour` or `max_in_flight`, and spawns an unbounded OS thread per TCP connection. Separately, `demo_server_v2.py` raises `ValueError('body')` on bodies exceeding `72,000` bytes and catches it as `HTTP 500`.
- **Measured impact (`Attack 3c`, `3d`):** While `submit_per_hour = 1` was exhausted, a mutated proof still triggered full `verify_unobserved` (`13.25` ms, `HTTP 400 host proof verification failed: Semantic`) instead of `HTTP 429`. Sending `Content-Length: 72001` to `demo_server_v2.py` `/relay/submit/async` returned `HTTP 500 Internal Server Error`.
- **Required fix:** Enforce a cheap pre-preflight concurrency/rate gate (or bounded worker pool) ahead of `preflight_submission` in `relayer_v2`, and map `ValueError('body')` in `demo_server_v2.py` to `HTTP 413` or `400`.

### R5 (Low): Unremapped Host and Workspace Path Strings in Native Service Binaries and Stale `WALLET.md` WASM Hash

- **Location:** `docs/v2-128/RELAYER.md:39, 46-54`; `docs/v2-128/WALLET.md:50, 90`.
- **Cause:** `--remap-path-prefix` was added only to the WASM build command (`W5`) and omitted from `cargo +1.94.1 build --release --offline -j3 --bins` for `v2-wallet-service` and `v2-litesvm-rpc`; [WALLET.md](WALLET.md) line `50` also kept the pre-`W5` WASM size (`1,870,891` B) and SHA-256 (`819bf734...`), and [RELAYER.md](RELAYER.md) omitted exact `wasm-bindgen` flags (`1,879,362` B `a29c5432...` vs `1,869,299` B `23940c3c...`).
- **Measured impact (`Attack 5`):** `relayer_v2` embedded `37` `/home/<BUILD_USER>` strings (`8` workspace paths), `cosigner_v2` embedded `21`, `setup_v2` embedded `24` (`1` workspace path), and `v2-litesvm-rpc` embedded `153`, breaking byte-for-byte hash reproducibility across sibling workspaces.
- **Required fix:** Apply `--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$SRC=/aspis-v2` to native service builds as well, document exact `wasm-bindgen` invocation flags, and update [WALLET.md](WALLET.md) line `50` and line `90`.

### R6 (Low): World-Readable `0o775` Permissions on `recovery_dir` and `recovery_dir/status`

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:500, 1962`; `docs/v2-128/wallet/service/src/lib.rs:128`.
- **Cause:** `fs::create_dir_all` uses the process umask without setting `0o700`, even though the files inside are created with mode `0o600`.
- **Measured impact (`Attack 4`):** Both `recovery_dir` and `recovery_dir/status` had mode `0o775`, exposing active `{base_pk}.base` filenames and `{job_id}.json` identifiers to any local user on a shared host.
- **Required fix:** Create and `chmod` `recovery_dir` and `recovery_dir/status` to mode `0o700` on startup (matching `demo_server_v2.py:18`).

## Where This Comes From

This independent audit inspected branch `v2-128-relayerref` at merge commit `b5ff02e27bd` (hardening commit `edb3f9ca695`) against pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and pinned `V2-PIN-2` ELFs `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` (`aspis_pool.so`) and `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` (`aspis_r1_cost_probe_program.so`). All builds, unit tests, baseline suite re-runs (`run_suite_a.py`, `run_suite_b.py`, `test_relayer_hardening.py`), and new adversarial attacks (`referee_relayer_attacks.py`) ran in a fresh sibling workspace on `BUILD_USER@BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, throwaway keys, and local `LiteSVM 0.16.0` JSON-RPC only.
