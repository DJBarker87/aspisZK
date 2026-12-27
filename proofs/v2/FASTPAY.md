# End-to-end payment latency for Aspis V2

This note records the baseline latency profile of Client R14 payments against the live [V2-PIN-7](V2-PIN-7.md) pools on Solana devnet, the design of the client and relayer latency fixes, and the post-fix verification and devnet measurements. Verification and settlement continue to execute in one Solana transaction against the unchanged V2-PIN-7 on-chain programs, without grinding and without modifying the prover, the statement, or any of the 419 client-proof closure files.

## 1. Baseline profile of unmodified Client R14

Before changing any client or service logic, I instrumented a disposable copy of the Client R14 and PIN-7 master-v5 tree ([fastpay/instrument_profile.py](fastpay/instrument_profile.py)) with read-only elapsed-time probes across `cli_wallet_v2`, `relayer_v2`, `demo_server_v2.py`, `page.js`, and `flow-worker.js`. All timeouts, polling intervals, commitments, and RPC sequences stayed identical to Client R14. Using [fastpay/run_profile.py](fastpay/run_profile.py), I measured four payments on the live V2-PIN-7 SOL pool (`9oq7vKJJb99h8Q1mbLa65CY2pdAi4rF1PyhDZM6EjmZY`) through a zero-delay loopback forwarder to the private Helius devnet RPC (zero HTTP 429 responses across 574 RPC calls): one private transfer and one withdrawal through `cli_wallet_v2`, followed by one private transfer and one withdrawal through headless Chromium in phrase mode with eight WebAssembly prover threads. All figures below are measured on devnet ([fastpay/evidence/profile_baseline.json](fastpay/evidence/profile_baseline.json)).

For historical comparison only, the public devnet endpoint measurements in [PARUPLOAD.md](PARUPLOAD.md) recorded 31.88 to 43.05 s total CLI wall time (with 32 public-endpoint HTTP 429 backoffs), and [DEVNET7.md](DEVNET7.md) recorded 81.6 to 105.4 s per browser payment under sequential staging.

### Summary of baseline payments (measured, private Helius devnet RPC)

| Client | Asset | Kind | Fee | Approval to settled (s) | Proving (s) | Relayer total (s) | Settlement CU | Settlement transaction |
|---|---|---|---:|---:|---:|---:|---:|---|
| `cli_wallet_v2` | SOL | transfer | 37 | 25.479 | 5.880 | 11.034 | 1,242,241 | [`3r8nimvz…`](https://explorer.solana.com/tx/3r8nimvzAbdaWVjQ4cbbTrMNrzmAvq459poBSuJ9SicL4qHZyuNwJ544GoH3Giu7mvnrghf2fHszhW9HDymvbbYN?cluster=devnet) |
| `cli_wallet_v2` | SOL | withdrawal | 37 | 25.220 | 5.851 | 9.230 | 1,242,362 | [`3QEZCM8a…`](https://explorer.solana.com/tx/3QEZCM8aZuQoD4toZvTPidJdwVkoLVDEH7XVecdqGPoMJvhHCfiapowciN3KgU3Y9QYr5nWQGymUq8qZvq6gcExp?cluster=devnet) |
| Browser wallet (8-thread) | SOL | transfer | 37 | 25.915 | 3.527 | 10.110 | 1,238,437 | [`5bKkD3Xg…`](https://explorer.solana.com/tx/5bKkD3XgmtJvSzLQ7KABZKcpDJp3S5z8hR4GfrcgaqngSKMfTjkjTfY7txLYc8EvP9yzbjmwDwrNv2RWAfhwsUTe?cluster=devnet) |
| Browser wallet (8-thread) | SOL | withdrawal | 37 | 24.383 | 3.191 | 10.104 | 1,238,019 | [`A4nNc48o…`](https://explorer.solana.com/tx/A4nNc48oywX7X8suwM8k2S44sirpdNt6w3xptXqiF8AECQdLcNZRZU37mki1QypE13NiXKDAudppkZjjpW7DxKV?cluster=devnet) |

### Per-step breakdown: CLI wallet (`cli_wallet_v2`, measured in ms)

| Step | SOL transfer (ms) | SOL withdrawal (ms) | Notes |
|---|---:|---:|---|
| Outer `cmd_spend` split check (unlock, genesis, fees, first scan) | 1,996 | 2,413 | Discards all fetched state before calling `cmd_spend_one` |
| `cmd_spend_one` unlock, genesis, and `/fees` | 423 | 430 | Repeats passphrase KDF, `getGenesisHash`, and `GET /fees` |
| Second `cmd_scan_inner` (lanes, markers, signatures) | 1,707 | 1,576 | Repeats `getGenesisHash` and full Pool scan |
| Checkpoint check (`maybe_checkpoint`) | 392 | 394 | Already current here; triggers `keeper_v2` when behind |
| `getSlot` and withdrawal `POST /account-facts` | 374 | 1,241 | Withdrawal adds 867 ms for two uncached RPCs in relayer |
| `prepare_24` (8 lanes, checkpoint, witness and trace build) | 759 | 829 | Re-reads all 8 lanes and checkpoint via `curl` subprocesses |
| Proving (`prove_f5w24_with_nonce_store`, native 1-thread) | 5,880 | 5,851 | Pure prover compute; relayer is idle throughout |
| Local `verify_unobserved` and `record_pending_spend` | 14 | 16 | Negligible |
| Relayer `POST /submit/async` (preflight + admission) | 2,580 | 2,566 | Includes 1,298 to 1,311 ms of repeated rent-exemption RPCs |
| Relayer Stage 1 (fund + create upload and vcheck accounts) | 1,769 | 1,786 | 374–387 ms blockhash + 465 ms send + 931–934 ms confirm |
| Relayer Stage 2 (19 parallel uploads + 66,220 B read-back) | 3,673 | 2,457 | 375 ms blockhash + 504–1,715 ms sends + 1,000 ms confirm + 570 ms read-back |
| Relayer Stage 3 (verify + settle, `finalized` + `getTransaction`) | 2,704 | 2,136 | 382 ms blockhash + 460 ms send + 922–1,458 ms confirm + 385 ms `getTransaction` |
| CLI status poll lag after relayer `settled` | 250 | 223 | 250 ms fixed sleep between `curl` `GET /status/{id}` calls |
| `verify_settlement_24` (bulk markers, 8 lanes, facts) | 796 | 1,237 | Finalised reads via `curl`; withdrawal repeats `/account-facts` |
| Third `cmd_scan_inner` after settlement | 2,084 | 1,987 | Full rescan before printing settled JSON |
| **Total approval to settled** | **25,479** | **25,220** | Minor rounding between parent wall clock and sub-timers |

### Per-step breakdown: Browser wallet (headless Chromium, 8 threads, measured in ms)

| Step | SOL transfer (ms) | SOL withdrawal (ms) | Notes |
|---|---:|---:|---|
| `GET /demo/flow-config` (`keeper_v2` checkpoint + `pool_events`) | 8,078 | 5,719 | Checkpoint took 6,835 ms (transfer) and 4,487 ms (withdrawal); `pool_events` took 1,240 and 1,230 ms |
| Worker startup, `guardPending`, and withdrawal `/account-facts` | 2 | 834 | Withdrawal reads destination facts through relayer |
| `getSlot` (`expirySlot`) and SAB 8-thread pool startup | 483 | 462 | 412–429 ms `getSlot`, 50–54 ms SAB subworker init |
| `new BrowserPayment` (`prepare_24` RPC reads + 8-thread proving) | 3,527 | 3,191 | Includes ~800 ms `prepare_24` RPC reads and ~2.4–2.7 s proving |
| Relayer `POST /submit/async` (preflight + admission) | 2,537 | 2,540 | Same 2.11 s preflight (1.26 s rent RPCs) + 0.42 s admission |
| Relayer Stage 1 (`fund` + account creation) | 1,708 | 1,696 | Runs sequentially after proving finishes |
| Relayer Stage 2 (19 parallel uploads + read-back) | 3,480 | 3,499 | 385 ms blockhash + 1,515 ms sends + 1,007 ms confirm + 569 ms read-back |
| Relayer Stage 3 (verify + settle, `finalized` + `getTransaction`) | 2,101 | 2,114 | 385 ms blockhash + 409 ms send + 923 ms confirm + 390 ms `getTransaction` |
| Browser status poll lag (`relayer-poll.js`, 300 ms interval) | 284 | 256 | Sleeps 300 ms before the first poll and between polls |
| `payment.settle()` (`verify_settlement_24` in WASM) | 873 | 1,329 | Finalised reads through `/demo/rpc` and `/relay/account-facts` |
| Post-settlement `refresh()` (`scanBalance`) before receipt | 2,631 | 2,565 | Runs full balance scan before returning `demoResult` |
| **Total click to settled** | **25,915** | **24,383** | Includes worker spawn (~200 ms) |

### Bottlenecks revealed by the profile

Every baseline payment took 24.4 to 25.9 s even with zero RPC rate-limiting, while proving itself consumed only 5.85 s in the CLI wallet and roughly 2.4 to 2.7 s inside the 8-thread browser worker. Seven concrete bottlenecks account for the remaining 19 to 23 s:

1. **Fresh TCP and TLS handshakes per RPC call (375 to 430 ms per call).** Both `v2-wallet-service::rpc_call` and `cli_wallet_v2::curl_json` spawn a new `curl` subprocess for every JSON-RPC request, and the loopback forwarder opened a new HTTPS connection per request. Across a single payment, 25 to 40 sequential RPC calls multiply that per-connection overhead into 9 to 13 s of pure transport latency, and the 19 concurrent upload sends took 1.50 to 1.72 s instead of under 300 ms.
2. **Repeated fixed-size rent-exemption and funding-balance RPCs in relayer preflight (2.15 s).** On every `POST /submit/async`, `relayer_v2` issues four sequential `getMinimumBalanceForRentExemption` calls (sizes 0, 66,220, 1,768, and 48) costing 1.70 s, plus a separate `getBalance` call on the funding key in `admit_submit` costing 0.42 s. Rent-exemption minima are constant per cluster and `funding_pk` can be fetched inside the single preflight `getMultipleAccounts` call.
3. **Sequential Stage 1 funding and account creation (1.70 to 1.79 s).** The relayer remains completely idle during the 2.7 to 5.88 s proving phase and then pays 1.75 s for Stage 1 after receiving the proof. Preparing the ephemeral `base_kp`, persisting `{base_pk}.base`, and funding plus creating the upload and checkpoint accounts can run concurrently with proving via a pre-stage endpoint (`POST /prepare`), with TTL expiry and the existing orphan sweeper closing and sweeping any session abandoned by a client crash.
4. **Synchronous checkpointing and full signature rescan in browser `GET /demo/flow-config` (5.72 to 8.08 s).** Clicking Send in the browser invokes `demo_server_v2.py::payment_anchor()`, which runs `keeper_v2 once` synchronously (4.49 to 6.84 s) and re-lists all master signatures from genesis (1.23 s). In addition, during the CLI withdrawal profile, `keeper_v2` encountered a load-balanced RPC race where `getMultipleAccounts` observed the newly finalised checkpoint before `getSignatureStatuses` reported `finalized`, causing `keeper_v2` to emit `superseded`; `demo_server_v2.py` already handles `superseded`, whereas `cli_wallet_v2` rejected it.
5. **Uncached blockhashes and slow polling intervals (~1.4 s).** `relayer_v2` fetches a fresh `getLatestBlockhash` three separate times per payment (Stage 1, Stage 2, Stage 3; 1.15 s total), even though a Solana blockhash remains valid for roughly 60 to 90 s. Status polling sleeps 200 ms in `stage_proof_parallel`, 150 ms in `send_v1_tx`, 250 ms in `cli_wallet_v2`, and 300 ms (including an initial pre-poll sleep) in `relayer-poll.js`.
6. **Redundant wallet scans and repeated initialisation in `cli_wallet_v2` (5.7 to 6.2 s).** `cmd_spend` unlocks the encrypted wallet, checks genesis, fetches `/fees`, and runs a full `cmd_scan_inner` (2.0 to 2.4 s) only to discard all of it and enter `cmd_spend_one`, which unlocks again, repeats `verify_genesis` and `/fees`, runs a second full `cmd_scan_inner` (1.6 to 1.7 s), re-reads all 8 lanes in `maybe_checkpoint` and again in `prepare_24`, and then runs a third full `cmd_scan_inner` (2.0 to 2.1 s) after `verify_settlement_24` has already verified the on-chain state.
7. **Post-settlement blocking balance scan in the browser (2.57 to 2.63 s) and `finalized` confirmation waits.** `flow-worker.js` blocks the settled receipt on a full `scanBalance` refresh even though `payment.settle()` and `spendHeld` have already verified settlement and updated the local note set. Furthermore, confirming Stage 3, `verify_settlement_24`, and `/account-facts` at `finalized` adds 12 to 15 s on standard clusters (even though devnet `solana-core` 4.5.0 currently reaches finality in 0.9 to 1.5 s).

## 2. Client R15 latency optimisations and commitment levels

Client R15 ([pin23/v2_wallet15.py](pin23/v2_wallet15.py)) modifies seven orchestration files across `v2-wallet-service`, `cli_wallet_v2`, and `v2-browser-wallet`, and [pin23/harden7_fastpay.py](pin23/harden7_fastpay.py) ports the transport, caching, polling, and long-poll improvements to the hardened H1 to H4 `v2-wallet-service` tree without altering H1 `QuorumRpc`, H2 `signer_v2`, H3 `TerminalJournal` finality joins, or H4 TLS and per-IP rate limiting. No on-chain program, prover crate, statement crate, WebAssembly binary (`WASM_INTEGRITY`), or file of the 419-file client-proof closure changes.

Each optimisation targets one of the seven bottlenecks measured in Section 1:

1. **Persistent HTTP/1.1 keep-alive pools.** `v2-wallet-service/src/lib.rs`, `cli-wallet/src/main.rs`, and `v2-browser-wallet/demo_server_v2.py` pool persistent TCP and TLS connections (`TcpStream` for `http://` endpoints in Rust with automatic fallback to `curl` for `https://`, and `http.client.HTTPConnection`/`HTTPSConnection` in Python) instead of spawning a new `curl` process or opening a new TLS session per JSON-RPC call. Single-RPC round trips drop from roughly 380 to 430 ms down to roughly 40 to 120 ms, and the 19 concurrent upload chunks dispatch in parallel without per-connection handshake overhead.
2. **Cached rent minima and batched funding balance in preflight.** `v2-wallet-service::cached_rent_min` caches `getMinimumBalanceForRentExemption` per `(endpoint, data_len)` for 10 minutes, warmed on relayer startup for sizes 0, 48, 1,768, 5,184, and 66,220 bytes and reused in both `preflight_submission` and `/account-facts` (while preserving `serve_account_facts` unit tests). `preflight_submission` includes `funding_pk` inside its single `getMultipleAccounts` query and passes the observed lamports to `admit_submit`, cutting relayer preflight plus admission from 2.54 to 2.58 s down to 0.12 s.
3. **Overlapped Stage 1 funding and staging-account creation.** `relayer_v2` exposes `POST /prepare` and accepts an optional `?session=<id>` query parameter on `POST /submit/async`. Both `cli_wallet_v2` and `flow-worker.js` call `POST /prepare` asynchronously as STARK proving starts. Before sending Stage 1, the relayer generates `base_kp`, registers `base_pk` in `PreparedSessionStore`, and durably writes the `0o600` fsynced `{base_pk}.base` recovery record. When `POST /submit/async?session=<id>` arrives after proving, the relayer claims the session via a RAII `PreparedLease` that keeps `base_pk` in `in_use_bases` across Stages 1 to 4 (so background `sweep_orphan_staging` cannot touch an active staging account), rewrites `{base_pk}.base` with `job_id`, and proceeds directly to parallel Stage 2 upload. If a client crashes between `/prepare` and `/submit/async`, the background TTL reaper (`prepared_reaper_loop`, default 45 s TTL) closes `proof_pk` and `vcheck_pk`, sweeps lamports back to `funding_pk`, and removes `{base_pk}.base`; if preflight rejects a submission with a session, the relayer cleans and sweeps immediately; if the relayer receives `SIGKILL` after `/prepare`, startup `sweep_orphan_staging` closes and sweeps on restart.
4. **Proactive background checkpointing and incremental event caching in the browser front server.** `demo_server_v2.py` reads `lanes_state()` at `confirmed` commitment, maintains an incremental `pool_events()` cache keyed by `until=events_newest` (skipping the signature query when the cached event count already equals the checkpointed leaf sum), and triggers non-blocking background checkpointing via `POST /demo/warm-checkpoint` after a deposit confirms and whenever `GET /relay/status/{id}` returns `"outcome": "settled"`. Steady-state `GET /demo/flow-config` drops from 5.72 to 8.08 s down to 274 to 276 ms. In `cli_wallet_v2`, `maybe_checkpoint` now handles `keeper_v2`'s `"superseded"` outcome identically to `demo_server_v2.py` and caches the eight lane accounts for `prepare_24` and the confirmed context slot for expiry computation.
5. **Cached blockhash, tighter polling, and long-poll `/status/{id}`.** `relayer_v2` caches `getLatestBlockhash` for 15 s (invalidated on blockhash errors and bypassed on Stage 2 retry rounds `round > 1`), lowers `UPLOAD_POLL_INTERVAL` and `SEND_POLL_INTERVAL` to 75 ms, and supports `GET /status/{id}?wait_ms=...&after_txs=...` (capped at 10 s) backed by a `Condvar` on `BoardStore`. `BoardStore::update` writes and fsyncs `{id}.json` to disk before waking readers or long-poll waiters, preserving write-ahead durability. `relayer-poll.js` preserves its default short-poll behaviour when `longPollMs === 0` (keeping existing D5 unit tests green) while `flow-worker.js` and `cli_wallet_v2` use 10 s long-polling to wake immediately upon settlement.
6. **Single-pass `cli_wallet_v2` spend and incremental post-settlement local update.** `cmd_spend` now passes its held `.lock`, unlocked `WalletIdentity`, scanned `witness-store.enc`, verified genesis flag, relayer fees, and keep-alive `CliRpc` directly into `cmd_spend_one_loaded` when a single note covers `amount + fee`, eliminating the duplicate passphrase KDF, genesis check, `/fees` call, and second full `cmd_scan_inner`. After `verify_settlement_24` succeeds, `cli_wallet_v2` applies the verified `PairForestTerminalRequest24`, `verify_sig`, and `verify_slot` directly to `witness-store.enc` (`apply_settled_spend_locally`, inserting `verify_sig` into `seen_signatures` without advancing `last_signature` so concurrent other-user transactions still scan cleanly, and falling back to a full scan on self-transfers or missing metadata), cutting post-settlement work from 2.0 s to 11 ms.
7. **In-place browser post-settlement balance update and `confirmed` settlement reads.** After `payment.settle()` verifies the on-chain nullifier marker, output lane root, or withdrawal balance delta, `flow-worker.js` updates `balance.private` and `balance.display` in place (stripping `key`, `owner`, `salt`, and `nullifier` from display notes to preserve D3 secret hygiene, and falling back to `scanBalance` on self-transfers), removing 2.57 to 2.63 s of post-settlement blocking scan time.

### Commitment levels and safety rationale

| Step | R14 commitment | R15 commitment | Rationale |
|---|---|---|---|
| Deposit (`AS2D`) | `finalized` | `finalized` | Deposits mint new notes that must anchor into a finalised checkpoint before spending. |
| Full wallet scan (`cmd_scan_inner`, `scanBalance`) | `finalized` | `finalized` | Canonical history verification and checkpoint anchor reconstruction stay finalised. |
| Checkpoint check (`maybe_checkpoint`, `lanes_state`) | `finalized` | `confirmed` | Reads lane progress to decide whether to invoke `keeper_v2`; `keeper_v2` itself verifies and finalises checkpoints. |
| Relayer Stage 1 (`fund`) and Stage 2 (`upload` + 66,220 B read-back) | `confirmed` | `confirmed` | Unchanged from R14; read-back verifies all 66,220 bytes before Stage 3. |
| Relayer Stage 3 (`verify` + settle) | `finalized` | `confirmed` (R15); `finalized` (H3 hardened) | R15 verifies the 888-byte `ASR24V01` return data at `confirmed` and persists `"state": "confirmed"`, `cu`, and `slot` to disk before notifying clients (R3 recovery treats `confirmed` and `finalized` verify records as settled). On Solana, `confirmed` corresponds to a supermajority (>2/3 stake) optimistic confirmation vote and saves 12 to 15 s on 32-slot clusters. The hardened `harden7` service keeps H3's `TerminalJournal` finality join unchanged. |
| Client `verify_settlement_24` markers and 8 lanes | `finalized` | `confirmed` (with bounded replica-lag retry) | Reads bulk markers and all 8 lanes in fixed order (preserving RPC privacy) at `confirmed`, retrying briefly if a load-balanced replica lags the confirming node. |
| Withdrawal destination `POST /account-facts` | `finalized` | `finalized` (with bounded lag retry in post-settle check) | Preserves the strict `factsValid` (`commitment === "finalized"`) contract in `dest-facts.js` and `serve_account_facts`; if `finalized` lags `confirmed` on a withdrawal, the post-settlement check retries briefly until the destination delta is visible. |
| Relayer Stage 4 (`close` + sweep) | `confirmed` (async) | `confirmed` (async) | Runs asynchronously after Stage 3 settles so cleanup never adds latency to the user-visible path. |

### Excluded optimisations (out of scope without program or prover changes)

Batching Stage 1 account creation into the first upload wave was not done because the existing Upload program instruction creates accounts separately from `Write` and the test suite pins the 19-chunk upload structure; overlapping Stage 1 with proving via `POST /prepare` already reduces Stage 1's critical-path contribution to 0 ms without touching any on-chain program. Further reductions in proving time (currently 5.80 to 5.85 s single-threaded native in `cli_wallet_v2` and 2.70 to 3.07 s across 8 threads in the browser) would require multi-threading or editing the prover crates inside the 419-file client-proof closure, which was kept byte-identical.

## 3. Measured devnet results (Client R15 vs baseline Client R14)

Using [fastpay/run_fastpay_devnet.py](fastpay/run_fastpay_devnet.py), I measured eight live devnet payments on Client R15 (with the devnet Registry V1 overlay [pin23/relayer_registry_v1.py](pin23/relayer_registry_v1.py)) against the live V2-PIN-7 SOL pool and bump-241 SPL pool (`GumF3jfoVCo2eXHVXEw917XLkD6eLLH3hkN46bpvpi6m`, sponsored SPL deposits via `cosigner_v2`) through a persistent HTTPS keep-alive loopback forwarder to the private Helius devnet RPC. Across all 1,588 RPC calls in the benchmark run, HTTP 429 count was **0** (public RPC throttling is therefore 0 s; all figures reflect Aspis plus private devnet confirmation time). All eight payments verified and settled in one transaction below 1,299,999 CU, matched exact on-chain balance and token deltas, left zero open staging accounts on the Upload and Verifier programs (`open_staging_accounts: {upload: 0, verifier: 0}`), retained all key files, burned and closed all four temporary SPL token accounts, and swept all throwaway SOL balances back to the devnet payer ([fastpay/evidence/fastpay_devnet.json](fastpay/evidence/fastpay_devnet.json)).

### Before and after comparison (measured, private Helius devnet RPC, 0 HTTP 429s)

| Client | Asset | Kind | Baseline R14 (s) | Client R15 (s) | Speedup | Proving (s) | Relayer (s) | Settle check (s) | Settlement CU | Settlement transaction |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `cli_wallet_v2` | SOL | transfer | 25.479 | **12.023** | 2.12x | 5.803 | 4.824 | 0.352 | 1,238,300 | [`5AFj9BLn…`](https://explorer.solana.com/tx/5AFj9BLnJ8jTWGW5kBSH4EhRi3nsdiAir3HA8rET7fAzUCsdK1EnvNz8Ef6UrQmHn9g2zm2bLmyFjwY7cbC5QTow?cluster=devnet) |
| `cli_wallet_v2` | SOL | withdrawal | 25.220 | **9.802** | 2.57x | 5.836 | 2.830 | 0.230 | 1,242,637 | [`2SFEUSng…`](https://explorer.solana.com/tx/2SFEUSngJiw67rVEacQd1Cw8YYjoajDB8sWwCAZdhzFJVipnMbQkvDDRSkXpGrGNPhBtvUew1yQc4qtnHwVg42uz?cluster=devnet) |
| `cli_wallet_v2` | SPL (bump-241) | transfer | — | **12.166** | — | 5.854 | 5.044 | 0.297 | 1,251,548 | [`4z2moydQ…`](https://explorer.solana.com/tx/4z2moydQXNvWg7HYm2ztdXQMGhkZR54ffqXkysEgPhuRUCCgTJP9K5GPVFjn7icVeZppQHqH94YW148vXHGVtc5Z?cluster=devnet) |
| `cli_wallet_v2` | SPL (bump-241) | withdrawal | — | **9.943** | — | 5.798 | 2.816 | 0.317 | 1,254,726 | [`21RbgH8s…`](https://explorer.solana.com/tx/21RbgH8sYdmFdCNYyUqNchUCe849omq5nXKyeX8e56G72JPukdRkJiniqnnzFnrabJuVKaejEUf9ZsJRsGTBrbkz?cluster=devnet) |
| Browser (8-thread) | SOL | transfer | 25.915 | **6.948** | 3.73x | 3.065 | 3.145 | 0.396 | 1,242,032 | [`3uez9aiN…`](https://explorer.solana.com/tx/3uez9aiNZoqF2hZrtzeXUKPvZa1M44wSAxwMigWsj3wP72CnRSLjcCCqkKtavMJBDnr1kqUUNTPKYHZSZGPckBF9?cluster=devnet) |
| Browser (8-thread) | SOL | withdrawal | 24.383 | **9.518** | 2.56x | 2.706 | 3.122 | 0.383 | 1,242,547 | [`3SE7BWqu…`](https://explorer.solana.com/tx/3SE7BWquqWw4W9URwrYPzEeq9HKtuSGuLoaRHHxmwirtwGsT9ykzrEZ3ETJWrXVmXnMTQJFuqNoeXf8PAyr7a2Z3?cluster=devnet) |
| Browser (8-thread) | SPL (bump-241) | transfer | — | **6.717** | — | 3.069 | 2.904 | 0.398 | 1,247,847 | [`5epPveRq…`](https://explorer.solana.com/tx/5epPveRqzPrhcF9BBSKgsXi3rXecbasnKRrNrHAzKzdP1YsKXDHWJVbahfWTC6NaHrNfc8iCx91FLWoeB2bEJJMj?cluster=devnet) |
| Browser (8-thread) | SPL (bump-241) | withdrawal | — | **6.411** | — | 2.704 | 2.872 | 0.344 | 1,258,136 | [`wsPPoMed…`](https://explorer.solana.com/tx/wsPPoMedJ1mR5RmWmoVkRia5MeFLWu4pzME4q5xHsYsViEJeJkjMa3EbJy9LLeK11zLhZqD34o6sAE6eyZgHBUB?cluster=devnet) |

On the browser SOL withdrawal (`9.518 s` total, `6.422 s` worker step), the previous payment's background `warm-checkpoint` was still finishing when the click arrived (`flow-config` waited `3,096 ms` on `cp_lock`); on the other three browser payments, `warm-checkpoint` had completed beforehand (`flow-config` took `274` to `276 ms`), giving **6.41 to 6.95 s** click-to-settled end to end.

### Per-step breakdown: Client R15 CLI payments (measured in ms)

| Step | SOL transfer | SOL withdrawal | SPL transfer | SPL withdrawal |
|---|---:|---:|---:|---:|
| Wallet unlock (`identity.enc` + `witness-store.enc`) | 35 | 39 | 35 | 38 |
| Setup (`getGenesisHash` + `GET /fees`) | 82 | 84 | 90 | 89 |
| Pre-payment `cmd_scan_inner` | 618 | 410 | 538 | 503 |
| Checkpoint check (`maybe_checkpoint` + 8-lane cache) | 125 | 124 | 124 | 133 |
| Witness build (`prepare_24`, plus `/account-facts` on withdrawal) | 136 | 200 | 138 | 205 |
| Proving (native 1-thread; Stage 1 overlapped via `/prepare`) | 5,803 | 5,836 | 5,854 | 5,798 |
| Relayer submit + Stage 2 upload + read-back + Stage 3 settle | 4,824 | 2,830 | 5,044 | 2,816 |
| Settlement verification (`verify_settlement_24`) | 352 | 230 | 297 | 317 |
| Local post-settlement store update (`apply_settled_spend_locally`) | 11 | 11 | 11 | 11 |
| **Total approval to settled (parent wall)** | **12,023** | **9,802** | **12,166** | **9,943** |
| RPC calls / HTTP 429s during payment | 60 / 0 | 53 / 0 | 60 / 0 | 53 / 0 |

### Per-step breakdown: Client R15 Browser payments (8 threads, measured in ms)

| Step | SOL transfer | SOL withdrawal | SPL transfer | SPL withdrawal |
|---|---:|---:|---:|---:|
| `GET /demo/flow-config` | 274 | 3,096 | 275 | 276 |
| Proving (8-thread SAB WASM; Stage 1 overlapped via `/prepare`) | 3,065 | 2,706 | 3,069 | 2,704 |
| `POST /relay/submit/async?session=<id>` (preflight + admission) | 116 | 117 | 117 | 120 |
| Relayer long-poll (Stage 2 upload + read-back + Stage 3 settle) | 3,029 | 3,005 | 2,787 | 2,752 |
| `payment.settle()` (`verify_settlement_24` in WASM) | 396 | 383 | 398 | 344 |
| Local in-place balance update (`scanBalance` skipped) | 0 | 0 | 0 | 0 |
| **Total click to settled** | **6,948** | **9,518** | **6,717** | **6,411** |
| Relayer Stage 2 upload + read-back (subset of long-poll) | 1,661 | 1,518 | 1,456 | 1,413 |
| RPC calls / HTTP 429s during payment | 56 / 0 | 79 / 0 | 56 / 0 | 57 / 0 |

## 4. Verification and fault-injection suites

All Rust builds and tests ran in release mode (`-j2`) on `BUILD_HOST` inside `systemd-run --user --scope` with `MemorySwapMax=0` (`MemoryHigh=6G`, `MemoryMax=8G` for Rust and LiteSVM jobs; `8G`/`10G` for headless Chromium devnet runs). Two real concurrency bugs surfaced during integration testing and were fixed in Client R15 before the final verification and devnet runs:

1. **Write-ahead journal ordering in `BoardStore::update`.** During the corrupted read-back LiteSVM test, `cv.notify_all()` initially fired before `durable_write` fsynced `{id}.json`, allowing a long-poll client to wake before the terminal status reached disk. Moving `durable_write` inside `BoardStore::update` before notifying waiters restores strict write-ahead durability in both Client R15 and `harden7`.
2. **Orphan-sweep race on claimed prepared sessions.** During an early live devnet SPL withdrawal, the background `sweep_orphan_staging` thread saw a claimed `{base_pk}.base` file between `PreparedSessionStore::take` and the `job_id` rewrite, closing `base_pk` mid-upload. Replacing raw `Arc<PreparedSession>` claims with a RAII `PreparedLease` backed by `in_use_bases` (and registering `base_pk` before writing `{base_pk}.base`) eliminates the race window across Stages 1 to 4 and cleanup.

| Target | Result | Exit | Wall time | Peak RSS | Swaps |
|---|---|---:|---:|---:|---:|
| `pin23/pin_check23.sh` (includes `pin_check22` 8/8, `pin_check21` 31 modules / 57 theorems, 419 closure files, `WASM_INTEGRITY`, `harden7`) | 9/9 passed | 0 | — | local | 0 |
| R15 `cargo test --release -j2 -p v2-wallet-service` (35 R14 + 5 new `fastpay_tests`) | 40 passed, 0 failed | 0 | 0:04.05 (warm) / 1:30.58 (cold) | 332 MB / 546 MB | 0 |
| R15 `cargo test --release -j2 --manifest-path docs/v2-128/cli-wallet/Cargo.toml` | 10 passed, 0 failed | 0 | 0:01.72 | 310 MB | 0 |
| Hardened H1 to H4 `cargo test --release -j2 -p v2-wallet-service` (`harden7` + `parupload` + `fastpay`) | 59 passed, 0 failed | 0 | 0:06.61 (warm) / 2:01.77 (cold) | 355 MB / 547 MB | 0 |
| R15 browser Node unit tests (all 9 `.test.mjs` suites) | 9/9 suites (40/40 checks) | 0 | <2 s | — | 0 |
| Signed LiteSVM `parupload` fault suite (5 scenarios: out-of-order confirm, corrupt read-back abort before Stage 3 with 515,069,720 lamport sweep, dropped chunk 7 resend, clean SOL and SPL; [evidence](fastpay/evidence/litesvm_parupload_r15.json)) | 5/5 passed | 0 | 1:09.19 | 119 MB | 0 |
| Signed LiteSVM `fastpay` fault suite ([pin23/test_fastpay_litesvm.py](pin23/test_fastpay_litesvm.py): overlapped transfer + withdrawal with local update matching full scan and 0.7 ms settled long-poll, client crash TTL reap, preflight fail cleanup, relayer `SIGKILL` restart sweep; [evidence](fastpay/evidence/litesvm_fastpay_r15.json)) | 4/4 passed | 0 | 0:20.80 | 118 MB | 0 |
| Live Solana devnet 8-payment benchmark + full SPL/SOL sweep ([evidence](fastpay/evidence/fastpay_devnet.json)) | 8/8 passed, 0 HTTP 429s, 0 open staging | 0 | 4:07.62 | 101 MB | 0 |

In the unmodified `pin22/test_parupload_litesvm.py`, line 457 asserted `len(rec_dir.glob("*.base")) == 0` immediately upon `cli_wallet_v2` exit, which raced asynchronous Stage 4 cleanup once R15 `cli_wallet_v2` returned in roughly 15 ms instead of 300+ ms; waiting up to 3 s for Stage 4 confirmed 0 `.base` files on all five scenarios.

## 5. Client R15 pin record and unaffected proofs

Client R15 is recorded under [pin23/](pin23/) with pre-image manifests [pin23-client-r14-pin7-pre.sha256](pin23/pin23-client-r14-pin7-pre.sha256) and [pin23-harden7-pre.sha256](pin23/pin23-harden7-pre.sha256), post-image manifests [pin23-client-r15.sha256](pin23/pin23-client-r15.sha256) and [pin23-harden7-post.sha256](pin23/pin23-harden7-post.sha256), overlays [v2_wallet15.py](pin23/v2_wallet15.py), [harden7_fastpay.py](pin23/harden7_fastpay.py), and [relayer_registry_v1.py](pin23/relayer_registry_v1.py), and integrity checker [pin_check23.sh](pin23/pin_check23.sh).

| Overlay | File | SHA-256 |
|---|---|---|
| Client R15 | `v2-wallet-service/src/lib.rs` | `41f8846c3d95382cb2b8af1f9fa16c87cadb83325c6dce49a65269e0be45d30a` |
| Client R15 | `v2-wallet-service/src/bin/relayer_v2.rs` | `fd4ce2e9f1c13d31f21f6c0c332bf7a5ab6f2b9a3d89c23b6ac2bfd7ecae22fb` |
| Client R15 | `docs/v2-128/cli-wallet/src/main.rs` | `e1799b8178700d9c664602123c4827e0b5f03967764d5d960ec87c264b297a22` |
| Client R15 | `v2-browser-wallet/demo_server_v2.py` | `d36dad6bff13b99461d6ed88ca35081fa0c577f8baf365c2d2879b50ac58eca8` |
| Client R15 | `v2-browser-wallet/web/flow-worker.js` | `cdfb81ef1a7747b393df106c9eec6beba02c2bad1863f5efb5b2f8d47d1c97f0` |
| Client R15 | `v2-browser-wallet/web/relayer-poll.js` | `20a0730eb2d1f8855a5d00b24fb8226f103d7b7bee1a5674f458a93d1f654ba4` |
| Client R15 | `v2-browser-wallet/web/rpc_bridge.js` | `920ba1946d10dd9e19544db1ade32ef80e41b2a6e6eea405a8f41575f712ab6f` |
| Hardened H1 to H4 | `v2-wallet-service/src/lib.rs` | `9ccd5a3b2584145c3cfbe2db53d11e7d983dc0212dff3bca2325b27084e93fcd` |
| Hardened H1 to H4 | `v2-wallet-service/src/bin/relayer_v2.rs` | `fa8d549d34325cb5d3552ae11889832838a73bf2ceab0d10c8700d491bb29c40` |

`pin_check23.sh` verifies that `programs/`, `crates/`, `v2-browser-wallet/src/`, `Cargo.toml`, and `Cargo.lock` are byte-identical before and after applying R15, that the 419 files of `closure-sources6.sha256` and `WASM_INTEGRITY` (`sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=`) are unchanged, and that `pin_check21.sh` (V2-PIN-7 on-chain programs and 57 Lean theorems across 31 modules within the 86-name axiom baseline) passes unchanged. No client-correspondence Lean proof covers the seven modified orchestration files, so no Lean replay was required and no assumption was added or removed.

## 6. Reproduction

```bash
# 1. Verify Client R15 + PIN-7 + 419-file closure + harden7 integrity locally
bash docs/v2-128/pin23/pin_check23.sh .

# 2. Build and test Client R15 in a disposable tree on BUILD_HOST (capped release mode)
# Apply pin18/v2_pin6.py --mode client, pin20/v2_wallet13.py, pin22/v2_wallet14.py,
# vaultbump/client.py, and pin23/v2_wallet15.py to TREE, then:
cargo test --release -j2 -p v2-wallet-service
cargo test --release -j2 --manifest-path docs/v2-128/cli-wallet/Cargo.toml

# 3. Run the signed LiteSVM fastpay fault suite against PIN-7 ELFs
python3 docs/v2-128/pin23/test_fastpay_litesvm.py \
  <gate_dir> <pin7_elf_dir> <bins_dir> <relayer_bin> <cli_bin> <litesvm_rpc_bin> <out_json>

# 4. Run the 8-payment live devnet benchmark using the private Helius devnet RPC
RPC_URL_FILE=~/.config/aspis-devnet-sol-20261203/rpc-url \
  python3 docs/v2-128/fastpay/run_fastpay_devnet.py \
  <ids.json> <run_dir> <bins_dir> <relayer_devnet_bin> <web_dir> <demo_server_v2.py> <payer_keyfile> <out_json>
```
