# Client R19

Client R19 unifies the Rust wallet library (`crates/aspis-pay`, thin `cli_wallet_v2` from Client R18 `3993bb0b2b4`), the JavaScript and TypeScript SDK (`packages/aspis-pay` from `7a484723f9c`), and the public browser demo (`proofs/v2/publicdemo` from `30f85149382`) on a single branch compatible with both the deployed V2-PIN-9 Pool (`6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a`) and the next Pool pin (`V2-PIN-10-POOL`, `632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66`). All 419 files in `proofs/v2/relocate/closure-sources-main.sha256` and all files under `programs/`, `history/`, `xtask/`, `.cargo/`, `Cargo.toml`, `Cargo.lock`, and `crates/aspis-trace-writers` remain byte-identical to `0313798f83b`.

## Automatic deposit-limits compatibility across V2-PIN-9 and V2-PIN-10-POOL

The next Pool build requires every `AS2D` deposit instruction to pass a read-only limits account at PDA `["aspis-deposit-limits", master]` (derived under the Pool program) as its final account, whereas the deployed V2-PIN-9 Pool rejects that trailing account on exact account count. Private transfers, withdrawals, checkpoints, and pool initialisation keep the same account layout across both builds.

Rather than sending trial-and-error transactions that waste user fees, every client inspects the deployed Pool program through the BPF Loader v3 `Program` and `ProgramData` accounts in one shared module per runtime (`v2-browser-wallet/src/deposit_limits_v2.rs` for the Rust library, CLI, and browser WebAssembly module; `v2-wallet-service/src/deposit_limits.rs` for `cosigner_v2`, `relayer_v2`, and `setup_v2`; `flow_pool_deposit_limits` exposed from WebAssembly for the browser worker and JS SDK).

1. The detector reads the 36-byte BPF Loader v3 `Program` account to locate its `ProgramData` address, reads the first 45 bytes of `ProgramData` (using `dataSlice` where supported) to obtain `deploy_slot` and the optional upgrade authority, and checks a process-local cache keyed by `(pool_program_id, deploy_slot)`. Because an in-place `solana program deploy` advances `deploy_slot`, a mid-session upgrade invalidates the cache on the next deposit with no restart and no configuration flip.
2. On a cache miss, the detector reads the full `ProgramData` payload after the 45-byte header, slices the exact ELF64 image length from the ELF header (`e_shoff + e_shentsize * e_shnum`, falling back to program header bounds) so trailing zero-padding from `solana program extend` does not perturb the digest, and computes SHA-256. It matches against the pinned V2-PIN-9 Pool digest (`6e7e3627…` -> `supports_limits = false`) and V2-PIN-10-POOL digest (`632b2642…` -> `supports_limits = true`), and falls back for future Pool builds to scanning the ELF image for the literal PDA seed `aspis-deposit-limits` (verified absent from V2-PIN-9 and present in V2-PIN-10-POOL).
3. Every entry point accepts an explicit override (`auto` default, `on`, `off`): `--deposit-limits auto|on|off` in `cli_wallet_v2`, `DepositOptions::deposit_limits` in `crates/aspis-pay`, `depositLimits` in `packages/aspis-pay`, and `--deposit-limits` in `cosigner_v2` and `setup_v2`.
4. When `supports_limits` is true, the client fetches the `ASDL` account (and the pool vault balance when `max_total > 0`) before asking the user to sign or broadcasting a transaction. If `paused` is set, if `amount > max_deposit`, or if `vault_spendable + amount > max_total`, the client refuses locally at zero fee with a plain message. The same error codes (`0x41532040`–`0x41532045`) are also mapped if on-chain state changes between pre-check and landing.
5. `cli_wallet_v2 deposit-limits`, `cli_wallet_v2 set-deposit-limits` (`AS2L`), `setup_v2 limits`, and `setup_v2 set-limits` read and administer the limits account directly. `cosigner_v2` enforces the detected trailing limits account and performs the same pre-check before co-signing sponsored SPL deposits.

## Cross-client parity

Improvements that previously lived in only one client now agree across the Rust library (`crates/aspis-pay`), the browser wallet (`v2-browser-wallet/web`), and the JS SDK (`packages/aspis-pay`):

- **Default relayer fee cap**: `DEFAULT_MAX_RELAYER_FEE` is `50` pool units across `crates/aspis-pay/src/engine.rs`, `v2-browser-wallet/web/relayer-config.js`, and `packages/aspis-pay/src/relayers.js` (which re-exports the constant directly from the vendored browser wallet module).
- **Own-note checkpoint wait**: both `v2-browser-wallet/web/flow-worker.js` and `packages/aspis-pay/src/anchor.js` track the spent note's exact `(lane, seq)` position via `flow_note_position` and wait only until the latest finalised checkpoint covers that note, returning a typed `CheckpointPendingError` (`CHECKPOINT_PENDING`) after the configured timeout rather than stalling on newer unrelated deposits.
- **Exact destination-pays settlement check**: `BrowserPayment::set_destination_pays_exact_cost` in `v2-browser-wallet/src/browser_payment_v2.rs` and `verify_settlement_24` in `v2-browser-wallet/src/local_payment_v2.rs` enforce the exact measured `fund_debit - sweep_credit` cost (matching `crates/aspis-pay` and `packages/aspis-pay/src/checks.js`) when supplied by the caller.
- **Persisted self-submission session key**: `v2-browser-wallet/web/flow-worker.js` now seals the ephemeral session seed into the encrypted store before requesting the funding signature and clears it after the final sweep. Upstreamed persistence reduced `packages/aspis-pay/upstream/flow-worker-sdk-hooks.patch` from four functional patches to two dispatch hooks (`sdk-import` and `sdk-steps`).

## Status of `insecure-spend-fixture` in client builds

Client R18 (`docs/ASPIS-PAY-R18.md`) listed `aspis-prover/insecure-spend-fixture` as a leftover feature in client builds under the assumption that no wallet code called it. Direct inspection of the frozen proved crates established the opposite:

- `crates/aspis-r1-cost-probe/Cargo.toml` (line 100) unconditionally enables `aspis-prover/insecure-spend-fixture` under its `prover` feature.
- `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` (lines 1507 and 2422, inside `prove_f5w24_attempt` and `ProverSessionC1::start_attempt`, which every proving client calls) and `f5_prover.rs` (line 677) and `prover.rs` (line 186) unconditionally invoke `StateOnlyAttemptSecrets::deterministic_spend_fixture`, which is gated by `#[cfg(any(test, feature = "insecure-spend-fixture"))]` in `crates/aspis-prover/src/state_only_entropy.rs` (line 327).

Both `crates/aspis-prover` and `crates/aspis-r1-cost-probe` (including their `Cargo.toml` manifests) belong to the frozen 419-file translation closure (`proofs/v2/relocate/closure-sources-main.sha256`) and cannot be edited without changing the prover pin and re-emitting `AspisV2Prover` and `AspisV2Client`. In production wallet paths (`prove_f5w24_with_nonce_store` and `ProverSessionC1`), the wallet supplies a fresh OS-random seed reserved in the durable nonce store, and `deterministic_spend_fixture` is used only as the raw-bytes struct constructor. Removing the feature requires renaming or ungating that constructor inside those two proved crates on a future prover pin.

## Latency fixes and concurrency

The per-stage measurements recorded in [PUBLICDEMO.md](../proofs/v2/PUBLICDEMO.md) and [latency_breakdown.json](../proofs/v2/publicdemo/evidence/latency_breakdown.json) showed that although the browser wallet signed Kora upload chunks concurrently, it still sent every signed upload chunk sequentially through a blocking synchronous `XMLHttpRequest` (`19 × ~208 ms` on devnet), blocked the user on a confirmed Stage 4 `close` after settlement had already landed, issued redundant rent, blockhash, and `waitTx` RPCs, and called an Aspis Kora gateway that opened fresh non-keep-alive TLS sockets for every upstream RPC check. Client R19 resolves all five bottlenecks across the browser wallet, the JS SDK, the Rust library, and the Kora gateway without weakening any verification, confirmation, read-back, destination-pays, or fee-cap check, and without changing either WebAssembly binary:

1. **Concurrent async chunk uploads with batched confirmation and read-back**: `v2-browser-wallet/web/parallel-upload.js` (`stageChunksParallel`, `verifyStagedProofReadback`, `extractExpectedBlob`), `v2-browser-wallet/web/rpc_bridge.js` (`selfSubmitRpcAsync`), `v2-browser-wallet/web/flow-worker.js`, and `crates/aspis-pay/src/engine.rs` (`parallel_send_chunks`, `verify_staged_proof_readback`) sign all upload chunks in a single concurrent wave (`19` on devnet, `16` on Edgenet), dispatch all `sendTransaction` calls concurrently over async requests (matching `relayer_v2` in [PARUPLOAD.md](../proofs/v2/PARUPLOAD.md)), confirm them with batched `getSignatureStatuses` polling, and resend only unconfirmed chunks against a refreshed blockhash. Before sending Stage 3 `settle`, both JS and Rust clients read the staged proof account back and verify its owner and every byte of `afterstate || proof` (sliced in JavaScript at offset `437` of `AS2REL01`, keeping both `.wasm` files byte-identical).
2. **Non-blocking Stage 4 `close` and session sweep**: once Stage 3 `settle` confirms and `payment.settle()` plus destination-pays settlement checks complete, `flow-worker.js`, `page.js`, `packages/aspis-pay/src/{engine,wallet}.js`, and `crates/aspis-pay/src/engine.rs` report the settled receipt immediately and execute Stage 4 `close` (and self-submit ephemeral-key sweep) asynchronously in the background. Because the ephemeral session seed and staging account record remain sealed in durable storage until background cleanup finishes, closing a browser tab or process mid-cleanup loses no lamports; the next sync recovers and sweeps the account. On pre-settlement errors, `close` and sweep still execute synchronously, and destination-pays verification checks the exact measured debit before background sweep starts.
3. **Gateway keep-alive pooling and concurrent RPC checks**: `proofs/v2/r17/kora_aspis_gateway.py` replaces per-call `urllib.request.urlopen` sockets with `KeepAliveHttpPool` (persistent HTTP/HTTPS connections with stale-socket retry and a shared TLS context), executes `getSlot(confirmed)` and `getAccountInfo(marker, confirmed)` concurrently inside `validate_payment_terms`, caches the constant zero-byte rent exemption (`rent_exempt_min_0`, 3,600 s TTL), and fetches account info and rent concurrently on a cache miss inside `fetch_account_facts`.
4. **Removal of redundant RPCs**: `flow-worker.js` caches the permanent `regV2` registry check and constant rent exemptions (`66,220 B` and `1,768 B`) per storage root, fetches remaining pre-open preparation and `POST /aspis/session` concurrently (`Promise.all` in JS; `thread::scope` in `crates/aspis-pay`), reuses the confirmed `open` blockhash for upload round 0 and Stage 3 `settle` whenever it is under 15 s old, omits redundant `waitTx` polls after Kora `signAndSendTransaction` already returned with `respond_after: 'confirmed'`, and overlaps the `getTransaction` compute-unit lookup with `payment.settle()`.
5. **Tightened fixed polling intervals**: checkpoint polling intervals drop from `2,000 ms` to `500 ms` in `public_demo_overlay.py`, `packages/aspis-pay/src/wallet.js`, and `crates/aspis-pay/src/engine.rs` (first wait step); upload confirmation, read-back, settle-lag, and transaction status polls drop from `250–400 ms` to `100 ms` across `parallel-upload.js`, `flow-worker.js`, `rpc_bridge.js`, `packages/aspis-pay/src/sdk-steps.js`, and `crates/aspis-pay/src/engine.rs`; SDK `#tx` polling drops from `1,500 ms` to `200 ms` and anchor wait retry drops from `5,000 ms` to `1,000 ms`.

### Before/after per-stage timelines (measured, ms)

We re-ran `proofs/v2/publicdemo/measure_latency.py` (`browser-devnet` and `browser-edgenet`) against the staged R19 demo on `http://127.0.0.1:29740` backed by the staged keep-alive Kora gateways on `127.0.0.1:29745` and `127.0.0.1:29746` ([latency_before_after_r19.json](../proofs/v2/r19/evidence/latency_before_after_r19.json)). All four staging proof accounts (`6tFBTFyt…`, `72cMixA7…`, `GajGBMFt…`, `3FztsfJX…`) were subsequently queried via RPC and confirmed closed on-chain after the non-blocking background `close` request. Because the live public demo and relayers must remain unmodified during staging, the baseline ran over the public Cloudflare HTTPS route (`~45–55 ms` per sequential browser round-trip, HTTP/2) whereas the staged measurement ran over loopback HTTP/1.1 (where Chromium limits concurrent fetches to six connections per origin rather than multiplexing all 19 sends over HTTP/2).

| Stage | Devnet transfer (before → after) | Devnet withdrawal (before → after) | Edgenet transfer (before → after) | Edgenet withdrawal (before → after) |
| :--- | ---: | ---: | ---: | ---: |
| Fee quote (`GET /fees`) | 51 → 52 | 102 → 51 | 51 → 51 | 51 → 52 |
| Checkpoint wait (`GET /flow-config`) | 10,931 (6) → 230 (1) | 154 (1) → 8,098 (9) | 356 (1) → 226 (1) | 305 (1) → 3,490 (5) |
| Worker boot and WASM fetch/compile | 786 → 212 | 791 → 214 | 741 → 212 | 744 → 263 |
| Pre-prove destination facts (`POST /account-facts`) | 0 → 0 | 916 → 131 | 0 → 0 | 292 → 68 |
| STARK proving (`sab-mt`, 8 threads) | 3,556 → 3,408 | 3,355 → 2,947 | 3,606 → 3,150 | 3,401 → 2,846 |
| Account prep before `open` | 1,524 → 460 | 1,525 → 105 | 612 → 156 | 664 → 105 |
| Stage 1 `open` (`confirmed`) | 2,280 → 1,416 | 1,320 → 1,060 | 406 → 303 | 914 → 254 |
| Stage 2A upload `signTransaction` (1 wave) | 1,163 → 798 | 1,008 → 646 | 349 → 133 | 404 → 79 |
| Stage 2B upload `sendTransaction` (concurrent) | 3,705 → 711 | 3,696 → 643 | 1,380 → 253 | 1,498 → 249 |
| Stage 2C upload confirm poll (`100 ms`) | 1,325 (4) → 917 (5) | 916 (3) → 1,067 (6) | 51 (1) → 204 (2) | 408 (2) → 102 (1) |
| Stage 2D staged proof read-back (byte-for-byte) | 0 → 254 | 0 → 253 | 0 → 51 | 0 → 102 |
| Stage 3 `settle` (`confirmed`) | 3,098 → 1,268 | 3,139 → 1,312 | 1,329 → 304 | 816 → 304 |
| Stage 4 `close` (deferred to background) | 3,345 → 0 | 1,922 → 0 | 863 → 0 | 356 → 0 |
| Post-settlement verification (`payment.settle()`) | 509 → 408 | 1,115 → 357 | 206 → 155 | 407 → 105 |
| Receipt and UI finish | 52 → 53 | 51 → 53 | 52 → 53 | 51 → 51 |
| **Post-proving subtotal (prep through verify)** | **16,948 → 6,244 (−10,705)** | **14,640 → 5,452 (−9,188)** | **5,196 → 1,618 (−3,578)** | **5,468 → 1,358 (−4,110)** |
| **Total wall time (click to settled)** | **32,331 → 10,173** | **20,015 → 16,969** | **10,010 → 5,288** | **10,334 → 8,075** |

Measured signatures from the staged after-fix trace: devnet transfer `5QfnQEvh…` (`1,153,119` CU), devnet withdrawal `22X2WquZ…` (`1,161,091` CU), Edgenet transfer `1cc76cdd…` (`1,156,018` CU), and Edgenet withdrawal `d7d62e95…` (`1,155,855` CU).

### Live figures after the switch

After the live public demo and both Kora gateways switched to Client R19, we ran `proofs/v2/publicdemo/measure_latency.py` (`browser-devnet` and `browser-edgenet`, two runs per cluster) against the public routes `https://aspis.djbmaths.uk/demo/` and `https://aspis.djbmaths.uk/demo/edgenet/` inside capped scopes on `BUILD_HOST` ([latency_live_r19.json](../proofs/v2/r19/evidence/latency_live_r19.json)). Both the 31 Dec baseline and these live runs travelled over the same Cloudflare HTTPS path, so every stage is a like-for-like comparison. On both clusters, HTTP/2 multiplexed all upload signing and sending calls simultaneously (`19` concurrent sends on devnet, `16` on Edgenet), all eight staging accounts from the four latency runs (`YDX81XyL…`, `HWPatcdY…`, `5HNribyH…`, `AbDNmimG…`, `EEUc75or…`, `6SanutdK…`, `9FZfAoMf…`, `FLAt4KKm…`) closed on-chain via the background `close` request, and the Edgenet pool vault grew by `+0.040 SOL` on each run (`11,358,890,880 → 11,398,890,880 → 11,438,890,880` lamports). On the two devnet latency runs, the withdrawal immediately followed the transfer and waited `18.2–18.3 s` for the keeper to finalise the next checkpoint; excluding checkpoint wait, click-to-settled wall time dropped from `19,861 ms` to `10,563 / 10,985 ms`, matching the live devnet visitor withdrawal (`10,174 ms` total when the checkpoint was ready).

| Stage (measured, ms) | Devnet transfer (31 Dec → live R19 r1 / r2) | Devnet withdrawal (31 Dec → live R19 r1 / r2) | Edgenet transfer (31 Dec → live R19 r1 / r2) | Edgenet withdrawal (31 Dec → live R19 r1 / r2) |
| :--- | ---: | ---: | ---: | ---: |
| Fee quote (`GET /fees`) | 51 → 104 / 54 | 102 → 54 / 54 | 51 → 56 / 53 | 51 → 53 / 53 |
| Checkpoint wait (`GET /flow-config`) | 10,931 (6) → 1,914 (2) / 3,166 (3) | 154 (1) → 18,237 (12) / 18,340 (12) | 356 (1) → 103 (1) / 1,465 (2) | 305 (1) → 306 (1) / 1,606 (2) |
| Worker boot and WASM fetch/compile | 786 → 789 / 799 | 791 → 796 / 792 | 741 → 697 / 747 | 744 → 738 / 739 |
| Pre-prove destination facts (`POST /account-facts`) | 0 → 0 / 0 | 916 → 153 / 153 | 0 → 0 / 0 | 292 → 102 / 102 |
| STARK proving (`sab-mt`, 8 threads) | 3,556 → 4,171 / 4,016 | 3,355 → 3,864 / 3,560 | 3,606 → 3,911 / 3,864 | 3,401 → 3,557 / 3,311 |
| Account prep before `open` | 1,524 → 461 / 512 | 1,525 → 156 / 257 | 612 → 259 / 106 | 664 → 52 / 105 |
| Stage 1 `open` (`confirmed`) | 2,280 → 1,370 / 1,979 | 1,320 → 1,168 / 1,826 | 406 → 255 / 762 | 914 → 305 / 812 |
| Stage 2A upload `signTransaction` (1 wave) | 1,163 → 508 / 451 | 1,008 → 507 / 454 | 349 → 138 / 99 | 404 → 135 / 83 |
| Stage 2B upload `sendTransaction` (concurrent) | 3,705 → 820 / 815 | 3,696 → 857 / 922 | 1,380 → 256 / 211 | 1,498 → 252 / 255 |
| Stage 2C upload confirm poll (`100 ms`) | 1,325 (4) → 866 (4) / 866 (4) | 916 (3) → 816 (4) / 867 (4) | 51 (1) → 255 (2) / 102 (1) | 408 (2) → 261 (2) / 256 (2) |
| Stage 2D staged proof read-back (byte-for-byte) | 0 → 306 / 305 | 0 → 356 / 306 | 0 → 153 / 154 | 0 → 153 / 204 |
| Stage 3 `settle` (`confirmed`) | 3,098 → 1,271 / 1,217 | 3,139 → 1,317 / 1,220 | 1,329 → 864 / 355 | 816 → 356 / 357 |
| Stage 4 `close` (deferred to background) | 3,345 → 0 / 0 | 1,922 → 0 / 0 | 863 → 0 / 0 | 356 → 0 / 0 |
| Post-settlement verification (`payment.settle()`) | 509 → 462 / 460 | 1,115 → 458 / 510 | 206 → 308 / 255 | 407 → 257 / 309 |
| Receipt and UI finish | 52 → 52 / 52 | 51 → 52 / 52 | 52 → 2 / 51 | 51 → 2 / 52 |
| **Post-proving subtotal (prep through verify)** | **16,948 → 6,125 / 6,716** | **14,640 → 5,644 / 6,373** | **5,196 → 2,550 / 2,055** | **5,468 → 1,779 / 2,391** |
| **Click Pay to settled (proving included, ex-checkpoint wait)** | **21,400 → 11,241 / 11,637** | **19,861 → 10,563 / 10,985** | **9,654 → 7,216 / 6,771** | **10,029 → 6,233 / 6,649** |
| **Total wall time (click Pay to settled, checkpoint wait included)** | **32,331 → 13,155 / 14,803** | **20,015 → 28,800 / 29,324** | **10,010 → 7,319 / 8,236** | **10,334 → 6,539 / 8,255** |

Measured signatures from the live after-switch runs: devnet run 1 transfer `2VjM8ECA…` (`1,151,286` CU) and withdrawal `2XEZSxCd…` (`1,157,048` CU); devnet run 2 transfer `3CAhFhuG…` (`1,153,871` CU) and withdrawal `2r9hG9QT…` (`1,154,767` CU); Edgenet run 1 transfer `e929951d…` (`1,155,511` CU) and withdrawal `e44d459f…` (`1,160,071` CU); Edgenet run 2 transfer `a4d5c243…` (`1,159,568` CU) and withdrawal `34f0e58d…` (`1,156,885` CU).

### Visitor timing gate

Both headless Chromium visitor suites (`proofs/v2/publicdemo/test_public_demo_devnet.py` and `test_public_demo_edgenet.py`) attach Chrome DevTools Protocol `Network.enable` and `Target.setAutoAttach` via `proofs/v2/publicdemo/timing_gate.py` and assert four invariants on every private transfer and withdrawal:

- upload sends overlap concurrently (`max_concurrent_sends >= 4`, `overlapping_send_pairs > 0`; live public runs observed `19` on devnet and `16` on Edgenet);
- a byte-for-byte staged account read-back (`getAccountInfo(proof_pk)`) executes between upload and `settle`;
- no Stage 4 `close` `signAndSendTransaction` blocks before the receipt is reported;
- post-proving latency stays within the cluster threshold (`12,000 ms` on devnet, `6,000 ms` on Edgenet). Both thresholds passed unmodified against the live public routes: the devnet visitor run measured `6,002 ms` post-proving on transfer (`13,838 ms` click to settled) and `5,006 ms` on withdrawal (`10,174 ms` click to settled), and the Edgenet visitor run measured `2,224 ms` post-proving on transfer (`7,200 ms` click to settled) and `2,777 ms` on withdrawal (`7,526 ms` click to settled). Because the build host egress IP remained inside the live 24-hour per-IP Edgenet faucet window from the 31 Dec run (`14.92 h` earlier), the live Edgenet visitor run funded the fresh visitor ML-DSA-44 address via `--edgenet-payer-key` (`pq_ops transfer`, wire-audited as 100% ML-DSA-44 v2) without altering live faucet state. All four staging accounts from the two live visitor runs (`6bRFzsu1…`, `DjqhLG5W…`, `FBNHRZes…`, `8Zyeihgg…`) closed on-chain, and the Edgenet pool vault rose by a further `+0.040 SOL` to `11,478,890,880` lamports.

## Single reproducible WebAssembly recipe

Earlier releases produced three different devnet `.wasm` digests from the same source tree: the R17 pin (`f5e204d7…`, 2,451,013 bytes, built incrementally with a 15-byte `--remap-path-prefix` that added 192 bytes across 40 `.cargo/registry/src/…` panic strings), an intermediate JS SDK build (`f1a1200b…`), and the public demo build (`dc212eb4…`, 2,450,821 bytes).

Client R19 replaces separate build commands with one script, `build/programs/build-v2-wasm.sh`, invoked by `build/programs/build-v2-client.sh`, `packages/aspis-pay/scripts/build-wasm.sh`, and `proofs/v2/publicdemo/build_public_demo.sh`. The recipe pins `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`, `LC_ALL=C`, `TZ=UTC`, `SOURCE_DATE_EPOCH=0`, `--release --offline -j3`, and `RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$SRC=. -C target-feature=+simd128,+bulk-memory"` inside a capped `systemd-run` scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) on a disposable copy of the source tree so the checkout stays clean.

We ran `proofs/v2/publicdemo/build_public_demo.sh --verify-reproducible` on `BUILD_HOST`, performing two clean builds from separate source and target directories for each cluster. Both builds produced identical `.wasm` and `.js` bytes on both clusters, and those exact artefacts are vendored in `packages/aspis-pay` and staged for the public demo:

| Target | File | Bytes | SHA-256 | SRI | Clean build 1 / build 2 (wall, peak RSS, swap) |
| :--- | :--- | ---: | :--- | :--- | :--- |
| Devnet (Ed25519) | `v2_browser_wallet_bg.wasm` | 2,328,180 | `1b79ed5a9fbdf72a74d424764a7691044ec9fe22944592d5c68900e56a2ff171` | `sha256-G3ntWp+99yp01CR2SnaRBE7J/iKURZLVxokA5Wov8XE=` | 86.97 s / 1,085,324 KiB / 0; 103.76 s / 1,086,712 KiB / 0 |
| Devnet (Ed25519) | `v2_browser_wallet.js` | 124,501 | `8965a14385566819bb5eec49c737149fdebf0a81128fb8820674c554319ef507` | — | identical across both clean builds |
| Edgenet (ML-DSA-44) | `v2_browser_wallet_bg.wasm` | 2,264,235 | `60837b8fe03f2c62fd200d3cf5a83c5e134e96e98ba8b1db4c166f4dcb58046f` | `sha256-YIN7j+A/LGL9IA089ag8XhNOlumLqLHbTBZvTctYBG8=` | 102.51 s / 1,084,004 KiB / 0; 121.17 s / 1,034,752 KiB / 0 |
| Edgenet (ML-DSA-44) | `v2_browser_wallet.js` | 128,773 | `48776e98cc42a11cd98a88293b5f67c24ec88a2944cb9efad1a3356dab5c9db1` | — | identical across both clean builds |

## Staged public demo release and switch-over steps

Both rebuilt static bundles (`web-devnet`: 36 files, 2,986,903 bytes; `web-edgenet`: 36 files, 2,925,413 bytes), the updated `public_demo_server.py`, and the keep-alive `kora_aspis_gateway.py` are staged on `BUILD_HOST` in `$HOME/.config/aspis-v2-public-demo-r19` alongside a production-ready `svc/server.json` (port `29730`, `allowed_origins: ["https://aspis.djbmaths.uk"]`, reusing the existing loopback RPC forwarders on `127.0.0.1:29731` and `127.0.0.1:29732` and existing faucet state). The staged gateways were exercised on loopback ports `127.0.0.1:29745` and `127.0.0.1:29746` behind the staged demo on `127.0.0.1:29740`. The live directory (`$HOME/.config/aspis-v2-public-demo-20261231`), the live relayer gateway (`$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py`), and all running `systemd --user` units were not modified or restarted.

To switch both the keep-alive Kora gateways and the live demo over to Client R19 on `BUILD_HOST`:

```sh
# 1. Back up the live gateway script and demo unit file.
cp "$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py" \
   "$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py.bak-r17"
cp "$HOME/.config/systemd/user/aspis-v2-demo.service" \
   "$HOME/.config/systemd/user/aspis-v2-demo.service.bak-r17"

# 2. Install the staged keep-alive Kora gateway (same JSON config schema)
#    and restart both gateway units (Kora signers, keepers, and sweepers stay running).
install -m 0755 \
   "$HOME/.config/aspis-v2-public-demo-r19/bin/kora_aspis_gateway.py" \
   "$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py"
systemctl --user restart aspis-v2-gateway-devnet.service aspis-v2-gateway-edgenet.service
systemctl --user is-active aspis-v2-gateway-devnet.service aspis-v2-gateway-edgenet.service
curl -fsS http://127.0.0.1:29702/health && echo
curl -fsS http://127.0.0.1:29712/health && echo

# 3. Point the demo unit to the staged R19 server and production server.json, then restart it.
sed -i 's|aspis-v2-public-demo-20261231|aspis-v2-public-demo-r19|g' \
   "$HOME/.config/systemd/user/aspis-v2-demo.service"
systemctl --user daemon-reload
systemctl --user restart aspis-v2-demo.service
systemctl --user is-active aspis-v2-demo.service

# 4. Verify headers, SRI, and relay status against https://aspis.djbmaths.uk.
curl -fsSI https://aspis.djbmaths.uk/demo/ | grep -iE 'cross-origin|content-type'
curl -fsS https://aspis.djbmaths.uk/demo/relay-status.json | python3 -m json.tool
```

To roll back immediately without touching the staged R19 directory:

```sh
install -m 0755 \
   "$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py.bak-r17" \
   "$HOME/.config/aspis-v2-relayers/bin/kora_aspis_gateway.py"
cp "$HOME/.config/systemd/user/aspis-v2-demo.service.bak-r17" \
   "$HOME/.config/systemd/user/aspis-v2-demo.service"
systemctl --user daemon-reload
systemctl --user restart aspis-v2-gateway-devnet.service aspis-v2-gateway-edgenet.service aspis-v2-demo.service
```

## Verification results

All builds and tests on `BUILD_HOST` ran inside `systemd-run --user --scope` with `MemorySwapMax=0`, release profile, and `-j3` or fewer.

| Check | Command / target | Exit | Wall | Peak RSS | Swap | Outcome and evidence |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| Rust `aspis-pay` release unit + doc tests (`BUILD_HOST`) | `cargo +1.94.1 test --release --locked --offline --manifest-path crates/aspis-pay/Cargo.toml -j3` | 0 | 97.35 s (2.26 s test runs) | 566,464 KiB | 0 | 45 unit + 18 doc tests pass (including parallel chunk send, selective retry, and staged proof read-back) |
| Rust deposit-limits & cosigner tests | `cargo test -p v2-browser-wallet deposit_limits_v2` and `v2-wallet-service` `deposit_limits` + `cosign_deposit_limits` | 0 | — | — | — | all unit tests pass |
| Browser wallet JS unit tests | `cd v2-browser-wallet && node --test test/*.test.mjs` | 0 | 0.17 s | — | — | 53/53 pass (including 5 parallel upload, selective retry, read-back, and non-blocking cleanup tests) |
| JS SDK unit tests + vendor check | `cd packages/aspis-pay && npm run vendor:check && npm test` | 0 | 2.78 s | — | — | 34/34 vendored files verified, 44/44 unit tests pass, `flow-worker-sdk-hooks.patch` applies cleanly |
| Gateway pool and timing-gate unit tests | `test_kora_gateway_pool.py` and `test_timing_gate.py` | 0 | < 1 s | — | — | keep-alive reuse, stale-socket retry, concurrent validation, rent cache, and all 5 timing-gate cases pass |
| PIN-10-POOL ELF build (`BUILD_HOST`) | `pin10pool/build_candidate.sh --skip-tests --skip-others` | 0 | 54.74 s / 49.86 s | 656,668 KiB | 0 | two clean builds byte-identical: `aspis_pool.so` SHA-256 `632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66` |
| Native R19 binaries (`BUILD_HOST`) | `build/programs/build-v2-client.sh ... bins cli litesvm` | 0 | 303.99 s total | 641,256 KiB max | 0 | `services` 85.65 s / 548,784 KiB; `wallet_v2` 36.47 s / 462,636 KiB; `cli` 104.51 s / 566,536 KiB; `cli-crash` 8.66 s / 499,140 KiB; `litesvm` 68.70 s / 641,256 KiB |
| LiteSVM PIN-9 -> PIN-10-POOL mid-session upgrade + fresh PIN-10-POOL | `proofs/v2/r19/test_wallet_litesvm_r19.py` | 0 | 43.42 s | 119,432 KiB | 0 | [litesvm_r19.json](../proofs/v2/r19/evidence/litesvm_r19.json): pre-upgrade PIN-9 deposit (`739,979 CU`), extra-account rejection, transfer (`1,164,225 CU`); mid-session upgrade at slot 266; post-upgrade auto-detection, old-list rejection, non-authority `AS2L` rejection, local zero-fee refusals (single limit, total cap, paused), transfer (`1,162,416 CU`) and withdrawal (`1,161,812 CU`) while paused, unpause deposit (`314,005 CU`), FVK and phrase restore parity (`246` / `43`); fresh PIN-10-POOL (`setup` peak `324,517 CU`, deposit `312,436 CU`, transfer `1,165,674 CU`, withdrawal `1,166,863 CU`) |
| Live devnet PIN-9 CLI check | `cli_wallet_v2` against devnet Pool `HCPG…ZQ4` | 0 | 82.26 s (withdraw/return) | 47,592 KiB | 0 | [devnet_cli_r19.json](../proofs/v2/r19/evidence/devnet_cli_r19.json): auto-detected PIN-9 (`6e7e3627…`, `supports_limits: false`), deposit `5RCVhHiG…` (`747,219 CU`), transfer `3H1849Fo…` (slot `539,184,692`), withdrawal `3cgQ1BaD…` (`1,159,847 CU`), return withdrawal `nD3u7J5S…` (`1,158,010 CU`) |
| Staged demo bundle scan | `proofs/v2/publicdemo/scan_bundle.py` | 0 | — | — | — | [bundle_scan.json](../proofs/v2/r19/evidence/bundle_scan.json): 36 devnet + 36 Edgenet files, 0 forbidden hits, verified `WASM_INTEGRITY` and unchanged WASM digests |
| Staged Devnet Chromium visitor test + timing gate (`127.0.0.1:29740`) | `test_public_demo_devnet.py --max-post-proving-ms 12000` | 0 | 48.77 s | 101,432 KiB | 0 | [devnet_staged_e2e.json](../proofs/v2/r19/evidence/devnet_staged_e2e.json): `sab-mt` 8 threads, deposit `5cH652DH…` (`747,215 CU`), transfer `4gNkZZue…` (`1,159,528 CU`, `8,338 ms` post-prove, 17 concurrent sends, read-back verified, no blocking close), withdrawal `2jjATvLc…` (`1,155,925 CU`, `6,163 ms` post-prove, 19 concurrent sends, `dest_after = 20,000,000`, 0 page exceptions) |
| Staged Edgenet Chromium visitor test + timing gate (`127.0.0.1:29740`) | `test_public_demo_edgenet.py --max-post-proving-ms 6000` | 0 | 29.43 s | 101,608 KiB | 0 | [edgenet_staged_e2e.json](../proofs/v2/r19/evidence/edgenet_staged_e2e.json): 100% ML-DSA-44 v2 (`0x82`), `sab-mt` 8 threads, faucet `85f07580…` (`3,898 B`), deposit `054e117a…` (`739,610 CU`, `4,238 B`), transfer `48aabc9a…` (`1,158,531 CU`, `2,228 ms` post-prove, 16 concurrent sends), withdrawal `782ea61d…` (`1,157,888 CU`, `2,027 ms` post-prove, 16 concurrent sends, vault delta `+0.040 SOL`, 0 page exceptions) |
| Staged latency measurement (`127.0.0.1:29740`, gateways `29745`/`29746`) | `measure_latency.py browser-devnet` and `browser-edgenet` | 0 | 43.83 s / 22.38 s | 101,860 / 101,696 KiB | 0 | [latency_before_after_r19.json](../proofs/v2/r19/evidence/latency_before_after_r19.json): Devnet post-proving `16,948 → 6,244 ms` transfer, `14,640 → 5,452 ms` withdrawal; Edgenet `5,196 → 1,618 ms` transfer, `5,468 → 1,358 ms` withdrawal; all 4 staging accounts closed on-chain |
| Staged demo abuse controls (`127.0.0.1:29740`) | `test_abuse_controls.py` | 0 | 23.42 s | 19,712 KiB | 0 | [abuse_controls_staged.json](../proofs/v2/r19/evidence/abuse_controls_staged.json): 27/27 pass |
| Live public latency measurement (`https://aspis.djbmaths.uk/demo/` and `/demo/edgenet/`, 2 runs each) | `measure_latency.py browser-devnet` (r1 / r2) and `browser-edgenet` (r1 / r2) | 0 | 65.91 s / 65.44 s; 27.45 s / 30.07 s | 106,784 / 106,356 KiB; 106,228 / 107,084 KiB | 0 | [latency_live_r19.json](../proofs/v2/r19/evidence/latency_live_r19.json): Devnet post-proving `6,125 / 6,716 ms` transfer, `5,644 / 6,373 ms` withdrawal; Edgenet `2,550 / 2,055 ms` transfer, `1,779 / 2,391 ms` withdrawal; 8/8 staging accounts closed on-chain; Edgenet vault `+0.040 SOL` each run |
| Live public Devnet visitor test + timing gate (`https://aspis.djbmaths.uk/demo/`) | `test_public_demo_devnet.py --demo-url https://aspis.djbmaths.uk/demo/ --max-post-proving-ms 12000` | 0 | 51.52 s | 106,048 KiB | 0 | [latency_live_r19.json](../proofs/v2/r19/evidence/latency_live_r19.json): `crossOriginIsolated = true`, deposit `5MzATR7D…` (`747,278 CU`), transfer `nPM1TGiG…` (`1,152,820 CU`, `6,002 ms` post-prove, 19 concurrent sends), withdrawal `2poCwckW…` (`1,154,797 CU`, `5,006 ms` post-prove, 19 concurrent sends, `dest_after = 20,000,000`), 2/2 staging accounts closed, 0 page exceptions |
| Live public Edgenet visitor test + timing gate (`https://aspis.djbmaths.uk/demo/edgenet/`) | `test_public_demo_edgenet.py --demo-url https://aspis.djbmaths.uk/demo/edgenet/ --max-post-proving-ms 6000 --edgenet-payer-key …` | 0 | 34.65 s | 106,968 KiB | 0 | [latency_live_r19.json](../proofs/v2/r19/evidence/latency_live_r19.json): `crossOriginIsolated = true`, 100% ML-DSA-44 v2 (`0x82`), deposit `111206a9…` (`751,689 CU`), transfer `d6fb5c7d…` (`1,153,382 CU`, `2,224 ms` post-prove, 16 concurrent sends), withdrawal `e9a2cb4c…` (`1,154,770 CU`, `2,777 ms` post-prove, 16 concurrent sends, `dest_after = 20,000,000`, vault `+0.040 SOL`), 2/2 staging accounts closed, 0 page exceptions |
| Integrity and closure check | `bash proofs/v2/pin_check_main.sh .` | 0 | — | — | — | 9/9 top-level pass (`pin_check9` 5/5, `pin_check_r19` 12/12, 419/419 closure inputs byte-identical, 292/292 REPLAY9 Lean sources byte-identical) |

## Manifests and integrity scripts

- Source manifest: [r19-sources.sha256](../proofs/v2/r19/r19-sources.sha256) (82 Client R19 source files).
- Client R19 checker: [pin_check_r19.sh](../proofs/v2/pin_check_r19.sh), invoked by [pin_check_main.sh](../proofs/v2/pin_check_main.sh).
- Rust-side file manifest: [main-files.sha256](../proofs/v2/relocate/main-files.sha256) (822 entries; zero proved-crate or on-chain changes).
- LiteSVM upgrade harness: [test_wallet_litesvm_r19.py](../proofs/v2/r19/test_wallet_litesvm_r19.py).
