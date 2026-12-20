# Independent Re-Audit of the Repaired Aspis V2 Browser Wallet (`V2-PIN-2`)

## Verdict: ACCEPT-WITH-SCOPE

We assign the verdict **ACCEPT-WITH-SCOPE** to the repaired Aspis V2 browser wallet and local relayer overlay merged into `128-bit` at commit `9009a936ad7` ([WALLET2.md](WALLET2.md) and `docs/v2-128/wallet/**`, repair commit `a3832d4c9d3`).

Independent reconstruction from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in a fresh build-host sibling directory, full release compilation, end-to-end execution, and direct re-execution of every original exploit from [REFEREE-WALLET.md](REFEREE-WALLET.md) confirm that all four severe defects (`D1` through `D4`), together with `D5`, `D7`, and `D8`, are **CLOSED**, while `D6` and `D9` are closed on the browser wallet except for two bounded operational and build-flag items. No critical or high-severity defect remains. The browser wallet itself passed every cryptographic, privacy, secret-hygiene, and hostile-scanner attack with zero secret leaks across `16` captured live private keys and note salts and zero scanner failures across `11` hostile on-chain deposits and `352` hostile or decoy payloads.

Acceptance carries explicit pre-deployment scope conditions for exposing `relayer_v2` to untrusted public traffic. Our second-round adversarial probes uncovered three medium-severity relayer hardening defects (`W1` through `W3`) and three low-severity validation, build-reproducibility, and deployment-isolation defects (`W4` through `W6`): a burst/TOCTOU overrun of `cosign_spend_lamports_per_hour` (`5.5x` configured cap) combined with a `1,500`-lamport priority-fee cap overrun when `SetComputeUnitLimit` is omitted (`W1`), permanent stranding of `478,213,200` lamports after a `SIGKILL` crash because `{base_pk}.base` saves only the 32-byte `base_seed` without the 128-bit `seed_str` needed to close staging accounts (`W2`), `120,000`-lamport per-request fee griefing on `POST /submit/async` from missing local proof verification, bump/destination preflight, and in-flight deduplication (`W3`), missing readonly enforcement on `program_id` and missing `152`-byte `ASNE` payload enforcement on `/cosign-deposit` contradicting [WALLET2.md](WALLET2.md) (`W4`), reversed `--remap-path-prefix` flag ordering in the documented WASM build command that still embeds `15` workspace path strings (`W5`), and continued co-location of `/cosign-deposit` inside the spend-relayer HTTP process (`W6`).

**Security objective status: Target not yet established.** The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) the interactive oracle proof soundness sum gives `133.546341` bits per submission without grinding, [ZK128.md](ZK128.md) bounds single-proof statistical distance below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, and SHA-256 binding sits at the generic `2^128` birthday scale. Establishing the complete contract for the compiled on-chain path still requires accepted-run refinement of `AspisV2/Funs.lean` (`d43f8547...`) to the soundness model, prover refinement of `AspisV2Prover/Funs.lean` (`4dced9af...`) to the privacy model, Pool funds-preservation refinement of `AspisV2Pool/Funs.lean` (`19acebaa...`), a multi-session campaign bound covering shared hash logs and binding assumptions, migration of the wallet to `V2-PIN-3` salt derivation (`FAERIE-V2.md`), remediation of `W1` through `W6` before public relayer exposure, and correspondence across the Solana runtime, SBF compiler, and settlement boundary.

## Measurement and Provenance Labelling

Throughout this report we separate quantities into three categories:

- **Measured:** values observed directly from our fresh sibling-directory reconstruction, release compilation, unit test runs, `v2_wallet_e2e.py` re-execution, original exploit re-runs, and new adversarial suites on `BUILD_HOST`, with every Rust build and test suite running inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j3`, release optimisation, and zero swap.
- **Estimated:** quantities computed by arithmetic scaling from measured per-request costs rather than direct execution.
- **Proved:** statements established by deterministic unit tests or direct source inspection of the pinned repository files.

All on-chain executions used local `LiteSVM 0.16.0` JSON-RPC (`with_sigverify(true)`, `1,299,999` CU cap, `262,144`-byte heap), throwaway keys, zero deployments, and zero network transactions. Both `bash docs/v2-128/pin_check2.sh .` (`33 passed, 0 failed`) and `bash docs/v2-128/pin_check.sh .` (`28 passed, 0 failed`) passed before and after this re-audit against the pinned `V2-PIN-2` Pool ELF (`af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`) and Verifier ELF (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`).

## 1. Independent Rebuild and E2E Reproduction (Measured)

We cloned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` into a new sibling workspace on `BUILD_HOST`, synchronised `docs/v2-128/`, ran `docs/v2-128/wallet/prepare_v2_wallet.sh` (all intermediate file hashes passed), and ran all builds and suites under capped `6G/8G` scopes with zero swap:

- Node regression suite (`dupnf-check-v2.test.mjs`, `ordinary-v2.test.mjs`, `poll-status-v2.test.mjs`): `14/14` passed (`115.36` ms).
- Native Rust WASM crate unit tests (`v2-browser-wallet`, release): `13/13` passed (`38.60` s compile+run).
- Native Rust relayer unit tests (`relayer_v2`, release): `2/2` passed (`23.18` s wall, `455,080` KiB RSS, `0` swaps).
- Release service binaries (`setup_v2`, `relayer_v2`: `2.00` s, `276,596` KiB RSS) and `v2-litesvm-rpc` (`2.03` s, `289,876` KiB RSS) compiled cleanly with `0` swaps.
- WASM bundle compiled with `WALLET.md:50` / `WALLET2.md:123`'s documented `RUSTFLAGS` (`--remap-path-prefix=$W=/aspis-v2 --remap-path-prefix=$HOME=BUILD_HOME`, `cargo +stable`, `1:04.38` wall, `636,600` KiB RSS, `0` swaps) to `1,870,387` bytes (SHA-256 `f24405df69148be42545754534004c9178e0069b68b680500ba45c3c79cd2b6d`), retaining `15` embedded workspace path strings (`W5`). Reversing the two flags to `--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$W=/aspis-v2` produced a `1,869,491`-byte bundle (SHA-256 `5f4ef90c8cb7afb1ee81db699ff10f2775e4ec12dc4ef358b14803cbdf050172`) with `0` host-path or workspace-path strings.
- Independent `v2_wallet_e2e.py` passed (`2:03.40` wall, `97,064` KiB driver RSS, `0` swaps): all `8/8` Chrome proofs settled below `1,299,999` CU (prove time `6.763` to `8.012` s; peak `1,270,942` CU on `withdraw_spl_fee37`, leaving `29,057` CU headroom), fresh-device rescan recovered `[800, 763, 650, 563]` (`2.776` SOL) and flagged Wallet 3's duplicate-salt pair in `1.357` s, SOL vault closed at `4,084,890,880` lamports and SPL vault closed at `634,000` raw units, `176/176` relayer transactions had `0` user pubkey leaks, `40/40` receipts had `0` leaks, and OPFS confirmed `hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, and `encRows = 31`.

## 2. Re-Execution of Original `REFEREE-WALLET.md` Exploits (`D1`–`D9`)

For every defect reported in [REFEREE-WALLET.md](REFEREE-WALLET.md), we re-executed the original exploit construction rather than relying on the repair's own regression script (`run_suite_a.py`: `0:51.75` wall, `98,640` KiB RSS, `0` swaps; `run_suite_b.py`: `0:17.25` wall, `40,416` KiB RSS, `0` swaps).

| Defect | Original Severity | Original Exploit Re-Run | Measured Result | Status |
|---|---|---|---|---|
| `D1` | Critical | Exact `ADV-7c` 2-signer v0 tx (`SystemProgram::transfer` `10` SOL from sponsor + `spl_noop(POOL_ID \|\| "AS2D")`), sent both without and with `user_signature` to SOL and SPL `relayer_v2` | SOL relayer returned `HTTP 400` (`sponsored deposit is only supported for SPL pools`); SPL relayer returned `HTTP 400` (`sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)`); `sponsor_drained = 0`, `attacker_gained = 0` | **CLOSED** (new residual defects `W1`, `W4`) |
| `D2` | Critical | Exact `ADV-7b` `152`-byte poison `AS2D` deposit (`b"BAD!\x02\x02..."`) finalised on LiteSVM, followed by Chrome scans for Main (`acct:0`) and Wallet 2 (`acct:1`) | Both wallets scanned cleanly (`main_error = null`, `w2_error = null`, `skipped_payloads = 1`); targeted commitment-mismatched X-Wing envelopes also returned `SkippedMalformed` | **CLOSED** |
| `D3` | High | `KEY-1` receipt audit with default config (`retain_receipts` omitted) and with `retain_receipts: true`, plus `window` global inspection after private transfer and withdrawal | Default `POST /demo/flow-receipt` returned `HTTP 404` (`0` files written); `18/18` retained receipts contained `0` `change_salt`, linking fields, or journal bytes; `0` secrets in `window` globals | **CLOSED** |
| `D4` | High | `ADV-3g` replay of settled `AS2REL01` body and `ADV-3h` stale-lane `AS2REL01` body submitted directly to `relayer_v2` | Replay returned `HTTP 409` (`already_spent`, `0` lamports lost); stale lane returned `HTTP 409` (`reprove`, `0` lamports lost); non-crash Stage-2 and Stage-3 failures reclaimed `100%` of staging rent (`478,178,200` and `478,093,200` lamports) | **CLOSED** (new crash/griefing defects `W2`, `W3`) |
| `D5` | Medium | `ADV-3f` MITM returning `HTTP 404` plain text `"unknown id"` on `/status/{id}`, plus killing and restarting `relayer_v2` and querying a settled job ID | Chrome returned `Outcome unknown; do not resend` with `0` `SyntaxError` and released `'aspis-v2-rpc-bridge'` Web Lock; restarted `relayer_v2` returned `HTTP 200` (`outcome = "settled"`); `4/4` Node timeout tests pass | **CLOSED** |
| `D6` | Medium | Chrome OPFS audit, live RPC method audit on spend, V1 vs V2 key-derivation comparison, Rust `ZeroizeOnDrop`/`Debug` check, and sponsor process check | `hasV1 = false`, `sessionRows = 0`, `encRows = 23`, `0` plaintext private keys/salts in OPFS; spends use `getMultipleAccounts` (`8` lanes) and `getProgramAccounts`; `Version: 2` / `aspis-wallet-seed-v2` produces distinct keys from V1; `ZeroizeOnDrop` and redacted `Debug` verified. `/cosign-deposit` remains in `relayer_v2` (`W6`) | **CLOSED** (wallet); **OPEN** (process split `W6`) |
| `D7` | Low | Source and unit check of `sample_accepted_salt_24` / `accepted_commitment_24` across deposit, recipient, and change notes | Resamples salt whenever `cm[9] == M31::ZERO` (`d7_cm9_zero_sentinel_resamples_only_salt` passed); unbounded loop rather than `64` retries noted in `W5` | **CLOSED** |
| `D8` | Low | Sponsored 2-signer SPL deposit carrying `65,000`-lamport `SetComputeUnitPrice` and reordered non-signer account keys (`D8_valid_65k_reordered_keys`), plus `ordinary-v2.test.mjs` | Accepted (`HTTP 200`) and finalised on LiteSVM; `100,001`-lamport priority fee rejected (`HTTP 400`); `2/2` Node tests pass | **CLOSED** |
| `D9` | Low | DOM `#receipt-sigs` check, full E2E relayer-tx audit, `WALLET.md` review, and clean-workspace WASM rebuild with documented `RUSTFLAGS` | `#receipt-sigs` rendered `44` elements on payment and withdrawal; `176/176` relayer txs clean; `WALLET.md` corrected; documented `--remap-path-prefix` flag order still leaked `15` workspace paths (`W5`) | **PARTIAL** (`W5` open) |

## 3. New Adversarial Attacks (`(a)` through `(d)`)

### 3.1 Attack `(a)`: Crafted Transactions Against `POST /cosign-deposit` (Measured)

We constructed `24` distinct crafted requests against a live SPL `relayer_v2` instance in `run_suite_b.py` (with valid `user_signature` from a funded SPL depositor so every request bypassed signature gating and exercised the full v0 parser, lane validator, token-account check, rate limiter, and `simulateTransaction` path). All `17` structural and account-substitution attacks were rejected with `HTTP 400`, `attacker_sol_gained_total = 0`, and `sponsor_spl_tokens_after = 50,000` (unchanged), while four edge-case attacks (`A11`, `A12`, `A17`, and `A18`) succeeded and produced defects `W1` and `W4`:

| Probe | Attack Vector | Measured HTTP Status & Behaviour | Finding |
|---|---|---|---|
| `A1`–`A4` | Extra instructions after valid `AS2D`: `SystemProgram::transfer` (`1` SOL), SPL token transfer from `sponsor_ata`, duplicate `AS2D`, `spl_noop` | All `4/4` rejected (`HTTP 400`) | Blocked |
| `A5`–`A7` | Account substitution: `vault_pk -> user_ata`, `source_token_account -> sponsor_ata` (even with attacker approved as SPL `delegate`), wrong `lane`, wrong `master`, wrong `token_program` | All `5/5` rejected (`HTTP 400`); sponsor ATA untouched (`50,000` raw) | Blocked |
| `A8`–`A10` | Writable-signer tricks: `user_authority` marked writable signer (`header[2] = 0`), `3` signers, sponsor placed at key index `1` | All `3/3` rejected (`HTTP 400`) | Blocked |
| `A11` | **Writable program accounts:** `POOL_ID` and `ComputeBudget` placed in the writable unsigned key range (`num_ro_u = 3`) | **Accepted (`HTTP 200`) and finalised on LiteSVM** | **Defect `W4`** |
| `A12` | **Omitted `SetComputeUnitLimit`:** `SetComputeUnitPrice = 500,000` micro-lamports/CU without `SetComputeUnitLimit` (vs `500,001`) | `500,001` rejected (`HTTP 400`), whereas `500,000` returned **`HTTP 200`** and debited **`111,500` lamports** (`101,500` priority fee > `100,000` cap, Agave default `203,000` CU) | **Defect `W1`** |
| `A13`–`A14` | ComputeBudget abuse: `u64::MAX` price, `100,001`-lamport priority fee, `cu_limit = 0`, `cu_limit = 1,300,000`, `RequestHeapFrame`, `SetLoadedAccountsDataSizeLimit`, duplicate limit/price, non-empty CB accounts | All `9/9` rejected (`HTTP 400`) | Blocked |
| `A15`–`A16` | Duplicate static key, unreferenced extra key, duplicate ix account index, Address Lookup Table (`alt_count = 1`), trailing byte, v1 (`0x81`) and legacy prefixes | All `7/7` rejected (`HTTP 400`) | Blocked |
| `A17` | **Malformed `AS2D` payloads via sponsor:** `0`-byte payload, `512`-byte `0xFF` garbage, and `152`-byte `b"BAD!\x02\x02..."` poison payload | All `3/3` returned **`HTTP 200`** with valid sponsor signatures, refuting [WALLET2.md](WALLET2.md) line `37` | **Defect `W4`** |
| `A18` | **Burst/TOCTOU hourly spend-cap bypass:** tight `cosign_spend_lamports_per_hour = 200,000`; burst `10` cosignatures (`110,000` lamports each) before broadcasting | Granted `10/10` cosignatures on a `1`-unit ATA and `10/10` on the funded ATA; broadcasting finalised `10/10` and debited **`1,100,000` lamports (`5.5x` the `200,000` cap)**; 11th request hit `HTTP 429` | **Defect `W1`** |

### 3.2 Attack `(b)`: Hostile Scanner Payload Sets and Decoy Stress Test (Measured)

We tested both the live Chrome WASM balance scanner over finalised LiteSVM history (`run_suite_a.py`) and a dedicated native release stress test (`referee_scanner_stress.rs`, `cargo +1.94.1 test --release --offline -j3`):

1. **On-chain hostile `AS2D` suite (`11` finalised transactions):** `0`-byte empty payload, `1`-byte (`0x00`), `5`-byte (`b"ASNE\x02"`), `6`-byte (`b"ASNE\x02\x02"`), `151`-byte truncated envelope, `152`-byte `b"BAD!\x02\x02..."`, `152`-byte valid `ASNE` v2 header with random corrupted ciphertext, `153`-byte oversized payload, `512`-byte `0xFF` garbage, `512`-byte valid header prefix with trailing garbage, and a `152`-byte `b"BAD!\x02\x02..."` deposit targeting Main's own `owner_key`. Both Main (`acct:0`) and Wallet 2 (`acct:1`) scanned cleanly with `error = null` and `skipped_payloads = 9` (`WrongHeader`; the `0`-byte payload and valid-header corrupted-ciphertext payload return `NotForKeys` without error).
2. **Targeted X-Wing, `ASC8` carrier, and decoy stress suite (`352` payloads, `22.21` ms total):** Verified `scan_note_24_resilient` and `decode_carrier_24` against authentic X-Wing ciphertexts encrypted under the victim's real public key carrying (i) bad `ASPN` magic (`InvalidPlaintext`), (ii) non-canonical M31 limb `P = 0x7fffffff` (`InvalidPlaintext`), (iii) `value = VALUE_LIMIT` (`InvalidPlaintext`), and (iv) mismatched commitment (`CommitmentMismatch`); against a valid change envelope whose `view_tag` matches the victim's `change_key` with a flipped AEAD tag byte (`NotForKeys`); against hostile `ASC8` carriers inside the Pool's `[320, 2700]`-byte window (`320` B, `2,700` B, swapped transfer/withdrawal sizes, and `1,608` B with a corrupted inner change header, all carrying valid `delivery_digest`); and against a batch of `200` full `1,248`-byte X-Wing decoys, `100` `152`-byte change decoys, `50` malformed payloads, and `2` real victim notes (`2/2` recovered, `300` `NotForKeys`, `50` `SkippedMalformed`, `0` panics, `22.21` ms).

### 3.3 Audit `(c)`: Live Secret-Material Byte-Level Capture and Grep (Measured)

During `run_suite_a.py`, we executed two shields, one private transfer to Wallet 2, one withdrawal, and Wallet 2 recovery inside Chromium while routing all traffic through full-body HTTP recording proxies in front of both `demo_server_v2` and `relayer_v2`. We captured the exact live bytes of `16` private secrets (`signin_sig`, `account/0..2` derived seeds, `nullifier_key`, `change_key`, `xwing_seed`, the transfer change salt for `663` units, the withdrawal change salt for `763` units, and the X-Wing recipient note salt for `300` units) plus the `2` public-on-chain `V2-PIN-2` deposit salts (`1,000` units each). We searched every surface for lowercase hex, uppercase hex, raw binary bytes, and base64 encodings of all `16` private secrets:

| Inspected Surface | Scope Measured | Private-Secret Hits (`16` secrets × `4` encodings) |
|---|---|---:|
| Browser `window` globals (`Object.getOwnPropertyNames`) | Full JSON walk of all non-built-in properties | **`0`** |
| `localStorage` and `sessionStorage` | All key/value entries | **`0`** |
| OPFS `aspis-v2-rpc-bridge/ledger.jsonl` & `nonces.bin` | `451,159` B ledger (`23` `enc-data` rows, `0` `session` rows) + `4` used nonce slots | **`0`** |
| Entire Chrome user-data directory on disk (`prof1/`) | All `84` files (LevelDB, OPFS backing blobs, caches, preferences) | **`0`** |
| Retained receipt files (`receipts/*.json`) | All `18` JSON receipts (`retain_receipts: true`) | **`0`** |
| All service and browser logs (`*.log`) | `validator.log`, `relayer*.log`, `server*.log`, `chrome1.log` | **`0`** |
| Relayer recovery directory (`recovery-sol/`) | Persisted `status/*.json` and `*.base` files | **`0`** |
| Captured HTTP network requests and responses | `176` non-static exchanges across `demo_server_v2` and `relayer_v2` (excluding `test-provider.json`) | **`0`** |

The `2` public `V2-PIN-2` `AS2D` deposit salts appeared only in `ledger.jsonl`'s `deposit-built`/`transaction`/chain-history rows because `V2-PIN-2` publishes deposit salts on chain inside `AS2D` instruction data (scheduled for removal in `V2-PIN-3`).

### 3.4 Attack `(d)`: Relayer Lamport Accounting on Failure Paths (Measured)

We probed every failure path on `relayer_v2` in `run_suite_b.py` and measured exact `funding_pk` lamport deltas and `recovery_dir` state:

| Failure Scenario (`relayer_v2`) | HTTP / Outcome | Staging Rent Swept (lamports) | Net `funding_pk` Delta (lamports) | `.base` Files Left | Assessment |
|---|---|---:|---:|---:|---|
| Preflight rejections (`bad_magic`, `carrier_corrupt`, `stale_lane`) | `400` / `400` / `409 reprove` | n/a | **`0`** | `0` | Clean |
| Rate limit (`submit_per_hour = 1`, 2nd request) | `429` (`rate limit`) | n/a | **`0`** | `0` | Clean |
| Stage-2 mid-upload failure (RPC proxy injects error at 5th `sendTransaction`) | `200` -> `unknown` (`closed_on_failure = true`) | `478,178,200` | `35,000` (fees only) | `0` | Clean |
| Bogus all-zero proof (`[0u8; 65372]`) | **`200`** -> Stage 3 fail (`21` txs) | `478,093,200` | **`120,000`** | `0` | **Defect `W3`** |
| Flipped `vault_bump` hint (`hints[3] ^ 1`) | **`200`** -> Stage 3 fail | `478,093,200` | **`120,000`** | `0` | **Defect `W3`** |
| Forbidden withdrawal destination (`destination == native_vault`) | **`200`** -> Stage 3 fail | `478,093,200` | **`120,000`** | `0` | **Defect `W3`** |
| Two concurrent identical submissions | **`[200, 200]`** (both funded) | `956,186,400` | **`240,000`** | `0` | **Defect `W3`** |
| **`SIGKILL` during Stage-2 upload + restart** | Restarted status `200` (`unknown`) | **`0`** | **`478,213,200` orphaned** | `1` (`32` B) | **Defect `W2`** |

## 4. Numbered List of Residual and Newly Discovered Defects (`W1`–`W6`)

### W1 (Medium): `/cosign-deposit` Burst/TOCTOU Hourly Spend-Cap Bypass and Omitted-`SetComputeUnitLimit` Fee Overrun

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:547-554, 836-864, 1988-2038`.
- **Cause:** First, `Limiter::admit_cosign` compares `start_sponsor_total.saturating_sub(bal)` against `cosign_spend_lamports_per_hour` using only the current on-chain balance without reserving committed lamports for previously returned sponsor signatures that have not yet landed on chain, and without limiting unbroadcast signatures per `source_token_account`. Second, when `SetComputeUnitLimit` is omitted, `validate_cosign_structural` defaults `cu_limit` to `200,000`, whereas Agave allocates `200,000 + 3,000 = 203,000` CU for `[SetComputeUnitPrice, AS2D]`.
- **Measured impact (`A18`, `A12`):** Under `cosign_spend_lamports_per_hour = 200,000`, an attacker collected `10` cosignatures (`110,000` lamports each) before broadcasting and debited `1,100,000` lamports (`5.5x` the configured hourly cap); a `1`-unit ATA also received `10` independent cosignatures for the same single unit. Omitting `SetComputeUnitLimit` with `SetComputeUnitPrice = 500,000` returned `HTTP 200` and debited `111,500` lamports (`101,500` priority fee, exceeding the `100,000` cap).
- **Required fix:** Track cumulative committed `max_tx_cost` inside `LimitWindow` (subtracting from remaining hourly budget immediately on admission rather than relying solely on lagged on-chain `getBalance`), rate-limit or serialise cosigns per `(user_authority, source_token_account)`, and require an explicit `SetComputeUnitLimit` instruction whenever `SetComputeUnitPrice` is present (or default `cu_limit` to at least `203,000` / reject omitted `SetComputeUnitLimit`).

### W2 (Medium): `SIGKILL` Crash Permanently Strands `478,213,200` Lamports and `{base_pk}.base` Omits `seed_str`

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:1596-1604, 2276-2279`.
- **Cause:** Before Stage 1 funding, `process_payment` persists only the `32`-byte `base_seed` to `{recovery_dir}/{base_pk}.base` and never persists the random 128-bit `seed_str` used to derive `proof_pk` (`Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.upload)`) and `vcheck_pk` (`Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.verifier)`) and required by `upload_close_ix` and `verifier_close_checkpoint_ix`. In addition, `main()` never scans `recovery_dir` at startup to close and sweep orphaned staging accounts.
- **Measured impact (`Attack d / D-7`):** Sending `SIGKILL` immediately after Stage 1 funding and restarting `relayer_v2` left `478,213,200` lamports stranded on chain and a single `32`-byte `{base_pk}.base` file lacking `seed_str`.
- **Required fix:** Persist a JSON or fixed binary record `{base_seed, seed_str, proof_pk, vcheck_pk}` (mode `0o600`, fsynced) before Stage 1, and run `cleanup_staging` on startup for every retained recovery record in `recovery_dir`.

### W3 (Medium): Missing Host Proof Verification, Bump/Destination Preflight, and In-Flight Deduplication on `POST /submit/async`

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:1126-1391, 2128-2180`.
- **Cause:** `parse_and_validate_submission` and `preflight_submission` never run local host STARK verification (`f5w24_one_tx::verify_unobserved`), never check `hints[2..4]` (`vault_auth_bump`, `vault_bump`) against canonical derived PDAs, never validate withdrawal `destination_token_account` (rejecting vault/payout aliases, non-plain SOL accounts, below-rent empty destinations, or wrong-mint SPL ATAs), and never reject duplicate in-flight nullifiers or concurrent submissions targeting the same output lane.
- **Measured impact (`Attack d / D-2..D-5`):** An all-zero `65,372`-byte proof, a flipped `vault_bump`, and a withdrawal targeting `native_vault` each returned `HTTP 200`, ran `21` transactions, reclaimed `478,093,200` lamports of rent, and burned `120,000` lamports of relayer SOL fees (`60,000,000` lamports/hour estimated at `submit_per_hour = 500`). Two concurrent identical submissions both passed preflight and burned `240,000` lamports.
- **Required fix:** Run `f5w24_one_tx::verify_unobserved` against the live snapshot in `preflight_submission`, validate `hints[2..4]` and withdrawal destination accounts before funding, and track active in-flight `(nullifier, output_lane)` keys inside `Limiter`.

### W4 (Low): `/cosign-deposit` Permits Writable `program_id` Accounts and Arbitrary `0..=512`-Byte `AS2D` Payloads

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:414-415, 556-565`; inaccurate claim at `docs/v2-128/WALLET2.md:37`.
- **Cause:** `decode_v0_message` discards `is_signer` and `is_writable` when reading `program_id` (`let (program_id, _, _) = key_meta(prog_idx)?;`), and `validate_cosign_structural` calls only `decode_pair_forest_deposit_w24_instruction`, which accepts any `0..=512`-byte opaque payload without checking `payload_len == 152` or an `ASNE` v2 change envelope header.
- **Measured impact (`A11`, `A17`):** Messages marking `POOL_ID` and `ComputeBudget` writable (`A11`), and messages carrying `0`-byte, `512`-byte `0xFF` garbage, and `152`-byte `b"BAD!\x02\x02..."` payloads (`A17`), all received `HTTP 200` sponsor signatures, directly contradicting [WALLET2.md](WALLET2.md) line `37`.
- **Required fix:** Enforce `!is_signer && !is_writable` on every instruction's `program_id` in `decode_v0_message` / `validate_cosign_structural`, and either validate `dep.encrypted_note_payload_len == 152` plus `validate_envelope_header(payload, false)` in `validate_cosign_structural` or correct [WALLET2.md](WALLET2.md) line `37`.

### W5 (Low): Reversed `--remap-path-prefix` Order Leaks `15` Workspace Path Strings and Minor `WALLET2.md` Discrepancies

- **Location:** `docs/v2-128/WALLET.md:50`, `docs/v2-128/WALLET2.md:36, 37, 113, 123`.
- **Cause:** `rustc` evaluates `--remap-path-prefix` rules in reverse order (last matching prefix wins). Because `$W` lies under `$HOME`, passing `--remap-path-prefix=$W=/aspis-v2 --remap-path-prefix=$HOME=BUILD_HOME` causes `$HOME` to match first and emit `BUILD_HOME/project-offloads/.../<workspace>/...` strings.
- **Measured impact:** Building with the documented flag order embedded `15` workspace path strings (`1,870,387` B, SHA-256 `f24405df...`). Reversing the two flags to `--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$W=/aspis-v2` eliminated all `15` strings (`0` leaks, `1,869,491` B, SHA-256 `5f4ef90c...`). Minor documentation inaccuracies also remain in [WALLET2.md](WALLET2.md): line `36` cites `SetComputeUnitLimit <= 1,400,000` (code enforces `<= 1,299,999`), line `37` cites unimplemented `payload_len == 152` / `ASNE` checks (`W4`), and line `113` states salt retries are bounded at `64` (`note_format_v2.rs:307` uses an unbounded `loop`).
- **Required fix:** Reverse the `--remap-path-prefix` order in [WALLET.md](WALLET.md) and [WALLET2.md](WALLET2.md), re-record the reproducible WASM SHA-256, and align the three sentences in [WALLET2.md](WALLET2.md) with the code.

### W6 (Low, Operational Scope): `/cosign-deposit` Remains Co-Located in the Spend-Relayer HTTP Process

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:2107-2110` (residual item from [REFEREE-WALLET.md](REFEREE-WALLET.md) `D6`).
- **Impact:** Serving sponsored SPL deposit cosigning (which receives `user_authority` and `source_token_account`) inside the same HTTP server process as `POST /submit/async` lets a compromised relayer correlate depositor identities with spend-submission IP and timing metadata.
- **Required fix:** Split `/cosign-deposit` into an independent sponsor service (or disable it on spend-relayer instances) before live multi-user deployment.

## Where This Comes From

This independent re-audit inspected branch `v2-128-walletref2` at commit `9009a936ad7` (merging repair commit `a3832d4c9d3`) against base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and pinned `V2-PIN-2` ELFs `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` (`aspis_pool.so`) and `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` (`aspis_r1_cost_probe_program.so`). All builds, unit tests, `v2_wallet_e2e.py` re-execution, original exploit reproductions (`run_suite_a.py`), crafted `/cosign-deposit` and relayer-lamport suites (`run_suite_b.py`), and native scanner stress tests (`referee_scanner_stress.rs`) ran in a fresh sibling workspace on `BUILD_USER@BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, throwaway keys, and local `LiteSVM 0.16.0` JSON-RPC only.
