# Aspis V2 browser wallet defect remediation (`WALLET2`, `V2-PIN-2`)

This document records the remediation and regression verification of defects `D1` through `D9` identified in [REFEREE-WALLET.md](REFEREE-WALLET.md) against the `V2-PIN-2` browser wallet overlay under `docs/v2-128/wallet/`. All fixes stay inside `docs/v2-128/wallet/`; no file in `v2-pin1.sha256` (`170` files) or `v2-pin2.sha256` (`26` files) was modified. Both `bash docs/v2-128/pin_check2.sh .` (`33/33`) and `bash docs/v2-128/pin_check.sh .` (`28/28`) pass, and the pinned `V2-PIN-2` Pool (`af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`) and Verifier (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`) ELFs are unchanged.

Target not yet established. The project objective remains more than `128` bits of classical attack-work security without grinding and at most `1,300,000` CU for verification and settlement in one Solana transaction after proof staging. This round resolves the wallet and relayer defects `D1`–`D9` against `V2-PIN-2`; establishing the full end-to-end security contract still requires completing the remaining `V2-PIN-2` and `V2-PIN-3` formal obligations (`FAERIE-V2.md`, Aeneas/Lean refinements, multi-submission campaign bounds, and compiler correspondence).

Quantities below are labelled as **measured** (observed from compiled execution on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes using `LiteSVM 0.16.0` and throwaway keys) or **proved** (established by deterministic unit tests or source inspection).

## 1. Defect-to-fix summary matrix

| ID | Severity | Defect summary | Primary files changed | Regression test(s) | Measured / proved result |
|---|---|---|---|---|---|
| `D1` | Critical | `POST /cosign-deposit` blindly signed any 2-signer v0 message starting with `deposit_sponsor` | `wallet/service/src/bin/relayer_v2.rs`, `wallet/web/flow-worker.js` | `relayer_v2::tests::d1_d8_cosign_validator_rejects_drain_and_accepts_valid_spl`; `v2_wallet_adversarial.py` (`adv_7c`) | **Proved** (`1/1` Rust unit) & **measured**: SOL drain, SPL drain, sneaky extra transfer, excess priority fee, and missing user sig all `HTTP 400`; `attacker_lamports_gained = 0` |
| `D2` | Critical | Any malformed `AS2D` or commitment-mismatched `ASC8` payload aborted scanning for all wallets | `wallet/src/envelope_v2.rs`, `wallet/src/balance_v2.rs`, `wallet/src/balance_summary_v2.rs` | `envelope_v2::tests::d2_malformed_and_commitment_mismatched_payloads_skipped_not_fatal`; `v2_wallet_adversarial.py` (`adv_7b`) | **Proved** (Rust unit) & **measured**: poisoned on-chain deposit skipped (`skipped_payloads = 1`, `["WrongHeader"]`); both wallets scanned cleanly (`error = null`, Wallet 2 recovered `300`) |
| `D3` | High | `change_salt` and private spend/journal metadata leaked to `window.demoResult`, `/demo/flow-receipt`, and disk | `wallet/web/flow-worker.js`, `wallet/src/local_payment_v2.rs`, `wallet/demo_server_v2.py` | `v2_wallet_e2e.py` receipt audit; `v2_wallet_adversarial.py` (`key_1`) | **Measured**: `40` E2E + `29` adversarial receipts audited -> `0` secret leaks, `0` OPFS journal leaks, `window_globals_clean = true`; `/demo/flow-receipt` returns `404` unless `retain_receipts: true` |
| `D4` | High | No pre-funding validation; no Stage-4 close/sweep on failure (`478,208,200` lamports leaked per failure); stale lane misclassified as `"unknown"` | `wallet/service/src/bin/relayer_v2.rs` | `relayer_v2::tests::d4_submission_validator_rejects_bad_pool_carrier_and_hints`; `v2_wallet_adversarial.py` (`adv_3g`, `adv_3h`, `adv_4`, `adv_1b`) | **Proved** (Rust unit) & **measured**: replay/stale/carrier preflight `0` lamports spent (`HTTP 409`/`400`); in-flight stale race & tampers reclaim `478,093,200` lamports (`100%` staging rent) and classify stale lane as `"reprove"` |
| `D5` | Medium | `/status/{id}` polling ignored `!r.ok`, lacked a timeout, and lost job state across relayer restarts | `wallet/web/relayer-poll.js`, `wallet/web/flow-worker.js`, `wallet/service/src/bin/relayer_v2.rs` | `wallet/test/poll-status-v2.test.mjs` (`4/4`); `v2_wallet_adversarial.py` (`adv_3`) | **Proved** (`4/4` Node) & **measured**: `HTTP 404` maps cleanly to `"Outcome unknown; do not resend"` without `SyntaxError`; killed+restarted relayer serves persisted `"settled"` status from disk |
| `D6` | Medium | Plaintext `nullifier_key` and unused `session` keys in shared V1 OPFS dir `'aspis-rpc-bridge'`; single-lane/marker RPC leaks; unredacted/unzeroised Rust secrets; V1 sign-in domain | `wallet/web/{rpc_bridge,keys,flow-worker,guards-worker}.js`, `wallet/src/{note_format_v2,envelope_v2,balance_v2,balance_summary_v2,local_payment_v2,rpc_bridge,browser_flow_v2}.rs` | Rust unit tests (`d6_zeroize_on_drop_and_redacted_debug`, `d6_opfs_seal_open_roundtrip_and_tamper_rejection`, `d6_rpc_reads_are_lane_and_marker_independent`); E2E + `adv` OPFS & RPC audits | **Proved** (`3/3` Rust) & **measured**: `hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, `encRows = 31` (E2E) / `38` (adv); spends issue `getMultipleAccounts` (`0..8`) and `getProgramAccounts` |
| `D7` | Low | Change notes did not resample salt for `cm[9] != 0` (`FAERIE-V2.md` §3.1 sentinel) | `wallet/src/note_format_v2.rs` | `note_format_v2::tests::d7_cm9_zero_sentinel_resamples_only_salt` | **Proved** (Rust unit): deterministic resampling skips any salt yielding `cm[9] == 0` for deposit, recipient, and change notes |
| `D8` | Low | `rpc_bridge.js` rejected priority fees (`SetComputeUnitPrice`) or key reordering on sponsored SPL deposits | `wallet/web/ordinary.js`, `wallet/web/rpc_bridge.js`, `wallet/service/src/bin/relayer_v2.rs` | `wallet/test/ordinary-v2.test.mjs` (`2/2`); `relayer_v2` unit test; `v2_wallet_adversarial.py` (`adv_7c`) | **Proved** (`2/2` Node + Rust) & **measured**: sponsored SPL deposit with `65,000`-lamport priority fee returns `HTTP 200` and finalises; `200,000` lamports rejected (`HTTP 400`) |
| `D9` | Low | Missing `#receipt-sigs` DOM rendering; narrow E2E privacy audit; unremapped WASM build paths; `WALLET.md` inaccuracies | `wallet/web/page.js`, `wallet/v2_wallet_e2e.py`, `WALLET.md` | E2E `#receipt-sigs` + `176`-tx privacy audit; `adv_1a` (`44` DOM nodes); `strings` host-path check | **Measured**: `#receipt-sigs` rendered on every payment; all `176` relayer txs audited (`0` user pubkey leaks); `0` host-path leaks in `v2_browser_wallet_bg.wasm` |

## 2. Detailed analysis of defects and fixes

### 2.1 Defect `D1`: Sponsored SPL deposit cosigner validation (line-by-line V1 comparison)

In the pre-remediation `relayer_v2.rs`, `POST /cosign-deposit` checked only four header bytes (`raw[0] == 0x80`, `raw[1] == 2`, `raw[5] == sp_pk`). It never decoded the Solana v0 account list, instruction list, or `AS2D` payload, allowing an arbitrary `SystemProgram::Transfer` from `deposit_sponsor` to an attacker.

V1's `crates/aspis-wallet/src/bin/relayer.rs` does not expose a `/cosign-deposit` endpoint because the V1 browser wallet supported only native SOL deposits (where the connected wallet is the sole signer and fee payer). V1's deposit ABI, account-ordering, and validation rules live in `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:195-245, 827-880` and `crates/aspis-wallet/src/deposit.rs:20-122`, while V1's relayer admission rate and spend caps live in `crates/aspis-wallet/src/bin/relayer.rs:846-872`. We ported every applicable check into `docs/v2-128/wallet/service/src/bin/relayer_v2.rs` (`decode_v0_message`, `validate_cosign_structural`, `validate_cosign_against_lane`, and `handle_cosign_deposit`):

| Check | V1 reference (`file:line`) | V2 `relayer_v2.rs` enforcement |
|---|---|---|
| SPL-only scope (SOL deposits need no sponsor) | `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:195-245` (readonly `source_authority` applies only to SPL) | `handle_cosign_deposit` rejects with `HTTP 400` whenever `cfg.mint == NATIVE_SOL_ASSET_MINT` |
| Strict Solana v0 wire decode, zero ALTs, exact trailing-byte check | `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:827-880` | `decode_v0_message` parses version `0x80`, header `[2, 1, r_u]`, compact-u16 key count, `32`-byte keys, recent blockhash, compiled instructions, and requires `alt_count == 0` and exact EOF |
| Exact signer roles: index `0` writable `deposit_sponsor`, index `1` readonly `user_authority` (`!= sponsor`) | `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:222, 234` (`AccountMeta::new_readonly(source_authority, true)`) | Enforced in `validate_cosign_structural`: `num_req == 2`, `num_ro_s == 1`, `keys[0] == sp_pk`, `keys[1] != sp_pk`, and `sp_pk` never appears at any other key index |
| Exact instruction allowlist: zero or one `SetComputeUnitLimit` (`<= 1,400,000`), zero or one `SetComputeUnitPrice`, and exactly one `AS2D` instruction targeting `cfg.pool` | `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:827-880`; `docs/v2-128/wallet/web/ordinary.js` | Any extra instruction (including `SystemProgram::Transfer`, SPL transfer, or duplicate `AS2D`) fails with `HTTP 400`; total priority fee (`cu_limit * micro_lamports / 1_000_000`) capped at `MAX_SPONSOR_PRIORITY_LAMPORTS = 100_000` |
| Exact `AS2D` wire format and payload bounds | `crates/aspis-wallet/src/deposit.rs:20-122`; `programs/aspis-pool/src/pair_forest.rs` | Checks `AS2D` magic `b"AS2D"`, `version == 1`, `lane < 8`, canonical `M31[10]` commitment, `0 < units <= 1_000_000_000`, `payload_len == 152`, valid `ASNE` v2 change envelope header, and exact data length |
| Exact SPL `AS2D` account list (`10` accounts normal, `11` accounts genesis/rollover) with derived PDAs | `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:206-245` | Checks `[master, lane, cur_page, (next_page), mint, vault_ata, user_ata, user_authority, token_program, sp_pk, system_program]` against live on-chain `lane.tree.next_leaf_index` and derived PDAs (`master`, `lane`, `root_page(cur)`, `root_page(next)`, `vault_ata`); sponsor appears ONLY as `rent_payer` at index `9`/`10` and NEVER as `source_token_account` or `source_authority` |
| On-chain SPL source token account validation | `crates/aspis-wallet/src/deposit.rs:20-122` | Reads `user_ata` via `getAccountInfo`: owner must be `LEGACY_SPL_TOKEN_PROGRAM_ID`, `len == 165`, `mint == cfg.mint`, `owner == user_authority`, `state == 1` (initialized), `amount >= units * cfg.unit` |
| Depositor signature authenticity | Required for sigverify simulation and anti-griefing | Browser (`flow-worker.js`) signs the message first and sends `{message, user_signature}`; relayer runs `VerifyingKey::verify_strict` before simulating or spending sponsor budget |
| Hourly rate and spend caps on sponsor | `crates/aspis-wallet/src/bin/relayer.rs:846-872` | `Limiter::admit_cosign` caps cosign requests per hour (`cosign_per_hour`) and lamport spend per hour (`cosign_spend_lamports_per_hour`), failing closed on RPC balance read failure |
| Pre-sign simulation | Defence-in-depth against failing txs draining sponsor fees | Relayer signs with `sp_kp` and calls `simulateTransaction` on the fully signed 2-signer v0 wire transaction; returns `HTTP 400` if `meta.err != null`, returning `sp_sig` only if simulation succeeds |

In `v2_wallet_adversarial.py` (`adv_7c`), the referee's SOL sponsor-drain exploit, an SPL sponsor-drain exploit, a valid SPL `AS2D` with an appended `SystemProgram::Transfer`, an SPL deposit with `200,000` lamports priority fee, and an SPL deposit missing `user_signature` all return `HTTP 400` with `attacker_lamports_gained = 0`, while a valid SPL deposit carrying a `65,000`-lamport priority fee returns `HTTP 200` and finalises (`sponsor_lamports_delta_valid_tx_only = 75,000`: `10,000` base 2-signer fee plus `65,000` priority fee).

### 2.2 Defect `D2`: Resilient history scanning

Previously, `scan_note_24` propagated `Err(WrongHeader | WrongLength | InvalidPlaintext | CommitmentMismatch)` through `?` in `balance_v2.rs`, so a single adversarial `AS2D` transaction with a bogus 44-byte payload (`b"BAD!" + 0xAA * 40`) broke balance scanning for every wallet on the pool.

We introduced `ScanPayloadOutcome24::{Recovered, NotForKeys, SkippedMalformed(Envelope24Error)}` and `scan_note_24_resilient` in `docs/v2-128/wallet/src/envelope_v2.rs`. In `docs/v2-128/wallet/src/balance_v2.rs`, every untrusted on-chain `AS2D` payload and every `ASC8` recipient/change envelope is scanned via `scan_note_24_resilient`; malformed, truncated, wrong-version, or commitment-mismatched payloads increment `skipped_payloads` and record `(kind, lane, leaf_index, reason)` without aborting the scan. `balance_summary_v2.rs` surfaces `skipped_payloads` and `skipped_payload_records` in the display summary.

Both `d2_malformed_and_commitment_mismatched_payloads_skipped_not_fatal` (testing short, wrong-magic, wrong-version, and commitment-mismatched X-Wing payloads) and `v2_wallet_adversarial.py` (`adv_7b`, posting the referee's exact `b"BAD!" + 0xAA * 40` poison deposit on chain) pass: both Main Wallet and Wallet 2 scan with `error = null`, `skipped_payloads = 1`, `recorded_reasons = ["WrongHeader"]`, and preserve their exact balances (`300` units recovered for Wallet 2).

### 2.3 Defect `D3`: Zero secret or linking leaks in globals, receipts, and HTTP posts

Previously, `flow-worker.js` returned `change_salt` inside `outcome` (which `page.js` copied to `window.demoResult`), POSTed full `outcome` and OPFS `journal` text to `/demo/flow-receipt`, and `demo_server_v2.py` wrote those JSON files to disk unconditionally.

We eliminated all secret and linking exposures across all three surfaces:

1. `local_payment_v2.rs` includes only the public `change_commitment` (40-byte hex digest) in settlement output so equal-withdrawal regression checks verify distinct change notes without ever exposing `change_salt`.
2. `flow-worker.js` never puts `change_salt`, `nullifier_key`, `xwing_seed`, `change_key`, `refund_destination`, or `session` into `outcome` or `window.demoResult`, constructs an allowlisted minimal `receiptOutcome` (`ok`, `error`, `proof_seconds`, `proof_bytes`, `attempt`, `verify_cu`, `compute_units`, `provider_signatures`, `transactions_sent`, `ledger`, `scanned`, `step_seconds`), and sends `journal: ""` on every `flow-receipt` POST.
3. `demo_server_v2.py` disables `/demo/flow-receipt` by default (returning `HTTP 404`) unless `retain_receipts: true` is explicitly set in the harness configuration.

In the E2E run (`40` receipts) and adversarial run (`29` receipts), automated audits over all `69` retained receipt files confirmed `0` secret keys, `0` linking fields (`verify_sig`, `nullifier`, `request`, `refund_destination`), and `0` OPFS journal bytes, and browser inspection confirmed `window.demoResult`, `window.syncResult`, and `window.__dbg()` contain no secret material.

### 2.4 Defect `D4`: Relayer preflight, Stage-4 close/sweep on failure, and lamport accounting

Previously, `relayer_v2.rs` accepted any raw `AS2REL01` body without checking the pool, domain, carrier digest, nullifier marker, or output-lane sequence; aborted before Stage 4 whenever Stage 2 or Stage 3 failed (leaking `478,208,200` lamports of staging rent per failed submission); and returned `"unknown"` instead of `"reprove"` when a concurrent transaction advanced the target output lane.

We ported V1's submission validation (`crates/aspis-wallet/src/relayer.rs:50-66, 108-140`), admission limiter (`crates/aspis-wallet/src/bin/relayer.rs:846-872`), preflight checks (`crates/aspis-wallet/src/bin/relayer.rs:891-907`), and guaranteed Stage-4 cleanup into `docs/v2-128/wallet/service/src/bin/relayer_v2.rs`:

1. **Pre-RPC structural validation (`parse_and_validate_submission`)**: decodes `PairForestTerminalRequest24` and `PairVerifiedAfterstate24`, checks `pool`, `master`, `deployment_domain`, `verifier_profile`, `verifier_release`, `asset_id`, `fee_amount`, `fee_payout_token_account`, derived `output_lane`, F4 zero-fee zero-vault-hint parity, canonical `ASC8` v2 header/length (`1,608` B transfer / `360` B withdrawal), inner `ASNE` v2 envelope headers, and exact `SHA-256("aspis-delivery-digest-v1" || carrier[208..]) == delivery_digest`. Any failure returns `HTTP 400` before touching RPC or lamports.
2. **On-chain preflight (`preflight_submission`)**: reads the deterministic B1 nullifier marker PDA (rejecting with `HTTP 409`, `outcome: "already_spent"` if present), reads the live `ASPF24L1` output lane (rejecting with `HTTP 409`, `outcome: "reprove"` if `lane.tree.next_leaf_index + 1 != afterstate.next_pair_index`), reads the `ASPF24C1` checkpoint account (verifying `checkpoint_sequence` and `anchor_root` against the live checkpoint / retained root page), and verifies bump hints. Any failure rejects before Stage 1 with **`0` lamports spent**.
3. **Admission limiter (`Limiter::admit_submit`)**: enforces `submit_per_hour`, `spend_lamports_per_hour`, `max_in_flight`, and live balance sufficiency across in-flight reservations (`HTTP 429` when exceeded).
4. **Durable base-key retention and unconditional Stage-4 close/sweep (`cleanup_staging`)**: before Stage 1, `relayer_v2` writes `{recovery_dir}/{base_pk}.base` with `0o600` permissions and `sync_all`. After Stage 1–3 complete or fail on any path, `cleanup_staging` executes `upload.close` (`proof_pk -> base_pk`), `verifier.close` (`vcheck_pk -> base_pk`), and a full `SystemProgram::Transfer` sweeping the residual balance of `base_pk` back to `funding_pk`, then removes `{base_pk}.base` only after the sweep confirms.
5. **Accurate Stage-3 failure classification (`classify_stage3_failure`)**: maps Pool `Custom(1095966723)` (`0x4153_2003`, `StateHistoryMismatch`) and post-failure lane advancement to `"reprove"`, and maps `Custom(1095966758)` (`0x4153_2026`, `NullifierAlreadyConsumed`) or marker presence to `"already_spent"`.

#### Measured relayer lamport accounting (`v2_wallet_adversarial.py`, `LiteSVM 0.16.0`)

Staging transfer per submission is `478,203,200` lamports (`462,250,080` proof account rent plus `13,183,680` vcheck account rent plus `2,769,440` fee/base buffer), plus `10,000` lamports paid by `funding_pk` for the `2`-signature Stage-1 open transaction. At `5,000` lamports per signature, a full in-flight Stage 1–4 failure cycle consumes exactly `24` signatures (`2` on Stage-1 open, `19` on Stage-2 upload writes, `1` on the rejected Stage-3 verify transaction, `1` on Stage-4 `upload.close` + `verifier.close`, and `1` on the Stage-4 `SystemProgram::Transfer` sweep) = `120,000` lamports total transaction fees, sweeping `478,093,200` lamports (`100%` of staging rent and unused buffer) back to `funding_pk`.

| Scenario (`v2_wallet_adversarial.py`) | Before fix (lamports lost) | After fix: HTTP / outcome | Staging rent reclaimed (lamports) | Net lamport delta (lamports) |
|---|---:|---|---:|---:|
| `adv_3g`: Replay already-spent submission | `478,208,200` | `HTTP 409` / `"already_spent"` | n/a (never funded) | **`0`** |
| `adv_1b`: Second device double-spend race | `478,208,200` | `HTTP 409` / `"already_spent"` | n/a (never funded) | **`0`** |
| `adv_4d`: Tampered `ASC8` carrier (`delivery_digest` mismatch) | `478,208,200` | `HTTP 400` / rejected | n/a (never funded) | **`0`** |
| `adv_3h` (a): Stale output lane at submit time | `478,208,200` (and `"unknown"`) | `HTTP 409` / `"reprove"` | n/a (never funded) | **`0`** |
| `adv_3h` (b): In-flight stale lane race (`test_upload_delay_ms=1500`) | `478,208,200` (and `"unknown"`) | Stage 3 fail -> `"reprove"` | **`478,093,200`** (`100%` rent) | `120,000` (tx fees only) |
| `adv_4a`/`4b`/`4c`: In-flight tampered dest / fee / payout | `478,208,200` each | Stage 3 fail -> `"unknown"` | **`478,093,200`** (`100%` rent) | `120,000` (tx fees only) |

### 2.5 Defect `D5`: Status polling (`r.ok` + timeout) and restart persistence

Previously, `flow-worker.js` called `await (await fetch('relayer/status/'+id)).json()` without checking `r.ok` or bounding wall time, and `relayer_v2` stored job status only in an in-memory `HashMap`.

We extracted `pollRelayerStatus` into `docs/v2-128/wallet/web/relayer-poll.js` with `r.ok` checking, safe JSON parsing (`try { JSON.parse(text) }`), bounded transient `5xx` retries (`maxTransientErrors = 5`), immediate clean termination on `4xx` (such as `404 "unknown id"` -> `"unknown"`), and a hard `timeoutMs` deadline (`180_000` ms default). On the server, `BoardStore` in `relayer_v2.rs` persists every status transition atomically to `{recovery_dir}/status/{id}.json` (`0o600` + `sync_all`) and reloads all persisted status records at startup.

Unit tests in `docs/v2-128/wallet/test/poll-status-v2.test.mjs` (`4/4`) prove clean handling of `HTTP 404` plain text, malformed `HTTP 200` bodies, unbounded stalls (`timeoutMs`), and transient `503` recovery. In `v2_wallet_adversarial.py` (`adv_3`), killing and restarting `relayer_v2` preserved the completed job's `"settled"` status (`d5_status_persisted_across_restart = true`), and an injected `HTTP 404` mapped cleanly to `"Outcome unknown; do not resend"`.

### 2.6 Defect `D6`: OPFS isolation & encryption, RPC lane/marker privacy, and secret zeroisation

We resolved all five parts of `D6`:

1. **Separate V2 OPFS directory and removal of unused `session` keys**: `web/rpc_bridge.js` uses `'aspis-v2-rpc-bridge'` (never touching V1's `'aspis-rpc-bridge'`) and no longer generates or persists Ed25519 `session` keys.
2. **Encrypted OPFS cache & no `nullifier_key` on disk**: `src/envelope_v2.rs` adds `opfs_seal_bytes` and `opfs_open_bytes` (HKDF-SHA256 + ChaCha20-Poly1305 keyed from in-RAM `change_key`, bound to the storage key via AAD, wire format `"ASOP" || v1 || nonce12 || ct || tag16`), exposed via WASM `opfs_seal`/`opfs_open`. `balance_summary_v2.rs`, `balance_v2.rs`, and `browser_flow_v2.rs` omit `"key"` (`nullifier_key`) from all serialised note objects; `flow-worker.js` encrypts all note/pending/held caches via `secretBridge` (`kind: 'enc-data'`), strips spending keys before persistence, and injects `identity.key` into `v.input` solely in worker RAM right before `BrowserPayment`.
3. **Separate V2 sign-in domain**: `web/keys.js` uses `Version: 2` and `aspis-wallet-seed-v2` so V1 and V2 wallet signatures cannot cross-derive keys.
4. **Lane- and marker-independent RPC reads**: `src/local_payment_v2.rs` replaces single-lane `getAccountInfo` and single-marker `getAccountInfo` with `read_all_8_lanes_24` (reading all `8` `ASPF24L1` lanes in fixed order `0..8` in a single `getMultipleAccounts` call) and `read_program_accounts` (bulk-reading `ASNF24V1` markers via `getProgramAccounts` with `memcmp` on magic `BvjpmSwK1yr` and `master`, matching V1's scan path). Both `prepare_24` and `verify_settlement_24` use these bulk reads so an RPC observer cannot infer the output lane or spent nullifier from account queries.
5. **Memory zeroisation and redacted `Debug`**: `NoteOpening24` and `OwnedNote24` in `note_format_v2.rs` implement `ZeroizeOnDrop` and custom `Debug` (redacting `salt` and `nullifier_key`), and `envelope_v2.rs` wraps derived AEAD `km`, `key`, `nonce`, and plaintext buffers in `Zeroizing`.

All three Rust unit tests (`d6_zeroize_on_drop_and_redacted_debug`, `d6_opfs_seal_open_roundtrip_and_tamper_rejection`, `d6_rpc_reads_are_lane_and_marker_independent`) pass, and both E2E and adversarial runs verify `hasV1 = false`, `sessionRows = 0`, `plaintextKey = 0`, `plaintextSalt = 0`, `encRows > 0`, and RPC calls `["getMultipleAccounts", "getAccountInfo", "reserve_nonce", "getProgramAccounts", "getMultipleAccounts"]` (the single `getAccountInfo` reads only the public checkpoint PDA).

### 2.7 Defect `D7`: `cm[9] != 0` salt resampling (Faerie Gold sentinel)

`src/note_format_v2.rs` now routes deposit, recipient, and change note salt generation through `accepted_commitment_24` / `sample_accepted_salt_24`, resampling the salt whenever `cm[9] == M31::ZERO` (bounding retries at `64`; the per-trial collision probability is `2^(-31)`). Rust unit test `d7_cm9_zero_sentinel_resamples_only_salt` proves that a salt producing `cm[9] == 0` is rejected and resampled while preserving all other note fields.

### 2.8 Defect `D8`: Bounded priority fees in sponsored SPL deposits

`web/ordinary.js` (`sameDeposit`, `checkedDeposit`) was generalised to accept `2`-signer sponsored SPL deposits (`numRequiredSignatures === 2`, `numReadonlySignedAccounts === 1`), permitting a single wallet-inserted `SetComputeUnitPrice` instruction up to `MAX_SPONSOR_PRIORITY_LAMPORTS = 100_000n` and non-signer key reordering while rejecting excess priority fees, changed co-signers, or extra instructions. `web/rpc_bridge.js` (`submitSponsored`) now routes through `sameDeposit`, and `relayer_v2.rs` enforces the matching `100,000`-lamport ceiling on the server. Verified by `test/ordinary-v2.test.mjs` (`2/2`), `relayer_v2`'s unit test, and `v2_wallet_adversarial.py` (`adv_7c`).

### 2.9 Defect `D9`: `#receipt-sigs`, expanded privacy audit, WASM path remapping, and `WALLET.md`

- `web/page.js` now populates `#receipt-sigs` with clickable links (or spans on localnet) for every payment signature; `v2_wallet_e2e.py` asserts `#receipt-sigs` is non-empty on every private spend and withdrawal, and `adv_1a` measured `44` rendered elements (`22` stage signatures).
- `v2_wallet_e2e.py` now inspects **all `176` relayer transactions** (`8` Stage-1 fund/open, `160` upload write/close, and `8` Stage-3 `[ASC8, ASQ2]` verify transactions) across `funding_pk`, `UPLOAD_ID`, and `POOL_ID`, confirming `0` user pubkey leaks.
- The WASM bundle is compiled with `--remap-path-prefix=$W=/aspis-v2 --remap-path-prefix=$HOME=BUILD_HOME`, yielding `v2_browser_wallet_bg.wasm` (`1,870,891` bytes, SHA-256 `819bf734f68bb03f96a979ee55f19938ee5ea985c200547dfe143546bf539d21`) with `0` embedded host-path strings.
- `docs/v2-128/WALLET.md` was corrected to describe the PQ address encoding accurately (Bech32 charset + 32-bit SHA-256 checksum rather than Bech32m), remove the inaccurate `view_seed` reference (only `identity_seed`, `xwing_seed`, and `change_key` are derived), and update the measured E2E numbers and relayer/OPFS/cosigner descriptions.

## 3. Reproducible verification commands and measured resource totals

All builds and test runs executed on `BUILD_HOST` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (`0` swap across all runs):

| Target | Command summary | Result | Wall time | Peak RSS |
|---|---|---|---:|---:|
| Node unit suite | `node --test test/dupnf-check-v2.test.mjs test/ordinary-v2.test.mjs test/poll-status-v2.test.mjs` | `14/14` PASS | `0.14` s | — |
| Rust WASM crate unit suite | `cargo +1.94.1 test --release --offline -j3 --lib` (`v2-browser-wallet`) | `13/13` PASS | `3.13` s | `284.5` MiB |
| Rust relayer unit suite | `cargo +1.94.1 test --release --offline -j3 --bin relayer_v2` | `2/2` PASS | `3.76` s | `284.5` MiB |
| Relayer & setup release build | `cargo +1.94.1 build --release --offline -j3 --bins` | PASS | `2.54` s | `271.3` MiB |
| WASM release build (`--remap-path-prefix`) | `cargo +stable build --release --offline -j3 --target wasm32-unknown-unknown` + `wasm-bindgen` | PASS (`0` host-path leaks) | `1:13.47` | `641.8` MiB |
| Full V2 wallet E2E suite | `python3 docs/v2-128/wallet/v2_wallet_e2e.py ...` | `PASS` (`0` leaks, `176` relayer txs, `40` receipts) | `2:06.86` | `96.8` MiB (driver) |
| Full adversarial regression suite (`D1`–`D9`) | `python3 docs/v2-128/wallet/v2_wallet_adversarial.py ...` | `PASS` (all `D1`–`D9` regressions green) | `2:23.56` | `98.4` MiB (driver) |
