# Independent Audit of the Aspis V2 Browser Wallet (`V2-PIN-2`)

## Verdict: REJECT

We assign the verdict **REJECT** to the Aspis V2 browser wallet and local relayer overlay merged into `128-bit` at commit `1bc37d7dea0` (`docs/v2-128/WALLET.md` and `docs/v2-128/wallet/**`, source commit `d93a9aa6dbf`).

The browser proving pipeline, width-24 note arithmetic, single-transaction settlement below `1,299,999` compute units (CU), durable Origin Private File System (OPFS) nonce reservation, exclusive Web Lock, duplicate-nullifier deduplication, equal-withdrawal change-salt isolation, fresh-device rescan, and on-chain rejection of malicious relayer tampering all held up under independent rebuild and execution on `BUILD_HOST`. Four severe defects prevent acceptance:

1. **Defect D1 (Critical):** `relayer_v2`'s `POST /cosign-deposit` endpoint checks only substring presence of the Pool program address and the four bytes `AS2D` rather than parsing the Solana v0 transaction message, which allowed an unauthenticated client to drain `10,000,000,000` lamports (`10.0` SOL) from the `deposit_sponsor` wallet in one LiteSVM transaction and directly refuted the claim in [WALLET.md](WALLET.md) Section 1.
2. **Defect D2 (Critical):** `balance_v2.rs` propagates `scan_note_24` header, plaintext, and commitment errors with `?`, so a single `0.001` SOL `AS2D` deposit carrying a `152`-byte payload with byte `5 = 0x02` and non-`ASNE` magic finalized on chain and permanently broke balance scanning (`Error: WrongHeader`, balance `Unavailable`) for every wallet on the Pool. The same `?` propagation allows a targeted sender to brick any recipient's scan permanently by encrypting a commitment-mismatched plaintext under the recipient's public X-Wing key.
3. **Defect D3 (High):** `web/flow-worker.js` inserts the secret `40`-byte `change_salt` of every payment and withdrawal into `outcome`, exposes it to the page main thread (`window.demoResult`), and transmits it in plaintext JSON to `/demo/flow-receipt`, where `demo_server_v2.py` retains it on disk.
4. **Defect D4 (High):** `relayer_v2` performs no pre-funding checks on nullifier markers, live lane sequence, `request.pool`, `delivery_digest`, or `ASC8` carrier integrity, and omits Stage 4 account closure and rent sweep whenever `ASQ2` fails. Replaying an already-settled `AS2REL01` payload or submitting a stale-lane payload permanently orphaned `478,213,200` lamports per request, and stale-lane rejections were misclassified as `unknown` instead of `reprove`.

Five additional medium and low defects (`D5` through `D9`) concerning polling error handling, OPFS key persistence and V1 directory collision, single-lane RPC linkability and key zeroisation, missing `cm[9] != 0` change-note resampling, and sponsored SPL wallet compatibility are documented below together with a complete V1 parity table.

**Security objective status: Target not yet established.** The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` CU for verification and settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) the interactive oracle proof soundness sum gives `133.546341` bits per submission without grinding, [ZK128.md](ZK128.md) bounds single-proof statistical distance below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, and SHA-256 binding sits at the generic `2^128` birthday scale. Establishing the complete contract for the compiled on-chain path still requires accepted-run refinement of `AspisV2/Funs.lean` (`d43f8547...`) to the soundness model, prover refinement of `AspisV2Prover/Funs.lean` (`4dced9af...`) to the privacy model, Pool funds-preservation refinement of `AspisV2Pool/Funs.lean` (`19acebaa...`), a multi-session campaign bound covering shared hash logs and binding assumptions, migration of the wallet to `V2-PIN-3` salt derivation, remediation of Defects `D1` through `D9`, and correspondence across the Solana runtime, SBF compiler, and settlement boundary.

## Measurement and Provenance Labelling

Throughout this report we separate quantities into three categories:

- **Measured:** values observed directly from our independent reconstruction, release compilation, unit runs, `v2_wallet_e2e.py` re-execution, and adversarial Chrome plus LiteSVM runs in a new sibling workspace on `BUILD_HOST`, with every Rust build and E2E run executed inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j3`, release optimisation, and zero swap.
- **Estimated:** quantities derived from arithmetic counts or prior benchmarks rather than direct execution.
- **Proved:** statements established by unit tests or direct source inspection of pinned files.

We ran local LiteSVM `0.16.0` JSON-RPC only, deployed nothing, sent no network transactions, used throwaway keys only, and verified both `bash docs/v2-128/pin_check2.sh .` (`33 passed, 0 failed`) and `bash docs/v2-128/pin_check.sh .` (`28 passed, 0 failed`) before and after this audit.

## 1. Summary of Audited Claims

| Audited property | Status | Summary of independent evidence |
|---|---|---|
| Reproducible overlay and pin preservation | **CONFIRMED** | `prepare_v2_wallet.sh` reconstructed cleanly from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` with all intermediate hashes passing; `pin_check2.sh` (`33/33`) and `pin_check.sh` (`28/28`) pass. |
| Independent E2E (`v2_wallet_e2e.py`) | **CONFIRMED** | Passed end to end (`2:03.42` wall, `98,368` KiB Python RSS, `0` swaps); `9/9` Chrome proofs settled below `1,299,999` CU (peak `1,263,710` CU on SPL fee-37 withdrawal; prove `7.075` to `8.110` s, mean `7.60` s); SOL and SPL vault conservation exact. |
| On-chain malicious relayer tamper resistance | **CONFIRMED** | Altering `destination_token_account`, `fee_amount`, `fee_payout_token_account`, or `ASC8` carrier bytes in a real browser-generated `AS2REL01` payload failed on chain in LiteSVM with state unchanged across all four cases. |
| Two-tab exclusive Web Lock and double-spend race | **CONFIRMED** | Same-profile second tab refused immediately with `another tab holds the device ledger lock`; competing spend of the same note from an independent Chrome profile rejected on chain with `NullifierAlreadyConsumed` (`Custom(1095966758)`). |
| Nonce-before-prove OPFS reservation and crash recovery | **CONFIRMED** | `nonces.bin` flushed an `80`-byte record before submission; dropping submission retained the record, reopening rejected re-reserving `(statement, nonce)`, injected `flush()` failure during `reserve_nonce` failed closed, and retry settled with a distinct nonce. |
| Faerie Gold duplicate-nullifier deduplication (Q6 A) | **CONFIRMED** | Both unspent duplicate-salt pairs (`150` + `600` shadowed to `0.600` SOL) and post-spend collisions (`AlreadySpentOnChain`: injecting a `500`-unit deposit with an already-spent salt left Main balance unchanged at `1,426` units and raised `#dupnf-warning`) behaved as specified. |
| Equal withdrawals (`a323335c43d`) | **CONFIRMED** | Two equal `0.100` SOL withdrawals from two `0.900` SOL notes produced distinct `40`-byte change salts, two spendable `0.800` SOL change notes, zero duplicate warnings, and clean subsequent spend from change. |
| Fresh-device rescan | **CONFIRMED** | Empty Chrome profile recovered exact unspent Main notes `[800, 763, 650, 563]` (`2.776` SOL) and flagged Wallet 3's duplicate-salt pair in `1.319` s. |
| X-Wing encryption and note scanning | **PARTIAL** | Well-formed recipient notes (`1,248` B, no view tag) decrypt cleanly for the intended key and return empty for wrong keys (`ADV-7a`), whereas any single malformed `152`-byte `AS2D` payload permanently breaks scanning for all users (`ADV-7b`, Defect `D2`). |
| Relayer privacy | **PARTIAL** | Zero user public keys appeared in relayer funding transactions (`9/9`) and private spend transactions, whereas `flow-worker.js` transmits `change_salt`, `connected`, `verify_sig`, and `settlement.nullifier` to `/demo/flow-receipt` (Defect `D3`), `local_payment_v2.rs` queries only the single target output lane and marker (Defect `D6`), and `/cosign-deposit` shares the relayer HTTP process. |
| Retry and refusal behaviour | **PARTIAL** | Browser refusals and mock `409`/`429`/`500`/`reprove`/`unknown` responses work as coded, whereas real `relayer_v2` never returns `409`/`429`, misclassifies stale lanes as `unknown`, leaks `0.478` SOL per failed submission (Defect `D4`), and `flow-worker.js` throws `SyntaxError` on `404` status responses with no polling timeout (Defect `D5`). |
| Sponsored SPL `POST /cosign-deposit` validation | **REFUTED** | Claim in [WALLET.md](WALLET.md) Section 1 refuted by live exploit draining `10,000,000,000` lamports from `deposit_sponsor` (Defect `D1`). |

## 2. Independent Rebuild and E2E Comparison (`v2_wallet_e2e.py`)

We cloned pinned commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` into a new sibling workspace on `BUILD_HOST`, synchronised `docs/v2-128/`, ran `docs/v2-128/wallet/prepare_v2_wallet.sh`, and compiled every crate in release mode inside capped `6G/8G` scopes (`MemorySwapMax=0`, `-j3`):

- Native Rust unit tests (`cargo +1.94.1 test --release --offline -j3 --lib` in `v2-browser-wallet`): `8/8` passed (`41.94` s build, `0.00` s test).
- Node regression tests (`node --test test/dupnf-check-v2.test.mjs`): `8/8` passed (`116.5` ms).
- WASM build (`cargo +stable build --release --offline -j3 --target wasm32-unknown-unknown`, `rustc 1.94.1`, `RUSTFLAGS="-C target-feature=+simd128,+bulk-memory"`, followed by `wasm-bindgen --target web`): compiled cleanly to `1,849,772` bytes (SHA-256 `465ad9c19bea73b6ffbf613c8b4419b7acdf1749f2e44b8fdaf87ce6cbfb9597`), which differs by `1,447` bytes from the `1,851,219`-byte (`d22a070b...`) build reported in [WALLET.md](WALLET.md) because `--remap-path-prefix` is not set and Cargo embeds workspace paths in panic metadata.
- Service binaries (`setup_v2`, `relayer_v2`) and `v2-litesvm-rpc` compiled cleanly in release mode (`23.28` s and `61` s).

Executing `v2_wallet_e2e.py` against the pinned ELFs (`aspis_pool.so` `af42551c...`, `aspis_r1_cost_probe_program.so` `86bd5702...`, `aspis_registry.so` `5e128d77...`, `aspis_upload.so` `9b2ab3d4...`, `spl_noop.so` `79ece80b...`) completed in `2:03.42` wall time (`98,368` KiB Python RSS, `0` swaps) with status `PASS`. All nine browser-generated `65,372`-byte Circle STARK proofs settled within `1,299,999` CU. Small CU differences relative to `docs/v2-128/wallet/v2-wallet-e2e-evidence.json` reflect fresh CSPRNG Merkle query indices and fresh random SPL mint PDA bump searches.

| Operation | `WALLET.md` prove (s) | Referee prove (s) | `WALLET.md` e2e (s) | Referee e2e (s) | `WALLET.md` CU | Referee CU | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|---:|---:|---:|
| SOL `AS2I` / `AS2D` peak / `AS2C` | — | — | — | — | `93,240` / `720,912` / `265,633` | `93,240` / `720,912` / `265,633` | `+579,087` |
| SPL `AS2I` / `AS2D` peak / `AS2C` | — | — | — | — | `123,474` / `735,961` / `265,667` | `106,974` / `722,446` / `265,667` | `+577,553` |
| `shield_sol_1` (`AS2D`) | — | — | `0.583` | `0.577` | `714,820` | `708,830` | `+591,169` |
| `shield_sol_2` (`AS2D`) | — | — | `0.578` | `0.575` | `708,780` | `708,771` | `+591,228` |
| `transfer_sol_fee37` (`ASQ2`) | `8.239` | `8.110` | `9.760` | `9.335` | `1,246,665` | `1,247,652` | `+52,347` |
| `withdraw_sol_fee37` (`ASQ2`) | `9.693` | `7.229` | `11.008` | `8.497` | `1,249,319` | `1,247,714` | `+52,285` |
| `withdraw_sol_equal_1_fee0` (`ASQ2`) | `8.792` | `8.047` | `10.372` | `9.325` | `1,242,724` | `1,243,165` | `+56,834` |
| `withdraw_sol_equal_2_fee0` (`ASQ2`) | `9.185` | `7.230` | `10.420` | `8.461` | `1,243,497` | `1,244,461` | `+55,538` |
| `transfer_sol_fee0` (`ASQ2`) | `7.273` | `7.355` | `8.794` | `8.579` | `1,241,997` | `1,242,176` | `+57,823` |
| `shield_spl` (`AS2D`, sponsored) | — | — | `0.624` | `0.621` | `724,909` | `720,351` | `+579,648` |
| `transfer_spl_fee37` (`ASQ2`) | `7.536` | `7.550` | `9.062` | `8.774` | `1,259,783` | `1,252,544` | `+47,455` |
| `withdraw_spl_fee37` (`ASQ2`) | `7.453` | `7.075` | `8.732` | `8.340` | `1,272,667` | `1,263,710` | `+36,289` |
| `withdraw_spl_fee0` (`ASQ2`) | `8.442` | `7.694` | `9.713` | `9.224` | `1,260,006` | `1,252,394` | `+47,605` |

All invariant checks matched identically: `guards` returned all six booleans `true` with `ledger = "OPFS-flushed"`, fresh-device rescan recovered `[800, 763, 650, 563]` (`2.776` SOL) and flagged Wallet 3's duplicate-salt pair (`150` shadowed, `0.600` SOL displayed) in `1.319` s, the SOL vault closed at `4,084,890,880` lamports (`4,084` units plus `890,880` rent minimum), the SPL vault closed at `634,000` raw token units (`634` units), and `9/9` audited relayer funding transactions contained `0` occurrences of the user's public key.

## 3. Adversarial Test Results (Measured)

We wrote and executed an independent adversarial harness against our freshly built WASM, `setup_v2`, `relayer_v2`, `demo_server_v2.py`, and `v2-litesvm-rpc` inside a capped `6G/8G` scope (`2:32.75` wall, `99,504` KiB RSS, `0` swaps, exit `0`). A controllable HTTP proxy sat between `demo_server_v2.py` and `relayer_v2` so we could inject relayer failures, capture authentic browser-generated `AS2REL01` proofs, and submit mutated payloads directly to `relayer_v2` and LiteSVM.

| Probe | Scenario | Measured result | Outcome |
|---|---|---|---|
| `ADV-1a` | Two tabs on one Chrome profile racing to spend the same note | Tab A settled at `1,248,682` CU; Tab B failed immediately with `Error: another tab holds the device ledger lock`. | **PASS** |
| `ADV-1b` | Two independent Chrome profiles racing to spend the same `0.763` SOL note | Device 1 settled at `1,246,071` CU; Device 2's competing proof was rejected on chain with `Custom(1095966758)` (`NullifierAlreadyConsumed`), vault unchanged. | **PASS** |
| `ADV-2a` | Crash (`HTTP 503` drop) between OPFS nonce reservation and relayer submit | `nonces.bin` used slots rose from `1` to `2` before submit; reopening rejected re-reserving that exact `(statement, nonce)`; retry succeeded at `1,243,528` CU with a distinct nonce and delivered `200,000,000` lamports. | **PASS** |
| `ADV-2b` | Injected `FileSystemSyncAccessHandle.prototype.flush` failure during `reserve_nonce` | Returned `{"error": "Error: injected nonce flush fail"}` and burned slot `2` without returning success. | **PASS** |
| `ADV-3a..3e` | Relayer returning `HTTP 409`, `429`, `500`, `outcome=reprove`, `outcome=unknown` | Browser mapped each to `Try again`, `Too many payments right now...`, `Relayer unavailable (500)`, `Try again`, and `Outcome unknown; do not resend`, leaving note balance intact. | **PASS** |
| `ADV-3f` | Relayer `/status/{id}` returning `HTTP 404` (`unknown id`, simulating restart) | Browser threw `SyntaxError: Unexpected token 'u', "unknown id" is not valid JSON` instead of handling non-OK status cleanly. | **DEFECT D5** |
| `ADV-3g` | Replaying a settled `AS2REL01` payload directly to real `relayer_v2` | Relayer returned `HTTP 200`, sent `20` transactions, failed on `ASQ2` (`Custom(1095966758)`), skipped account close, and permanently lost `478,213,200` lamports. | **DEFECT D4** |
| `ADV-3h` | Submitting a valid `AS2REL01` payload after its target lane (`lane 4`) advanced | Relayer returned `HTTP 200`, sent `20` transactions, failed with `InvalidAccountData`, misclassified `outcome` as `unknown` instead of `reprove`, and lost `478,213,200` lamports. | **DEFECT D4** |
| `ADV-4a..4d` | Malicious relayer altering `destination_token_account`, `fee_amount` (`37->100`), `fee_payout_token_account`, or flipping 1 byte in `ASC8` carrier | All four rejected on chain (`InvalidInstructionData` on `4a`–`4c`, `DeliveryDigestMismatch` `Custom(1095966777)` on `4d`); vault, attacker, and destination balances strictly unchanged. | **PASS** |
| `ADV-5b` | Post-spend Faerie Gold: injecting a `500`-unit `AS2D` deposit with an already-spent Main salt | Main balance stayed `1,426` units (`balance_unchanged = true`), injected `500` note classified `shadowed`, warning `already_spent_on_chain` displayed in `#dupnf-warning`. | **PASS** |
| `ADV-7a` | Scanning Wallet 2's X-Wing recipient note (`300` units) with Wallet 3's wrong keys | Wallet 3 returned `empty = true, value = 0`, zero errors; Wallet 2 recovered `300`. | **PASS** |
| `ADV-7b` | Global balance-scan DoS: one `0.001` SOL `AS2D` deposit carrying a `152`-byte payload (`b"BAD!\x02\x02..."`) | Deposit finalized on chain; subsequent scans for BOTH Main (`acct:0`) and Wallet 2 (`acct:1`) aborted with `Error: WrongHeader` and displayed `Unavailable`. | **DEFECT D2** |
| `ADV-7c` | Sponsor drain exploit against real `relayer_v2` `POST /cosign-deposit` | Crafted 2-signer v0 tx (`SystemProgram::transfer` `10` SOL from `deposit_sponsor` to attacker plus `spl_noop(POOL_ID || "AS2D")`) received `HTTP 200` sponsor signature, finalized on LiteSVM, and transferred `10,000,000,000` lamports to attacker (`10,000,010,000` debited from sponsor). | **DEFECT D1** |
| `KEY-1` | Inspection of retained `flow-receipt` JSON files on disk | `8/41` E2E receipts and `3/29` adversarial receipts (every settled payment and withdrawal with positive change) contained the plaintext `80`-hex-char `change_salt`. | **DEFECT D3** |

## 4. Key-Handling Audit

We traced every secret across `web/keys.js`, `web/page.js`, `web/flow-worker.js`, `web/rpc_bridge.js`, `src/note_format_v2.rs`, `src/envelope_v2.rs`, `src/browser_flow_v2.rs`, `src/balance_summary_v2.rs`, `demo_server_v2.py`, and the persisted Chromium profile (`prof-sol`) and log files from our E2E run:

1. **Where secrets live in memory:** `page.js` holds the deterministic wallet sign-in signature `sig` and the full `accounts` array (`key` spending `nullifier_key`, `view`, `change_key`, `xwing_seed`) inside the module closure in the page's main thread, and copies the selected account object via `worker.postMessage` on each operation. Only public fields (`owner`, `address`, `fingerprint`, `xwing_public`) are assigned to `window.v2Accounts`. Inside Rust WASM, `OwnedNote24` and `NoteOpening24` derive `Copy` and `Debug` without redaction or `ZeroizeOnDrop`, and `envelope_v2.rs` copies `key` and `nonce` out of `km` before zeroizing `km`, leaving the copied stack arrays unzeroized.
2. **What is persisted to `localStorage` and OPFS:** `localStorage` stores only `aspis-v2-account-count` (an integer). OPFS directory `aspis-rpc-bridge` stores two files: `nonces.bin` (fixed `5,242,880` bytes holding `80`-byte `(statement_sha256, prover_seed, slot, check)` records, containing prover seeds rather than account keys) and `ledger.jsonl` (measured at `530,302` bytes / `84` lines and `218,988` bytes / `81` lines across the two E2E origins). Neither `sig`, `xwing_seed`, nor `change_key` is written to OPFS. However, `ledger.jsonl` persists plaintext `40`-byte spending keys (`nullifier_key`, stored under `"key"`) and plaintext `40`-byte note salts inside `-notes`, `-held`, `-own`, `-balance-private`, `-withdraw-changes`, and `-received`, as well as `13` to `15` unused plaintext `32`-byte Ed25519 `session` private keys (written by `createRpcBridge` on every scan and step even though V2 never uses session allowances).
3. **What leaves the browser:** Private spend submissions (`POST /relay/submit/async`) send only public `AS2REL01` data (`request`, `afterstate`, `proof`, `hints`, encrypted `ASC8` carrier) and contain no user public key or secret opening. Direct `AS2D` deposits send public deposit instruction data plus the encrypted `152`-byte change envelope; for SPL pools, the signed `AS2D` message (containing `connected`, `source_token_account`, `owner_key`, and `salt`) is also posted to `/relay/cosign-deposit` on the same HTTP server as `/relay/submit/async`. Critically, `web/flow-worker.js:175, 187` posts `outcome` containing the secret `40`-byte `change_salt` (together with `refund_destination = connected`, `verify_sig`, `request`, and `settlement.nullifier`) to `/demo/flow-receipt`, where `demo_server_v2.py` writes it to disk (Defect `D3`).
4. **Logs and committed evidence:** Scanning all `12` E2E log files (`validator.log`, `relayer-*.log`, `server-*.log`, `chrome-*.log`) confirmed `0` occurrences of any throwaway keypair seed or test-provider token. Scanning `docs/v2-128/WALLET.md` and `docs/v2-128/wallet/**` confirmed `0` raw keys, seeds, host login names, network addresses, or local scratch paths.

## 5. Numbered List of Defects

### D1 (Critical): `relayer_v2` `POST /cosign-deposit` Blindly Signs Arbitrary 2-Signer Transactions Draining the Deposit Sponsor

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:614-626`; false claim at `docs/v2-128/WALLET.md:17`.
- **Cause:** The endpoint checks `raw[0] == 0x80`, `raw[1] == 2`, `raw[5..37] == sp_pk`, and substring presence `raw.windows(32).any(|w| w == cfg.pool.as_ref())` and `raw.windows(4).any(|w| w == b"AS2D")`, without deserialising the Solana `v0::Message` or inspecting its compiled instructions and accounts.
- **Measured impact (`ADV-7c`):** A 2-signer v0 transaction containing `SystemProgram::transfer(deposit_sponsor -> attacker, 10_000_000_000)` and a decoy `spl_noop` instruction embedding `POOL_ID || b"AS2D"` received a valid sponsor signature (`HTTP 200`), finalized on LiteSVM, and drained `10,000,000,000` lamports (`10.0` SOL) from `deposit_sponsor` to the attacker.
- **Required fix:** Fully deserialise `VersionedMessage::V0`, enforce zero address lookup tables, require `static_account_keys[0] == sp_pk`, allow only optional `ComputeBudget` (`SetComputeUnitLimit` and bounded `SetComputeUnitPrice`) plus exactly one `cfg.pool` instruction whose data decodes via `decode_pair_forest_deposit_w24_instruction`, verify `accounts[0] == master` and `accounts[1]` is the derived output lane PDA, verify `sp_pk` appears only as the optional rent-payer slot on genesis/rollover (never as a SystemProgram transfer source), simulate the transaction before signing, and add rate limits and rent accounting.

### D2 (Critical): Single Malformed `AS2D` Payload or Mismatched X-Wing Envelope Permanently Bricks Balance Scanning

- **Location:** `docs/v2-128/wallet/src/balance_v2.rs:287-294` and `docs/v2-128/wallet/src/envelope_v2.rs:344-424` (same pattern inherited from V1 `demo-solflare-browser/src/balance.rs:102`).
- **Cause:** `flow_balance` calls `scan_note_24(...).map_err(err)?` on every `AS2D` payload and `ASC8` ciphertext. In `scan_note_24`, any `152`-byte payload with `payload[5] == 0x02` (or `1,248`-byte payload with `payload[5] == 0x01`) invokes `validate_change_envelope_24` / `validate_recipient_envelope_24` and returns `Err(WrongHeader)` on malformed headers; any payload that decrypts under a recipient's X-Wing key with malformed plaintext or a commitment differing from `ctx.note_commitment` returns `Err(InvalidPlaintext)` or `Err(CommitmentMismatch)`. Because `V2-PIN-2` `AS2D` accepts arbitrary `0..=512`-byte opaque payloads and `ASQ2` verifies only the outer ciphertext hash `delivery_digest`, any attacker can inject a malformed or mismatched payload on chain.
- **Measured impact (`ADV-7b`):** One `0.001` SOL `AS2D` deposit with a `152`-byte payload (`b"BAD!\x02\x02..."`) finalized on LiteSVM and caused `flow_balance` to abort with `Error: WrongHeader` (`Unavailable` balance) for both Main (`acct:0`) and Wallet 2 (`acct:1`), permanently preventing every wallet on the Pool from scanning balances or spending notes.
- **Required fix:** Treat malformed, non-matching, or commitment-mismatched encrypted note payloads during scanning as undecryptable (`Ok(None)`), never as fatal `flow_balance` errors, while keeping strict fail-closed errors on chain history completeness (lane roots, leaf counts, duplicate/missing transactions, and account ownership).

### D3 (High): Secret `40`-Byte `change_salt` Exfiltrated from Worker to Main Thread and Front Server `flow-receipt`

- **Location:** `docs/v2-128/wallet/web/flow-worker.js:175, 186-189` and `docs/v2-128/wallet/demo_server_v2.py:281-288`.
- **Cause:** `flow-worker.js` appends `change_salt: v.change?.salt` to `outcome`, transmits `outcome` in `POST /demo/flow-receipt` (written to `receipts/*.json`), and posts it to the page main thread (`window.demoResult`). In addition, `flow-receipt` combines `refund_destination` (`connected`, the user's public Solana wallet) with `verify_sig`, `request`, and `settlement.nullifier` on the front server (inherited from V1's demo harness).
- **Measured impact (`KEY-1`):** `8/41` E2E receipts and `3/29` adversarial receipts retained on disk contained the plaintext `80`-hex-character `change_salt`, enabling the server to test candidate `(owner_key, value)` openings against the on-chain `change_commitment`.
- **Required fix:** Remove `change_salt` from `outcome` and from `flow-receipt` entirely. Verify equal-withdrawal distinctness in E2E tests via the public on-chain `change_commitment` values (distinct salts produce distinct commitments) or inside a dedicated worker-only test. Strip `connected`/`refund_destination` and payment identifiers from any non-test telemetry, or disable `/demo/flow-receipt` outside local testing.

### D4 (High): `relayer_v2` Lacks Pre-Funding Validation, Permanently Leaks `0.478` SOL per Failed Submission, and Misclassifies Stale Lanes

- **Location:** `docs/v2-128/wallet/service/src/bin/relayer_v2.rs:219-248, 342-499, 505, 657-691`.
- **Cause:** `parse_submission` and `/submit/async` do not check `request.pool == cfg.pool`, `delivery_digest == SHA-256("aspis-delivery-digest-v1" || carrier[208..])`, carrier header/size validity, whether the B1 nullifier marker already exists on chain, or whether `afterstate.next_pair_index == lane.tree.next_leaf_index + 1` (and never return `409` or `429`). When `ASQ2` fails at line `475`, `?` exits `run()` before Stage 4 account close and lamport sweep (`484-496`), permanently orphaning the rent of `proof_pk`, `vcheck_pk`, and `base_pk` because `base_kp` is never persisted. At line `505`, stale-lane classification checks `e.contains("StateHistoryMismatch") || e.contains("Custom(11")`, which matches neither LiteSVM's verifier rejection (`InvalidAccountData`) nor Pool `StateHistoryMismatch` (`0x4153_2003` = `Custom(1095966723)`).
- **Measured impact (`ADV-3g`, `ADV-3h`):** Replaying a settled `AS2REL01` body or submitting a stale-lane body caused `relayer_v2` to execute `20` transactions, permanently lose `478,213,200` lamports (`~0.478` SOL) each time, and report `outcome = "unknown"` instead of `"reprove"` on the stale lane.
- **Required fix:** Port V1's `PublicationRequest::decode`, `preflight` (checking nullifier marker absence, exact live lane sequence, `delivery_digest`, and canonical carrier sizes, returning `409` on stale lane and `429` on rate/concurrency/spend caps), durable base-key and `.wire` recovery directory, guaranteed `close` + `sweep` on any terminal failure, and accurate error classification (`Custom(1095966723)` and verifier live-state mismatch -> `reprove`).

### D5 (Medium): Relayer `/status/{id}` Polling Lacks `r.ok` Check and Timeout

- **Location:** `docs/v2-128/wallet/web/flow-worker.js:164-171`.
- **Cause:** The `while (!outcomeName)` loop calls `(await fetch(...)).json()` without checking `r.ok` and has no deadline. Because `relayer_v2` stores `board` only in RAM, any relayer restart turns `/status/{id}` into `HTTP 404` plain text (`"unknown id"`).
- **Measured impact (`ADV-3f`):** `404` status responses produced an unhandled JSON parse error (`SyntaxError: Unexpected token 'u', "unknown id" is not valid JSON`), and a stalled relayer holds the exclusive Web Lock `'aspis-v2-rpc-bridge'` indefinitely.
- **Required fix:** Check `r.ok` (mapping `404`/non-2xx to `Outcome unknown; do not resend`), add a bounded polling deadline, and persist relayer job outcomes across restarts.

### D6 (Medium): OPFS Secret Persistence, Unused Session Keys, V1 Directory Collision, and Single-Lane RPC Linkability

- **Location:** `docs/v2-128/wallet/wallet_v2_overlay.py:108-109`, `demo-solflare-browser/web/rpc_bridge.js:24, 80-86`, `docs/v2-128/wallet/src/local_payment_v2.rs:359-363, 604-607, 663-666`, `docs/v2-128/wallet/src/browser_flow_v2.rs:85-88`, `docs/v2-128/wallet/src/note_format_v2.rs:47, 126`, `docs/v2-128/wallet/src/envelope_v2.rs:231-232, 278-279, 369-370, 406-407`.
- **Findings (proved by source inspection and measured in `prof-sol`):**
  1. `wallet_v2_overlay.py` renamed the Web Lock to `'aspis-v2-rpc-bridge'` while leaving the OPFS directory named `'aspis-rpc-bridge'`, breaking cross-version lock exclusion if V1 and V2 share an origin.
  2. `createRpcBridge` generates and appends a plaintext `32`-byte Ed25519 `session` private key to `ledger.jsonl` on every balance scan and flow step (`13` to `15` unused keys in `prof-sol`), even though V2 has no session-allowance path. `ledger.jsonl` also stores plaintext `40`-byte spending keys (`nullifier_key`) and note salts across `-notes`, `-held`, `-own`, `-balance-private`, and `-withdraw-changes`.
  3. Unlike V1's `crates/aspis-wallet/src/keeper.rs:48-69` (which reads all `8` lanes and `8` root pages in fixed order so the RPC server cannot learn the 3-bit output lane), `local_payment_v2.rs:363` fetches only the single `output_lane_pk` before proving and `verify_settlement_24` fetches only `marker_pk` and `output_lane_pk` after settlement (inherited from V1's browser demo). Running `/cosign-deposit` on the same relayer process as `/submit/async` additionally exposes SPL depositor identities to the relayer.
  4. `keys.js` reuses V1's `Version: 1` sign-in message and `aspis-wallet-seed-v1` salt, so V2 derives the same X-Wing decapsulation key and `ChangeNoteKey` as V1 (domain-separated at envelope KDF via `aspis:pq-notes:v2:w24:*`). `OwnedNote24` and `NoteOpening24` derive `Debug`/`Copy` without redaction or `ZeroizeOnDrop`, and `envelope_v2.rs` leaves `key` and `nonce` copies unzeroized.
- **Required fix:** Rename the V2 OPFS directory to `'aspis-v2-rpc-bridge'`, stop generating unused session keys in relayed mode, read all `8` lanes in fixed order during `prepare_24` (and verify settlement from the bulk scan rather than targeted `marker_pk` reads), isolate any SPL deposit sponsor from the spend relayer, redact `Debug` and apply `ZeroizeOnDrop` to secret note/key types, and separate the V2 sign-in domain if V1/V2 key isolation is desired.

### D7 (Low): Missing `cm[9] != 0` Resampling on Change Commitments in `note_format_v2.rs`

- **Location:** `docs/v2-128/wallet/src/note_format_v2.rs:175-177, 281-305` vs `docs/v2-128/f5w24_statement.py:1308`.
- **Cause:** `PairLeafWitness24::two_outputs(first, second)` rejects `second[9] == M31::ZERO` on every private transfer. `hash_to_digest24` forces limb `9 != 0` on the *salt*, not on `note_commitment_24(...)`, leaving a `1 / (2^31 - 1)` failure rate when constructing transfer change notes (V1 `crates/aspis-wallet/src/notes.rs:60-62` resamples the salt until `accepted_commitment` holds).
- **Required fix:** Loop salt sampling in `note_format_v2.rs` until `commitment[9] != M31::ZERO`.

### D8 (Low): Sponsored SPL `checkedDeposit` Rejects Wallet Priority Fees and Key Reordering

- **Location:** `docs/v2-128/wallet/wallet_v2_overlay.py:118-126` (`ordinary.js` patch).
- **Cause:** For 2-signer sponsored SPL deposits (`actual[0] === 128 && actual[1] === 2`), `checkedDeposit` requires exact byte equality `hex(actual) === hex(expected)`, whereas native SOL uses `sameDeposit` to permit Solflare's `SetComputeUnitPrice` injection and account-key reordering.
- **Required fix:** Generalise `sameDeposit` for 2-signer sponsored deposits (or accept bounded priority fees safely after sponsor co-sign validation).

### D9 (Low): Minor UI Parity, E2E Privacy-Audit Scope, and Documentation Discrepancies

- **Location:** `docs/v2-128/wallet/web/page.js:250-260`, `docs/v2-128/wallet/v2_wallet_e2e.py:673-684`, `docs/v2-128/WALLET.md:15, 38, 47`.
- **Observations:**
  1. `web/index.html:66` retains `<div id="receipt-sigs"></div>`, but V2 `page.js:250-260` removed V1's `#receipt-sigs` rendering (`demo-solflare-browser/web/page.js:291-296`), leaving it blank.
  2. `v2_wallet_e2e.py:673-684` audits `getSignaturesForAddress([funding_pk])` (`9` fund+open transactions) and does not inspect the `171` upload transactions, `9` `[ASC8, ASQ2]` verify transactions, or `9` close transactions signed by ephemeral `base_kp`.
  3. [WALLET.md](WALLET.md) line 15 describes `PqAddressV2` as "Bech32m" (it uses the Bech32 character set with a 32-bit SHA-256 checksum, not BIP-350 Bech32m), line 38 names a nonexistent `view_seed` (`flow_identity_from_seed` sets `view = change_key`), and line 47's WASM SHA-256 (`d22a070b...`) is workspace-path-dependent without `--remap-path-prefix`.

## 6. Complete V1 vs V2 Wallet Parity Table

Comparison against V1's browser wallet (`demo-solflare-browser/`, base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`) and V1's native wallet and relayer crates (`crates/aspis-wallet/`, `crates/aspis-pq-notes/`).

| V1 Wallet / Relayer Feature | V1 Source Reference | V2 Status | Notes |
|---|---|---|---|
| Width-24 note commitment, nullifier, and B1 marker support | V1 is width-16 (`AS8D`/`ASQ8`/`ASNM`) | **Extended in V2** | Width-24 (`40`-byte digests, `AS2I`/`AS2D`/`AS2C`/`ASQ2`, `48`-byte B1 `ASNF24V1` markers) in `note_format_v2.rs`, `local_payment_v2.rs`, `balance_v2.rs`. |
| Native SOL shielding, transfer, and withdrawal | `demo-solflare-browser/` | **Present** | Confirmed in E2E and adversarial runs under `1,299,999` CU. |
| Legacy SPL token shielding, transfer, and withdrawal | V1 browser rejected non-SOL (`browser_flow.rs:64`) | **Added in V2 (Broken sponsor)** | SPL transfer/withdrawal work in browser; sponsored SPL `AS2D` has critical `/cosign-deposit` drain (`D1`) and strict `checkedDeposit` (`D8`). |
| Deterministic wallet-signature key derivation | `web/keys.js`, `crates/aspis-pq-notes/src/kdf.rs` | **Present (shared seed)** | Reuses V1 `Version: 1` message and `aspis-wallet-seed-v1` salt; separates `nullifier_key` (`w24:v1`) but shares X-Wing and `ChangeNoteKey` (`D6`). |
| Direct PQ payment address (`aspis1...`, `XXXX-XXXX` fingerprint) | `src/pq_address.rs` (`v0x02`, `2,011` chars) | **Present** | `src/pq_address_v2.rs` (`v0x03`, `2,024` chars, 40-byte owner key, FIPS 203 ML-KEM-768 validation, all error codes unit-tested). |
| X-Wing recipient encryption (no view tag) + symmetric change/deposit | `crates/aspis-pq-notes/src/envelope.rs` | **Present (scan DoS)** | `src/envelope_v2.rs` (`1,248` B recipient, `152` B change/deposit, `1,608`/`360` B `ASC8` v2); `balance_v2.rs` fatal `?` causes global scan DoS (`D2`). |
| Faerie Gold duplicate-nullifier deduplication (Q6 A) | `crates/aspis-wallet/src/received.rs`, `web/dupnf.js` | **Present** | `received_v2.rs`, `balance_summary_v2.rs`, `dupnf.js`; verified on unspent and `AlreadySpentOnChain` collisions. |
| Per-input-note withdrawal change fix (`a323335c43d`) | `web/dupnf.js`, `web/flow-worker.js` | **Present** | Verified in Node test #8 and Chrome E2E Test 6 (distinct `40`-byte change salts, both change notes spendable). |
| Durable OPFS `nonces.bin` (`65,536 x 80` B) + nonce-before-prove | `web/rpc_bridge.js`, `browser_payment.rs` | **Present** | `prove_f5w24_with_nonce_store` reserves and flushes before proving; verified under crash and flush-failure injection. |
| Exclusive Web Lock across tabs | `web/worker.js`, `web/flow-worker.js` | **Present (dir collision)** | Renamed lock to `'aspis-v2-rpc-bridge'` (`ADV-1a` passed), but OPFS dir remains `'aspis-rpc-bridge'` (`D6`). |
| Full-history fail-closed Pool scan + fresh-device rescan | `web/balance.js`, `src/balance.rs` | **Present** | Verifies `AS2I` creation tx, all 8 `ASPF24L1` lane roots/counts, and B1 markers; fresh-device rescan passed in `1.319` s. |
| Browser destination/amount/address refusals & deposit reconciliation | `web/page.js`, `web/flow-worker.js` | **Present** | Refuses truncated PQ address, pool vault, relayer payout, non-plain SOL accounts, wrong-mint SPL accounts; reconciles pending deposits. |
| QR camera scanner, photo/image decode, clipboard paste, preview mode | `web/qr-scan.js`, `web/preview.js`, `web/vendor/qr/` | **Present (untested in V2 E2E)** | Copied from V1; `pq-scan-browser.py` and `pq-preview-amount.py` were not ported to V2; `preview.js` still hardcodes V1's `16` chunks / `16.2` s / `asset: 77`. |
| Granular prover progress callbacks & `#receipt-sigs` explorer list | `browser_payment.rs`, `page.js:291-296` | **Missing** | V2 reports only coarse `prove` active/done and leaves `#receipt-sigs` empty (`D9`). |
| 8-lane privacy-preserving RPC preflight (`check_output_lane`) | `crates/aspis-wallet/src/keeper.rs:48-69` | **Missing** | Browser queries only the single target `output_lane_pk` and `marker_pk` (`D6`). |
| Salt resampling for `cm[last] != 0` | `crates/aspis-wallet/src/notes.rs:60-62` | **Missing** | `note_format_v2.rs` checks `salt[9] != 0`, not `cm[9] != 0` (`D7`). |
| Redacted `Debug` and `ZeroizeOnDrop` on secret note structs | `crates/aspis-wallet/src/notes.rs`, `aspis-pq-notes` | **Missing** | `OwnedNote24` and `NoteOpening24` derive `Debug` and `Copy` (`D6`). |
| Production relayer preflight (`409` stale lane, nullifier, `delivery_digest`) | `crates/aspis-wallet/src/relayer.rs` | **Missing** | `relayer_v2.rs` omits all pre-funding checks beyond fee/payout (`D4`). |
| Production relayer crash recovery, guaranteed account close, spend/concurrency caps (`429`), parallel `SEND_WORKERS`, early `settled` | `crates/aspis-wallet/src/bin/relayer.rs` | **Missing** | `relayer_v2.rs` uploads 19 chunks serially, orphans `0.478` SOL on failure, holds job state in RAM only, has no concurrency/spend limits (`D4`). |
| Relayer restart & concurrent-payment E2E gate | `demo-solflare-browser/devnet/local_sol_gate.py` | **Missing** | Not tested by `v2_wallet_e2e.py`. |
| Background `AS2C` checkpoint publisher & keep-alive RPC forwarder | `demo-solflare-browser/devnet/demo_server.py` | **Missing** | `demo_server_v2.py` checkpoints synchronously on `flow-config` without a background keeper thread. |
| `V2-PIN-3` deterministic capacity-lane output salts & Pool deposit salts | `FAERIE-V2.md` (not yet pinned) | **Deferred (scoped)** | Isolated to `note_format_v2.rs` as documented in [WALLET.md](WALLET.md) Section 2. |

## Where This Comes From

This audit inspected branch `v2-128-walletref` (commit `1bc37d7dea0`, merging `d93a9aa6dbf`) against base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and pinned `V2-PIN-2` artefacts (`aspis_pool.so` `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` and `aspis_r1_cost_probe_program.so` `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`). All rebuilds, unit suites, `v2_wallet_e2e.py` reproduction, and adversarial probes ran on `BUILD_USER@BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, throwaway keys, and local LiteSVM `0.16.0` JSON-RPC only.
