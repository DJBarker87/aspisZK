# Independent Audit of the Aspis V2 Browser Wallet and Relayer on `V2-PIN-3`

## Verdict: ACCEPT-WITH-SCOPE

We assign the verdict **ACCEPT-WITH-SCOPE** to the `V2-PIN-3` migration of the Aspis V2 browser wallet, standalone deposit cosigner (`cosigner_v2`), spend relayer (`relayer_v2`), setup utility, and test suites merged into `128-bit` at commit `835386204c1` ([WALLET-PIN3.md](WALLET-PIN3.md), migration commit `6e5a437acd9`, targeting `docs/v2-128/wallet/**`).

Independent reconstruction from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in a new sibling directory on `BUILD_HOST`, clean release and WASM compilation, re-execution of the baseline suites (`v2_wallet_e2e.py`, `v2_wallet_adversarial.py`, `test_relayer_hardening.py`, `test_r1_r6.py`), and re-execution of all three earlier referee suites (`run_suite_a`, `run_suite_b`, `referee_relayer_attacks`) together with the original `D1` through `D9` exploits against the frozen `V2-PIN-3` Pool ELF (`f1eb3289...`) and Verifier ELF (`682fb573...`) confirm that every previously recorded defect (`D1`–`D9`, `W1`–`W6`, and `R1`, `R2`, `R3`, `R4`, `R6`) remains **CLOSED** on `V2-PIN-3`. No critical or high-severity defect was found. Byte-level secret capture across `16` live private keys and derived note salts yielded `0` hits in all `4` encodings across all `8` inspected surfaces, and `0` deposit-salt hits now that `AS2D` v2 derives deposit salts on chain. Every Faerie Gold cryptographic invariant held: non-derived output and deposit salts are refused across all wallet entry points, legacy `AS2D` v1 and stale or future `expected_leaf_index` values fail closed, live cross-lane `ASNE` v2 ciphertext replay fails AEAD authentication with `0` phantom balance, Q6 Option A duplicate-nullifier deduplication remains intact, a `5`-hop change-of-change chain settled below `1,299,999` compute units (CU) per hop, and fresh-device restoration recovered and spent a `5`th-hop chained change note.

Acceptance carries two newly discovered `V2-PIN-3`-specific race-handling defects that should be remediated before exposing multi-user shielding to untrusted traffic:

- **Defect `F1` (Medium):** A lost `AS2D` v2 deposit race occurring after `simulateTransaction` passes and before `sendTransaction` is accepted (or any dropped `sendTransaction`) leaves `{key}-deposit-submitted` durably set in OPFS without blockhash-expiry cleanup, permanently wedging that browser profile against further shields on that Pool (`previous shield not yet confirmed; wait and retry`).
- **Defect `F2` (Low/Medium):** `cosigner_v2` tracks pending reservations per `source_token_account` but does not reserve `(lane_id, expected_leaf_index)`, so two concurrent funded SPL depositors racing for the same `(lane_id, expected_leaf_index)` both receive valid sponsor signatures (`HTTP 200`), wasting `110,000` sponsor lamports on the guaranteed-to-fail loser (`StaleDepositLeafIndex`, `0x4153_203A`). Total hourly sponsor spend remains bounded by the persisted `R1` spend cap.

**Security objective status: Target not yet established.** The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` CU for verification and settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) the interactive oracle proof soundness sum gives `133.546341` bits per submission without grinding, SHA-256 binding sits at the generic `2^128` birthday scale, and [pin3/zk128_pin3.py](pin3/zk128_pin3.py) bounds single-proof statistical distance below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries over the `211`-active-row `V2-PIN-3` schedule. Establishing the complete contract for the compiled on-chain path still requires re-proving verifier acceptance refinement (`AspisV2/Funs.lean` `fe9969cc...`), re-proving prover refinement (`AspisV2Prover/Funs.lean` `54792cd6...`) and regenerating the committed Lean privacy rank certificates for `211` active rows, re-proving Pool funds-preservation refinement over `AspisV2Pool/Funs.lean` (`d9243c1d...`) including `AS2D` v2 deposit-salt derivation, empty-slot rejection (`cm[9] != 0`), and `D1` account-version isolation, formalising the Faerie Gold salt-uniqueness reduction under `SaltFamilyCR_24` and `NullifierHashCR_24` with explicit bounds `lane < 8` and `leaf_index < 2^20`, establishing a multi-submission campaign bound over shared hash logs and binding assumptions, certifying cross-call entropy freshness in production wallets, closing `F1` and `F2` before multi-user deployment, and establishing correspondence across the Solana runtime, SBF compiler, and settlement boundary.

## Measurement and Provenance Labelling

Throughout this report we separate quantities into three categories:

- **Measured:** values observed directly from our fresh sibling-directory reconstruction, release and WASM compilation, unit suites, baseline suites, prior referee suites, and new Faerie Gold attack runs on `BUILD_HOST`, with every Rust build and test execution running inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j3`, `--offline`, release optimisation, and zero swap.
- **Estimated:** quantities obtained by arithmetic scaling from measured per-transaction costs rather than direct execution.
- **Proved:** properties established by deterministic unit tests or direct inspection of the pinned repository sources.

All on-chain runs used local `LiteSVM 0.16.0` JSON-RPC (`with_sigverify(true)`, `1,299,999` CU cap, `262,144`-byte heap), throwaway keys, zero deployments, and zero network transactions. We ran `bash docs/v2-128/pin_check3.sh .` before starting (`34 passed, 0 failed`) and again after writing this report. Every test linked the frozen `V2-PIN-3` Pool ELF (`f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f`, `505,312` bytes) and Verifier ELF (`682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239`, `1,796,096` bytes), verified by SHA-256 inside the test harnesses.

## 1. Independent `V2-PIN-3` Rebuild, Path Audit, and Baseline Suites (Measured)

We copied base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` into a fresh sibling directory on `BUILD_HOST` without modifying the prepared tree, synchronised `docs/v2-128/` from commit `835386204c1`, ran `docs/v2-128/wallet/prepare_v2_wallet.sh` (all intermediate `V2-PIN-3` prover and Pool source hashes verified cleanly), and built all native service binaries and the browser WASM bundle with `rustc 1.94.1 (e408947bf 2026-03-25)`, `wasm-bindgen 0.2.130`, and `RUSTFLAGS` remapping `$HOME` to `BUILD_HOME` and `$SRC` to `/aspis-v2`. `v2-litesvm-rpc` (`8,697,200` bytes, SHA-256 `aea54d2f...`) was reused unchanged because commit `6e5a437acd9` altered only a doc comment in `litesvm-rpc/src/main.rs`.

| Built Artefact | Size (bytes) | SHA-256 | `/home/` | `BUILD_USER` | Workspace strings | Remapped strings |
|---|---:|---|---:|---:|---:|---:|
| `v2_browser_wallet_bg.wasm` | `1,904,199` | `93cbc99a6cb00c41a4bb53fcc77af14d078a4115ac57a7a78bc8ba5ab3b204a3` | `0` | `0` | `0` | `42` |
| `v2_browser_wallet.js` | `47,191` | `c04898f700c364552faeb667b7f53c87b1fc8d51c1d02c8856513292ef3e0690` | `0` | `0` | `0` | `0` |
| `relayer_v2` (release) | `2,181,648` | `86d546c1ff46b775b89a67d624ff160856dd19cf450aa23b4501c5877bd60329` | `0` | `0` | `0` | `37` |
| `cosigner_v2` (release) | `1,168,464` | `aab59378c18b4739dc4b13870422493f21a1e8f9a69062467a8a4b2520e3f273` | `0` | `0` | `0` | `22` |
| `setup_v2` (release) | `1,100,984` | `bc7a1c56d57554422c4a9c00e26f2b361df5e726a7ef0332b00eb37c7808b498` | `0` | `0` | `0` | `25` |

Minor size and hash differences relative to [WALLET-PIN3.md](WALLET-PIN3.md) reflect `--no-typescript` and Cargo crate-metadata hashing across distinct sibling build directories; zero host, user, or workspace path strings appeared in any built artefact (`W5` remains closed).

Every unit and baseline regression suite ran to completion inside capped `6G/8G` scopes with zero swap:

| Target | Measured Result | Wall Time | Peak RSS | Swaps |
|---|---|---:|---:|---:|
| Native service release build (`relayer_v2`, `cosigner_v2`, `setup_v2`) | PASS (`exit 0`) | `1:07.85` | `547,236` KiB | `0` |
| WASM release build + `wasm-bindgen` | PASS (`exit 0`) | `1:13.43` | `635,264` KiB | `0` |
| Node unit suite (`dupnf-check-v2`, `ordinary-v2`, `poll-status-v2`) | `14/14` PASS | `0:00.16` | — | `0` |
| `v2-browser-wallet --lib` (release) | `13/13` PASS | `1:14.39` | `546,320` KiB | `0` |
| `v2-wallet-service --bin relayer_v2` (release) | `12/12` PASS | `0:33.78` | `474,708` KiB | `0` |
| `v2_wallet_e2e.py` (Chrome WASM, SOL + SPL) | PASS (`1,278,646` CU peak, `21,353` CU headroom) | `2:02.37` | `97,852` KiB | `0` |
| `v2_wallet_adversarial.py` (`D1`–`D9`, `W6`, `AS2D` v2 negatives) | PASS (`29/29` receipts clean, `0` leaks, `0` attacker gain) | `2:20.45` | `98,956` KiB | `0` |
| `test_relayer_hardening.py` (`W1`–`W3`, `W6`, real Chrome proofs) | PASS (`0` orphans on `SIGKILL`, `[200, 409]` dup, `1,258,127` CU) | `0:25.42` | `97,320` KiB | `0` |
| `test_r1_r6.py` (isolated sponsor `R1`, `R2`, `R4`, `R6`) | PASS (`[200, 429×3]`, `[200, 429×2]`, `0o700`/`0o600`, `413`/`400`) | `0:15.44` | `38,252` KiB | `0` |

In our independent `v2_wallet_e2e.py` run, all `8/8` Chrome proofs (`65,372` bytes each) settled in one atomic transaction below `1,299,999` CU: SOL setup (`93,240` / `750,703` / `265,647` CU), SOL shields (`740,106` / `741,563` CU), SOL transfer fee `37` (`1,258,525` CU, `7.26` s prove), SOL withdrawal fee `37` (`1,256,736` CU, `7.36` s), equal SOL withdrawals #1 and #2 (`1,256,667` and `1,257,993` CU, distinct change commitments), SOL change transfer (`1,258,847` CU, `7.56` s), SOL `TEST 8` (`AS2D` v1 rejected, stale `expected_leaf_index` rejected with `0x4153_203A`, two lane-`0` `AS2D` v2 deposits credited `0.750` SOL with distinct derived salts), fresh-device rescan (`[800, 763, 650, 563]` = `2.776` SOL in `1.32` s), SPL setup (`106,974` / `753,682` / `267,133` CU), SPL shield (`751,648` CU), SPL transfer fee `37` (`1,268,708` CU, `7.00` s), SPL withdrawal fee `37` (`1,278,646` CU peak, `6.74` s, `21,353` CU headroom), and SPL withdrawal fee `0` (`1,266,602` CU, `6.72` s).

## 2. Re-Execution of All Earlier Referee Suites and `D1`–`D9` Exploits on `V2-PIN-3` (Measured)

We copied the three prior referee scripts (`run_suite_a.py` and `run_suite_b.py` from [REFEREE-WALLET2.md](REFEREE-WALLET2.md), plus `referee_relayer_attacks.py` from [REFEREE-RELAYER.md](REFEREE-RELAYER.md)) into our sibling workspace, adapted only their pinned ELF paths, standalone `cosigner_v2` invocation (`W6`), and `64`-byte `AS2D` v2 instruction framing (plus `A19` `AS2D` v2 negative cases on `cosigner_v2`), and executed all three against our fresh `V2-PIN-3` build:

- `run_suite_a_pin3.py`: PASS (`0:49.05` wall, `99,100` KiB RSS, `0` swaps).
- `run_suite_b_pin3.py`: PASS (`0:06.93` wall, `39,424` KiB RSS, `0` swaps).
- `referee_relayer_attacks_pin3.py`: PASS (`1:13.63` wall, `98,948` KiB RSS, `0` swaps).

### 2.1 Original `D1`–`D9` Exploits on `V2-PIN-3`

| Defect | Original Exploit Re-Executed on `V2-PIN-3` | Measured Outcome on `V2-PIN-3` | Status |
|---|---|---|---|
| `D1` | `ADV-7c` 2-signer v0 drain tx (`SystemProgram::transfer` `10` SOL from sponsor + `spl_noop`), without and with `user_signature`, against SOL `relayer_v2` and SPL `cosigner_v2` | SOL `relayer_v2` returned `HTTP 404` (`cosign-deposit disabled; run standalone cosigner_v2`); SPL `cosigner_v2` returned `HTTP 400` (`sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)`); `sponsor_drained = 0`, `attacker_gained = 0` | **CLOSED** |
| `D2` | Poisoned `152`-byte `AS2D` v2 deposit (`b"BAD!\x02\x02..."`) plus `11` finalised hostile `AS2D` v2 transactions on LiteSVM, scanned in Chrome by Main and Wallet 2 | `main_error = null`, `w2_error = null`, `9` payloads skipped (`["WrongHeader"]`), valid balances recovered cleanly (`1.000` SOL Main, `9.124` SOL Wallet 2) | **CLOSED** |
| `D3` | `POST /demo/flow-receipt` with default config and receipt inspection with `retain_receipts: true` | Default config returned `HTTP 404` (`0` files written); `18/18` retained receipts had `0` `change_salt`, linking, or journal leaks | **CLOSED** |
| `D4` | Direct replay of settled `AS2REL01` body and stale-lane `AS2REL01` body against `relayer_v2` | Replay returned `HTTP 409` (`already_spent`, `0` lamports lost); stale lane returned `HTTP 409` (`reprove`, `0` lamports lost) | **CLOSED** |
| `D5` | MITM returning `HTTP 404` plain text on `/status/{id}`, plus restarting `relayer_v2` and querying a settled job | Chrome reported `Outcome unknown; do not resend` (`syntax_error_absent = true`), released `'aspis-v2-rpc-bridge'` Web Lock; restarted `relayer_v2` returned `HTTP 200` (`outcome = "settled"`) | **CLOSED** |
| `D6` | OPFS schema, RPC method privacy on spends, V1/V2 key separation, `ZeroizeOnDrop`/`Debug`, and standalone `cosigner_v2` process isolation | `hasV1 = false`, `sessionRows = 0`, `encRows = 23`; spends use `getMultipleAccounts` (`8` lanes) and `getProgramAccounts`; V1/V2 domain-separated; `ZeroizeOnDrop` verified; `/cosign-deposit` isolated to `cosigner_v2` | **CLOSED** |
| `D7` | Empty-slot sentinel (`cm[9] != 0`) across deposit, recipient, and change paths under `V2-PIN-3` | `note_format_v2.rs`, `local_payment_v2.rs`, `browser_flow_v2.rs`, `cosigner_v2`, and Pool `AS2D` all reject `cm[9] == 0` (`pin3_empty_slot_sentinel_rejects_zero_cm9` and `relayer_v2` unit test pass) | **CLOSED** |
| `D8` | Sponsored SPL `AS2D` v2 with `65,000`-lamport `SetComputeUnitPrice` and reordered non-signer keys | Accepted (`HTTP 200`) and finalised on LiteSVM; `100,001`-lamport priority fee rejected (`HTTP 400`) | **CLOSED** |
| `D9` | `#receipt-sigs` DOM count, relayer tx pubkey audit, and remapped release/WASM path-string audit | `44` `#receipt-sigs` nodes rendered on payment and withdrawal; `0` `/home/`, `BUILD_USER`, or workspace path strings across all `5` artefacts | **CLOSED** |

### 2.2 Crafted Cosigner (`run_suite_b`) and Relayer Hardening (`referee_relayer_attacks`) on `V2-PIN-3`

Every structural, account-substitution, ComputeBudget, message-encoding, and payload-validation attack (`A1` through `A17`) plus the `4` new `V2-PIN-3` checks (`A19`: stale `expected_leaf_index`, future `expected_leaf_index`, `lane_id = 8`, legacy `AS2D` v1) was rejected by standalone `cosigner_v2` with `HTTP 400`, `attacker_sol_gained_total = 0`, and `sponsor_spl_tokens_after = 50,000` (unchanged). Under `cosign_spend_lamports_per_hour = 200,000` (`A18`), `tiny_ata` granted `1` cosignature, the burst granted `0`, and the follow-up hit `HTTP 429` (`sponsor spend limit`). All `W3` synthetic relayer probes (`bad_magic`, `carrier_corrupt`, `stale_lane`, all-zero proof, flipped `vault_bump`, vault-alias withdrawal destination, concurrent duplicate bogus submission) returned `HTTP 400` or `HTTP 409` with `0` lamports lost and `0` `.base` files left.

In `referee_relayer_attacks_pin3.py`, every finding from [REFEREE-RELAYER.md](REFEREE-RELAYER.md) stayed closed on `V2-PIN-3`:

| Attack Family | Measured Result on `V2-PIN-3` | Prior Finding Status |
|---|---|---|
| `1a` Single-process 10-thread cosign burst (`cap = 200,000`, `tx = 110,000`) | `1 × HTTP 200`, `9 × HTTP 429` | `W1` / `R1` **CLOSED** |
| `1b` Cross-restart cosign cap (`4` restarts) + `1`-unit ATA (`3` restarts) | `1` cosignature (`110,000` spent = `0.55×` cap); `tiny_ata` `[200, 429]` then `[429, 429]` × `2` | `R1` **CLOSED** |
| `1c` Cross-process concurrent burst (`3` `cosigner_v2` processes sharing state file) | Funded `[429, 200, 429]` (`110,000` spent = `0.55×` cap); `tiny_ata` `[200, 429, 429]` | `R1` **CLOSED** |
| `2a`–`2c` `SIGKILL` pre-Stage 1, mid-Stage 2, Stage 2->3 + restart | `0` leftover `.base` files; `[true, true, true]` accounts null; `478,168,200` and `478,098,200` swept (`45,000` and `115,000` fees only) | `W2` **CLOSED** |
| `2d`–`2e` `SIGKILL` Stage 3->4 post-finalisation (`1,259,189` CU) and mid-Stage 4 + restart | `0` leftover `.base` files; `476,868,240` swept; restarted status reports `outcome = "settled"`, `closed_on_failure = false`, `error = null`; recipient gained `500,000,000` lamports | `R3` **CLOSED** |
| `2f` Boot with RPC down, then RPC recovers without restart | `1` `.base` retained while RPC down; background sweeper clears to `0` `.base` files and `[false, false]` staging accounts open without restart (`30,000` fees only) | `R2` **CLOSED** |
| `3a`–`3d` Stale lane/checkpoint, post-settle dup across restart, rate-limit ordering, HTTP framing fuzz | Stale lane/checkpoint `409 reprove` (`0` lost); post-settle dup `409 already_spent` (`0` lost); exhausted rate limit rejects bad proof `429` in `0.55` ms before STARK check; `demo_server_v2` `72,001` B returns `413`; `relayer_v2` `75,001` B and `cosigner_v2` `16,385` B return `400` (`body too large`) | `W3` / `R4` **CLOSED** |
| `4` Recovery/status directory and file permissions + secret scan | `recovery_dir = 0o700`, `status_dir = 0o700`, `.base` (`454` B) `= 0o600`, `status/*.json = 0o600`, `0` secret leaks | `R6` **CLOSED** |

As documented in [WALLET.md](WALLET.md) Section 5 and [REFEREE-RELAYER.md](REFEREE-RELAYER.md), `relayer_v2`'s `submit_per_hour` counter (`3b`) remains in-memory across restarts (`429` before restart, `200` after restart), which stays within the documented operational scope because `relayer_v2` executes full host STARK preflight before spending fees.

## 3. Live Secret-Material Byte-Level Capture and Grep (Measured)

During `run_suite_a_pin3.py`, we routed all browser traffic through full-body HTTP recording proxies in front of `demo_server_v2` and `relayer_v2`, executed two shields, one private transfer to Wallet 2, one withdrawal, and Wallet 2 recovery inside Chromium, and captured the exact live bytes of `16` private secrets (`signin_sig`, `account/0..2` seeds, `nullifier_key`, `change_key`, and `xwing_seed`, plus the derived transfer change salt for `663` units, withdrawal change salt for `763` units, and X-Wing recipient note salt for `300` units) alongside the `2` Pool-derived `V2-PIN-3` deposit salts (`1,000` units each). We searched every surface for lowercase hex, uppercase hex, raw binary bytes, and base64 encodings of all `16` private secrets:

| Inspected Surface | Measured Scope | Private-Secret Hits (`16` × `4` encodings) |
|---|---|---:|
| Browser `window` globals (`Object.getOwnPropertyNames`) | Complete recursive JSON walk of non-built-in properties | **`0`** |
| `localStorage` and `sessionStorage` | All key/value pairs | **`0`** |
| OPFS `aspis-v2-rpc-bridge/ledger.jsonl` and `nonces.bin` | `364,520` B ledger (`23` `enc-data` rows, `0` `session` rows, `hasV1 = false`) and `4` used nonce slots | **`0`** |
| Entire Chrome profile directory on disk (`prof1/`) | All `83` files (LevelDB, OPFS blobs, caches, preferences) | **`0`** |
| Retained receipt files (`receipts/*.json`) | All `18` JSON receipts (`retain_receipts: true`) | **`0`** |
| Service and browser logs (`*.log`) | `validator.log`, `relayer*.log`, `server*.log`, `chrome1.log` | **`0`** |
| Relayer recovery directory (`recovery-sol/`) | Persisted `status/*.json` and `*.base` records | **`0`** |
| Captured HTTP network exchanges | `176` non-static requests and responses (excluding `test-provider.json`) | **`0`** |

In addition, `deposit_salt_observations` was empty across all `8` surfaces (including `ledger.jsonl` and HTTP traces), confirming that moving deposit-salt derivation on chain in `V2-PIN-3` eliminates deposit salts from `AS2D` wire data and transaction history rows.

## 4. Faerie Gold Attack Campaign on the `V2-PIN-3` Wallet and Cosigner (Measured)

We constructed and executed a dedicated `V2-PIN-3` Faerie Gold attack harness (`referee_faerie_gold_attacks.py`: `1:59.62` wall, `97,532` KiB RSS, `0` swaps) plus a focused follow-up script (`referee_fg_extra.py`: `0:43.60` wall, `95,572` KiB RSS, `0` swaps) covering every Faerie Gold threat vector requested for this audit.

### 4.1 `FG-1`: Refusal of Non-Derived Output and Deposit Salts

We audited all `25` exported symbols of `v2_browser_wallet.js` and exercised the WASM entry points inside a live Chromium Web Worker:

- `note_format_version()` returns `"v2-pin3"`. No exported function accepts a caller-chosen salt for deposit or output note creation.
- Calling `flow_deposit` with an injected arbitrary `salt` field ignores the caller field (`flow_deposit_ignores_caller_salt = true`) and outputs the Pool-derived deposit salt (`derive_deposit_salt_24(lane_id, expected_leaf_index)`).
- Calling `flow_notes` twice with identical inputs returns identical derived `(recipient.salt, change.salt)` with `recipient.salt != change.salt`, and `flow_change` matches `flow_notes`'s `change.salt` identically (`flow_notes_deterministic = true`, `flow_change_matches_transfer_change_salt = true`).
- Constructing `new BrowserPayment(cfg)` directly inside the Web Worker with tampered salts failed closed before proving in all three cases:
  - tampered `change.salt` on transfer: rejected with `"change salt does not match Faerie Gold capacity derivation"`;
  - tampered `recipient.salt` on transfer: rejected with `"recipient salt does not match Faerie Gold capacity derivation"`;
  - tampered `change.salt` on withdrawal: rejected with `"change salt does not match Faerie Gold capacity derivation"`.
- **Proved** by unit tests (`note_format_v2::tests::pin3_empty_slot_sentinel_rejects_zero_cm9` and `relayer_v2` zero-lane-`9` cosigner test) and source inspection (`local_payment_v2.rs`, `browser_flow_v2.rs`, `service/src/lib.rs`): commitments with `cm[9] == 0` fail closed across deposit construction, spend output construction, cosigner validation, and on-chain Pool `AS2D`.

### 4.2 `FG-2`: Incoming Duplicate-Salt Detection, Q6 Option A Refusal, `ASNE` v2 Replay, and Self-Transfer

- **Legacy `AS2D` v1 refusal:** Submitting a `96`-byte version-`1` `AS2D` instruction with a caller-supplied salt directly to Pool `f1eb3289` failed with `InstructionError(1, InvalidInstructionData)` (`1,947` CU, state unchanged).
- **Live on-chain `ASNE` v2 ciphertext replay (`referee_fg_extra.py`):** After Main shielded `1.000` SOL on `lane 2, index 1`, an attacker copied Main's genuine `152`-byte `ASNE` v2 ciphertext verbatim into a `1`-unit (`0.001` SOL) `AS2D` v2 deposit on `lane 3, index 1` (`replayed_tx_finalized = true`). Because `envelope_v2.rs:295-305` binds `NoteContext24` (containing the on-chain `note_commitment` and `leaf_index`) into both the HKDF salt and AEAD associated data, Main's fresh-device rescan rejected the replayed envelope silently at AEAD authentication (`NotForKeys`), credited `0` phantom balance, and recovered Main's exact genuine balance (`[426]`, `0` warnings).
- **Q6 Option A duplicate-nullifier deduplication:** Running the wallet's `dupnf.js` classification helpers inside Chromium against colliding nullifier pairs confirmed that an unspent collision (`150` + `600`) retains only the single highest-value spendable winner (`600`, `unspent_count = 1`, shadowed banner `null`), and a collision arriving after the nullifier is spent on chain (`AlreadySpentOnChain`) yields `0` spendable notes and populates `#dupnf-warning` (`Duplicate-nullifier`).
- **Self-transfer:** Sending `0.200` SOL (fee `37`) from Main to Main's own pasted `aspis1...` PQ address settled at `1,259,202` CU with `recipient_commitment != change_commitment` (`self_transfer_distinct_cms = true`), `0` warnings, and exact balance tracking (`[1763, 500, 400, 200]`, `2.863` SOL).

### 4.3 `FG-3`: `AS2D` v2 with Stale, Future, and Out-of-Range `expected_leaf_index`

| Target | Crafted Input (`AS2D` v2) | Measured Response | State Unchanged / Sponsor Spent |
|---|---|---|---|
| Pool `f1eb3289` (LiteSVM) | Stale `expected_leaf_index = live - 1` | `InstructionError(1, Custom(1095966778))` (`0x4153_203A` = `StaleDepositLeafIndex`, `9,847` CU) | `state_unchanged = true` |
| Pool `f1eb3289` (LiteSVM) | Future `expected_leaf_index = live + 1` | `InstructionError(1, Custom(1095966778))` (`0x4153_203A`, `9,847` CU) | `state_unchanged = true` |
| Pool `f1eb3289` (LiteSVM) | Out-of-range `expected_leaf_index = 2^20` | `InstructionError(1, InvalidInstructionData)` (`2,027` CU) | `state_unchanged = true` |
| Pool `f1eb3289` (LiteSVM) | Out-of-range `lane_id = 8` | `InstructionError(1, InvalidInstructionData)` (`2,025` CU) | `state_unchanged = true` |
| Standalone `cosigner_v2` | Stale `expected_leaf_index = 0` (`live = 1`) | `HTTP 400` (`stale deposit expected_leaf_index: 0 != live 1`) | `0` sponsor lamports spent |
| Standalone `cosigner_v2` | Future `expected_leaf_index = 2` (`live = 1`) | `HTTP 400` (`stale deposit expected_leaf_index: 2 != live 1`) | `0` sponsor lamports spent |

### 4.4 `FG-4`: Concurrent Deposits Racing for the Same `(lane_id, expected_leaf_index)`

We tested three racing scenarios and uncovered **Defects `F1` and `F2`**:

1. **Direct SOL on-chain race (`FG-4a` part 1):** Submitting two valid `AS2D` v2 transactions targeting `(lane_id = 0, expected_leaf_index = 1)` finalised transaction 1 (`seq: 1 -> 2`, `vault_lamport_delta = 7,000,000`) and rejected transaction 2 with `InstructionError(1, Custom(1095966778))` (`0x4153_203A`).
2. **Browser deposit race via controllable RPC proxy (`FG-4a` part 2):**
   - When a competing deposit landed *before* `simulateTransaction` on `(lane 2, seq 1)`, `rpc_bridge.js:99` threw `simulation rejected: ... Custom(1095966778)`. `flow-worker.js:113` cleared `deposit-submitted` and `notes`, Main's balance remained `0.000` SOL, and an immediate retry succeeded (`0.500` SOL).
   - When a competing deposit landed *after* `simulateTransaction` passed and *before* `sendTransaction` on `(lane 1, seq 1)`, `rpc_bridge.js:80` threw `RPC sendTransaction rejected: ... Custom(1095966778)`. Because `flow-worker.js:113` matches only `/simulation rejected/`, OPFS retained `deposit-submitted = "3Bye1PGF..."` (`deposit_submitted_still_set = true`). Both an immediate retry and a delayed retry threw `Error: previous shield not yet confirmed; wait and retry`, permanently wedging the browser profile against further shields (**Defect `F1`**).
3. **Sponsored SPL `cosigner_v2` concurrent race (`FG-4b`):** Two distinct funded SPL depositors (`att1_ata`, `att2_ata`) submitted valid `AS2D` v2 cosign requests targeting `(lane_id = 0, expected_leaf_index = 1)` across a `threading.Barrier(2)`. `cosigner_v2` returned `HTTP 200` to both (`cosigner_http_statuses = [200, 200]`). Broadcasting both finalised transaction 1 (`lane_seq_delta = 1`, `spl_vault_raw_delta = 5,000`) and failed transaction 2 with `InstructionError(2, Custom(1095966778))` (`0x4153_203A`), debiting `220,000` sponsor lamports total (`110,000` lamports wasted on the guaranteed loser; **Defect `F2`**).

### 4.5 `FG-5`: Five-Hop Change-of-Change Chain

Starting from Main's change note `C0 = 1,763` (produced by the `2,000 -> 200 + 1,763 + 37` self-transfer), we executed five consecutive hops strictly spending the previous change note and alternating private transfers and public withdrawals:

| Hop | Kind | Recipient / Destination | Amount / Fee | Change Output | Prove (s) | On-Chain CU | Headroom below `1,299,999` | Main Unspent Notes After |
|---:|---|---|---:|---:|---:|---:|---:|---|
| `1` | Transfer | Wallet 2 (`acct:1`) | `300` / `37` | `C1 = 1,426` | `7.252` | `1,259,340` | `40,659` | `[1426, 500, 400, 200]` |
| `2` | Withdrawal | `fresh_dest` | `200` / `37` | `C2 = 1,189` | `7.267` | `1,261,296` | `38,703` | `[1189, 500, 400, 200]` |
| `3` | Transfer | Wallet 2 (`acct:1`) | `400` / `37` | `C3 = 752` | `6.754` | `1,257,227` | `42,772` | `[752, 500, 400, 200]` |
| `4` | Withdrawal | `fresh_dest` | `150` / `37` | `C4 = 565` | `6.849` | `1,260,069` | `39,930` | `[565, 500, 400, 200]` |
| `5` | Transfer | Wallet 3 (`acct:2`) | `100` / `37` | `C5 = 428` | `7.244` | `1,260,707` | `39,292` | `[500, 428, 400, 200]` |

All five hops settled below `1,299,999` CU (peak `1,261,296` CU) with `5/5` distinct nullifiers, `5/5` distinct change commitments, and exact unspent-note tracking.

### 4.6 `FG-6`: Fresh-Device Restore and Live Spend of Recovered Chained Notes

Opening a brand-new Chromium profile (`prof-fresh`, empty OPFS and storage) against the chain produced in Section 4.5 recovered Main's exact unspent notes `[500, 428, 400, 200]` (`0` warnings) and Wallet 3's received note `[100]` (`0` warnings). From the fresh device alone, Main first withdrew `363` units (fee `37`, spending `500 -> 100` change, `1,261,418` CU), exposing the recovered `5`th-hop chained change note `C5 = 428` as the largest note, and then withdrew `100` units (fee `37`) directly from `C5 = 428`, settling `C6 = 291` at `1,261,833` CU (`chained_spend_from_fresh_device_exact = true`). Final Main notes were `[400, 291, 200, 100]` and `fresh_dest` received exactly `813,000,000` lamports (`200 + 150 + 363 + 100` units).

In the focused follow-up run (`referee_fg_extra.py`), waiting for the background balance sync to become idle before switching `#scan-select` confirmed exact fresh-device recovery of both Main's chained change (`[426]`, `0` warnings) and Wallet 2's received notes (`[300, 200]`, `0` warnings), followed by a fresh-device withdrawal settling at `1,260,610` CU (`dest_lamports = 200,000,000` exact). We also noted as an informational UI observation that `page.js:343` binds `#scan-select` solely to the `scan` action (`deposit`, `payment`, `withdrawal`, and `balance` always use `accounts[0]`).

## 5. Numbered List of Newly Discovered Defects (`F1`–`F2`) and Scope Items

### F1 (Medium): Permanent Browser Deposit Wedge on Lost `AS2D` v2 Race After `simulateTransaction` or Dropped `sendTransaction`

- **Location:** [flow-worker.js](wallet/web/flow-worker.js#L67-L75), [flow-worker.js](wallet/web/flow-worker.js#L108-L114), and [rpc_bridge.js](wallet/web/rpc_bridge.js#L80), [rpc_bridge.js](wallet/web/rpc_bridge.js#L107).
- **Cause:** `flow-worker.js` persists `bridge.store(key+'-deposit-submitted', txSig)` to OPFS before calling `submitDirect` or `submitSponsored`, and its `catch` block clears `deposit-submitted` and `notes` only when `/simulation rejected/.test(String(error))` matches. Under `V2-PIN-3`, concurrent deposits to the same lane compete for `expected_leaf_index`. If a competing deposit lands after `simulateTransaction` succeeds and before `sendTransaction` is accepted (or if an RPC node rejects or drops `sendTransaction`), `rpc_bridge.js:80` throws `RPC sendTransaction rejected: ...` (or times out at line `122`), leaving `deposit-submitted` set to a signature that never landed on chain. Every subsequent shield invokes `reconcileDeposit()` (`flow-worker.js:67-75`), receives `getSignatureStatuses([sig]) === [null]`, and throws `previous shield not yet confirmed; wait and retry` indefinitely because `reconcileDeposit()` never checks blockhash expiration and no UI reset control exists. Both direct SOL (`line 113`) and sponsored SPL (`line 109`) paths are affected.
- **Measured impact (`FG-4a`):** Racing `(lane 1, seq 1)` immediately before `sendTransaction` produced `RPC sendTransaction rejected: ... Custom(1095966778)`, left `deposit-submitted` set in OPFS (`3Bye1PGF...`), and caused all subsequent shield retries on that profile to fail with `previous shield not yet confirmed; wait and retry` (`retry_after_send_ok = false`). No user funds were lost, but shielding on that Pool became permanently unusable in that browser profile.
- **Required fix:** Clear `deposit-submitted` and `notes` whenever `sendTransaction` fails synchronously before broadcast (e.g. `RPC sendTransaction rejected` or transport failure before submission). Additionally, persist the transaction's `lastValidBlockHeight` (and `recentBlockhash`) alongside `deposit-submitted` so that when `getSignatureStatuses` returns `null`, `reconcileDeposit()` queries `getBlockHeight` / `isBlockhashValid` and clears the stale marker once the blockhash has expired.

### F2 (Low/Medium): `cosigner_v2` Double-Signs Concurrent Racing `AS2D` v2 Deposits for the Same `(lane_id, expected_leaf_index)`

- **Location:** [service/src/lib.rs](wallet/service/src/lib.rs#L793-L802), [service/src/lib.rs](wallet/service/src/lib.rs#L1179-L1252), and [service/src/lib.rs](wallet/service/src/lib.rs#L1546-L1599).
- **Cause:** Under `V2-PIN-3`, at most one `AS2D` v2 deposit can succeed for a given `(lane_id, expected_leaf_index)`. `CosignWindow` serialises and persists pending unconfirmed deposits per `source_token_account` (`pending_sources`), preventing one ATA from over-committing its balance, but does not track or deduplicate pending `(lane_id, expected_leaf_index)` pairs across distinct depositors. Two concurrent requests targeting the same lane and leaf index both pass `validate_cosign_against_lane` and `simulateTransaction` before either transaction is broadcast.
- **Measured impact (`FG-4b`):** Two distinct funded SPL depositors racing across a `threading.Barrier(2)` for `(lane 0, seq 1)` both received valid sponsor signatures (`HTTP 200`). Broadcasting both finalised one deposit and failed the second on chain with `InstructionError(2, Custom(1095966778))`, debiting `220,000` sponsor lamports total (`110,000` lamports wasted on the guaranteed loser). Hourly sponsor loss remains bounded by `cosign_spend_lamports_per_hour` (`R1`).
- **Required fix:** Persist a `pending_lane_leaves: BTreeMap<(u8, u64), PendingLeafSlot>` map inside `CosignWindow` under the existing cross-process `flock`, prune entries once their committed signature finalises, fails, or expires past `PENDING_SOURCE_TTL`, and reject concurrent requests targeting an already-reserved `(lane_id, expected_leaf_index)` with `HTTP 409` (`lane leaf index already has a pending sponsored deposit; retry`).

### Retained Operational Scope Items

Outside `F1` and `F2`, the operational deployment scope from [WALLET-PIN3.md](WALLET-PIN3.md) Section 4 and [REFEREE-RELAYER.md](REFEREE-RELAYER.md) remains unchanged: TLS termination and reverse-proxy per-IP rate limiting (covering `relayer_v2`'s in-memory `submit_per_hour` counter across restarts), alerting on `GET /health` `retained_orphans`, a periodic width-24 `AS2C` checkpoint keeper, live-cluster Solflare and hardware-wallet testing once devnet enables sBPF v3 and SIMD-0385 v1 transactions, and closure of all formal obligations listed in [V2-PIN-3.md](V2-PIN-3.md).

## 6. Where This Comes From

Audited commit `835386204c1` (`6e5a437acd9`) over pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`; frozen `V2-PIN-3` specification and manifests in [V2-PIN-3.md](V2-PIN-3.md), [FAERIE-V2.md](FAERIE-V2.md), [PIN3-FIX.md](PIN3-FIX.md), and [pin_check3.sh](pin_check3.sh); migration record in [WALLET-PIN3.md](WALLET-PIN3.md); prior audit baselines in [REFEREE-WALLET.md](REFEREE-WALLET.md), [REFEREE-WALLET2.md](REFEREE-WALLET2.md), and [REFEREE-RELAYER.md](REFEREE-RELAYER.md); and inspected wallet and service sources under `docs/v2-128/wallet/`.
