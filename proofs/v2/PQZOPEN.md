# Open items of the pq-zcash goals assessment

Source revision `bfddc49eb07` plus this document and `docs/v2-128/pqzopen/`; wallet source under `v2-browser-wallet/` and `docs/v2-128/cli-wallet/` read, not modified.

The earlier assessment left seven goals unverified and marks several others partial because nobody had traced the wallet code or run it under cloning and restore. This note settles those items from the source and from two local test programs. The on-chain LiteSVM stack (pinned ELFs, `relayer_v2`, the signed payment matrix) was not run: the job allowed no network use, the Rust crates could not be resolved offline (the lockfile asks for `hybrid-array 0.4.16`, which is not in the local registry cache), and no ELF with a pinned hash exists on the machine used. Every statement about chain behaviour below therefore cites source or an existing record and is marked as such.

## Verdicts

| Goal | Document | Verdict here | Basis |
| --- | --- | --- | --- |
| Z16 The payee recomputes the note | Unverified | Met | Source trace, section 1.1 |
| R43 Accepting or reacting reveals nothing | Unverified | Partial | Source trace; one exception, section 1.1 |
| Z25 No visible reaction to decryption | Met | Partial | The step receipt, section 1.1 |
| R46 Outgoing recovery and single-output disclosure | Unverified | Not met | Source trace, section 1.2 |
| Z22 Outgoing recovery is optional and invisible | Unverified | Not met | Source trace, section 1.2 |
| Z23 A payment can be disclosed from seed and chain | Not met | Not met, cheaper than stated | Section 1.2 |
| Z30 Expiry gives certainty | Unverified | Not met | Source trace, section 1.3 |
| Z24 Reads are independent of secrets | Partial | Partial, list corrected | Source trace, section 1.4 |
| R44 Reads stay safe after restore or clone | Partial | Partial | Sections 1.4 and 2 |
| Z26 Building needs no memory; clones need no coordination | Unverified | Partial | Tests, section 2 |
| Z28 One approval, one effect | Partial | Partial | Tests and relayer source, section 2 |
| R39 Files are only a cache | Partial | Partial; CLI wallet Not met without `--key-file` | Section 2.4 |

## 1. Source traces

Line numbers refer to `v2-browser-wallet/` unless a path says otherwise.

### 1.1 Crediting a received note (Z16, R43, Z25)

The browser wallet never trusts a decrypted note by itself. `flow_balance` (`src/balance_v2.rs:72`) walks the finalized Pool transactions and, for each settled `ASQ2` request, takes the recipient and change commitments from the request itself (`balance_v2.rs:246-263`, after checking the pool and domain at `:240` and `:265`). The envelope bytes are accepted only if they match the `delivery_digest` of that request (`decode_carrier_24`, `:276`). For a public `AS2D` deposit the wallet derives the salt from lane and leaf index and recomputes the commitment from the instruction's owner key and amount (`:221-222`).

The payee decrypts with `scan_note_24_resilient` (`:314`), and `scan_note_24` recomputes the commitment from the decrypted owner key, value, asset and salt and compares it with the on-chain commitment (`src/envelope_v2.rs:406` for recipient envelopes, `:441` for change envelopes; `commitment_bytes`, `src/note_format_v2.rs:174`). A mismatch becomes `SkippedMalformed` and is recorded without aborting the scan (`balance_v2.rs:356-363`). The wallet then requires `derive_owner_key_24(nk)` to equal the note's owner key (`:329`, `:378`) and derives the nullifier. Membership in the tree follows because the leaves are rebuilt from the same transaction list and the rebuilt root and leaf count of all eight lanes must equal the lane accounts read in bulk (`:408-420`); a mismatch fails the whole scan. Duplicate nullifiers are handled by `ReceivedNoteBook24` (`src/received_v2.rs:140`). The Rust unit tests `d2_malformed_and_commitment_mismatched_payloads_skipped_not_fatal` (`envelope_v2.rs:758`) and the balance summary cases (`balance_summary_v2.rs:133-182`) exercise this path; they were not run in this job because the crate does not build offline.

Z16 is Met for notes delivered by the settling transaction and for public deposits.

For R43, `flow_balance` is a pure function of data handed to it by the worker. It issues no network request, and the bulk reads that precede it (`web/balance.js:33-64`) do not depend on any note. One exception exists. After every step `flow-worker.js:339-354` posts a receipt to the page origin, and for the `scan` step the body contains `scanned` (whether a note was found) and, when none was found, the error text `No unspent received note in the complete Pool scan`. The demo server answers 404 unless `retain_receipts` is set (`demo_server_v2.py:349-351`), but the request and its body leave the browser either way. An origin that logs request bodies therefore learns whether a scan found a note. R43 is Partial for that reason, and Z25, which the document marks Met on the strength of the local banner, is Partial too.

### 1.2 What the change envelope records (R46, Z22, Z23)

A change envelope is the 152-byte symmetric envelope of `encrypt_change_note_24` (`src/envelope_v2.rs:286`). Its plaintext is `owner_key || value || asset_id || salt` of the change note only (`encode_plaintext`, `:141-151`). It records neither the payee nor the amount sent. The recipient envelope is sealed with a fresh X-Wing encapsulation (`encrypt_recipient_note_24`, `:244`, `recipient_pk.encapsulate()` at `:253`), and the sender does not keep the shared secret, so nothing on chain lets the sender decrypt it afterwards. The local ledger holds only the change note and the pending withdrawal change (`web/flow-worker.js:259`, `web/dupnf.js:23`); the recipient is held in page memory for the receipt text (`web/page.js:250`) and is not stored. R46 and Z22 are Not met: no outgoing recovery exists, visible or invisible.

The amount sent is recoverable by arithmetic from data the wallet already has (spent input value minus change value minus the public fee in the request), but the wallet does not do this and the payee stays unknown.

Z23 is cheaper to meet than the document says. Output salts are derived, not random: `construct_transfer_outputs_24` takes the recipient salt from `derive_output_salts_24(nk, input_salt)` (`src/note_format_v2.rs:420`). A sender who spent note N can recompute the recipient's salt from the seed and the chain, and given a candidate payee owner key and amount can check the result against the recipient commitment in the settling transaction. A disclosure tool would therefore need no stored record, only the payee's `aspis1` address and the amount, and it would disclose exactly those. The remaining gap is that the wallet cannot find the payee on its own.

### 1.3 Expiry (Z30)

`expires_at_slot` occurs only in the V1 pool wallet (`crates/aspis-pool-wallet-v1/src/pool_transport.rs:97`, `transaction_builder.rs:367`, `durable_state.rs:969`) and in the V1 pool README (`programs/aspis-pool/README.md:193`, which the page itself labels an earlier integration). It does not occur in `v2-browser-wallet/`, in `v2-wallet-service/` or in the V2 statement types (`crates/aspis-statement/src/pool_v1/f5w24_types.rs:300-328`, `:547-600`, which carry anchor sequence, anchor root, nullifier, commitments, fee and `delivery_digest` and no slot or time). A V2 payment instead goes stale when its lane advances: the statement binds the live snapshot and the candidate afterstate of one output lane (`f5w24_types.rs:556-566`), and `relayer_v2` classifies the resulting failure as `reprove` (`v2-wallet-service/src/bin/relayer_v2.rs:1766-1795`). That bounds a proof by lane traffic and gives no time bound. Staged upload transactions carry ordinary blockhash lifetimes, and the browser gives up polling after 180 s with `Outcome unknown; do not resend` (`web/relayer-poll.js:4`, `:21`). The wallet has no signal of its own about whether a staged payment can still settle after that. Z30 is Not met.

### 1.4 Secret-dependent reads (Z24, R44)

Every RPC the browser wallet issues, with the origin of its arguments:

| Query | Location | Arguments |
| --- | --- | --- |
| `getTransaction` of the pool creation signature | `web/balance.js:33` | Public deployment constant |
| `getProgramAccounts` for the eight lanes and for all `ASNF24V1` markers | `web/balance.js:38`, `:41` | Pool program, pool account, fixed sizes and magic |
| `getSignaturesForAddress` on the pool | `web/balance.js:58` | Pool address; `until` is the profile's scan cursor and `before` a paging cursor |
| `getTransaction` of every pool signature | `web/balance.js:64` | The whole pool history |
| `pool-index?after=<cursor>` on the page origin | `web/balance.js:49`, `web/rpc_bridge.js:138` | The profile's scan cursor |
| `getMultipleAccounts` of the eight lanes | `src/local_payment_v2.rs:295-312`, `src/rpc_bridge.rs:54` | Fixed addresses in fixed order (`local_payment_v2.rs:2331-2398` tests that no single-lane or single-marker query occurs) |
| Marker scan after settlement | `src/local_payment_v2.rs:1988` | Bulk `getProgramAccounts` |
| `getAccountInfo` of the withdrawal destination | `web/flow-worker.js:236` | User-chosen public destination |
| `getMinimumBalanceForRentExemption` | `web/flow-worker.js:244` | Constant |
| `getBalance` or `getAccountInfo` of the destination after settlement | `src/local_payment_v2.rs:2015`, `:2017`; `src/rpc_bridge.rs:115` | The same destination |
| `getLatestBlockhash` | `src/browser_flow_v2.rs:323` | None |
| `getSignatureStatuses`, `getBlockHeight`, `isBlockhashValid` for a pending deposit | `web/deposit-reconcile.js:24`, `:33`, `:42` | The wallet's own public deposit signature and blockhash |
| `getBalance` or `getTokenAccountBalance` of the connected Solana account and `flow-config?wallet=` | `web/page.js:199-210`, `:313` | The connected public Solana address |

No query takes a spending key, a note commitment, a nullifier, a marker address or a lane chosen by the payment as its argument. Three kinds of argument still depend on the user. The withdrawal destination is queried before and after the withdrawal, so an RPC provider sees the destination from the browser's address before the relayer submits; the destination becomes public in the settling transaction anyway, but the link to the browser address comes earlier and from a second party. The scan cursor in `until` and in `pool-index?after=` identifies the profile's last synchronisation point, so a provider or index server can recognise a returning profile and tell a fresh or restored one from a current one. The connected Solana address is queried at deposit time; it is public and is the account that signs the deposit.

The document's remark about `owner.slice(0, 16)` is correct but concerns local storage only: `flow-worker.js:153` builds a key prefix for the encrypted OPFS ledger, and the prefix is never sent anywhere. Z24 stays Partial, and the withdrawal destination and the scan cursor are the two named exceptions. R44 stays Partial for the same reasons.

## 2. Clone and restore tests

These tests ran on 23 December 2026 on a macOS arm64 development machine, with Chrome 159.0.8154.113 for the browser test and Node 23.1 for the selection test. Source revision `bfddc49eb07`.

### 2.1 Nonce store under restore and cloning (measured)

`docs/v2-128/pqzopen/run_nonce_profiles.py` starts real headless Chrome processes, each with its own `--user-data-dir`, loads `nonce_probe.html` from loopback, and drives the wallet's own `rpc_bridge.js` and `nonce.js` unmodified inside a dedicated worker, so the reservations land in real OPFS (`nonces.v2.bin`, `nonces.pending`, `ledger.jsonl`). The only stand-in is the hash function, a synchronous SHA-256 in `sha256sync.js` in place of the wasm export, which the store uses for record checksums and the journal chain. Pairs P1 to P6 are distinct `(statement, nonce)` pairs. Result file: [nonce_profiles_result.json](pqzopen/nonce_profiles_result.json); wall time 6.59 s, largest process 200 MB resident, no swap (two identical runs gave identical results).

| Step | Result |
| --- | --- |
| Profile A reserves P1, P2, then P1 again | true, true, false |
| Profile directory copied while Chrome is closed (the backup) | A keeps going: P3, P4 reserved (true, true), P1 refused |
| Backup restored to a new directory and opened | Opens without error. P3 and P4, reserved only after the backup, are accepted again (true, true). P1 and P2 refused |
| Second device restored from the same backup, and profile A, each reserve P5 | true on both |
| A fresh profile reserves P1, which A already used | true |
| Web Lock `aspis-v2-rpc-bridge`: a second tab of profile A, and a tab of another profile | Second tab of A refused (false); the other profile acquires (true) |

The Web Lock and the nonce log protect one profile against its own two tabs and against a crash (`nonce.js:50-70`; the CLI crash tests of `docs/v2-128/cli-wallet/test_cli_wallet_matrix.py` cover the same format). Across profiles they do nothing, and a restored older log is accepted without any signal, because its records, checksums and journal chain are internally consistent.

What the nonce log is for decides how much this matters. The reserved pair is `(SHA-256 of the public statement, master seed)`, and the master seed is 32 fresh bytes from `getrandom` on every proof (`crates/aspis-r1-cost-probe/src/f5w24_prover.rs:2923-2924`), with retry seeds hashed from it (`:2890`). Browser key derivation does not touch it (`web/keys.js:6`). A rolled-back or cloned log therefore causes no seed reuse unless the platform random generator repeats a 256-bit value, and the zero-knowledge premise in [TRUST-V2.md](TRUST-V2.md) (fresh independent uniform seeds) is the premise that carries the weight. The log is defence in depth against a repeated generator output, and a restore removes that defence silently. This note does not change the premise and does not claim the log provides more.

### 2.2 Two profiles of one account choosing notes (measured on the wallet's own selection code)

`docs/v2-128/pqzopen/clone_selection.test.mjs` imports `web/dupnf.js` unmodified and models chain state as the set of spent nullifiers (`node --test`, 4 of 4 pass). Payment selection in the worker uses the cached scan from the last sync plus the local held list, not a fresh scan (`flow-worker.js:161`, `:220`); the page refreshes that cache at connect (`web/page.js:368`) and after each step.

1. Two profiles with the same cache pick the same note and therefore the same nullifier.
2. After profile A spends N1, a profile B that connected earlier still picks N1. The pool rejects it, because the settlement creates a marker for the nullifier and the relayer refuses a duplicate in-flight nullifier (`relayer_v2.rs:481`, `:566`) and a spent marker (`:1787`); the wallet reports `Try again` or `Note already spent` (`flow-worker.js:287`, `:301`). After B rescans it selects A's change note.
3. A profile that has not yet seen a larger note pays from a smaller one. Both payments can settle, each from a different note and each after its own user action. That is two approvals with two effects.
4. After an `Outcome unknown; do not resend` error (`flow-worker.js:302`) the worker still refreshes the balance (`:325`). The refresh marks the input spent and offers the change note, so a second click pays again from the change. The error text tells the user not to resend, and nothing in the wallet prevents it.

Because outputs are deterministic functions of the input note, the spending key and the amounts (`flow_notes`, `src/browser_flow_v2.rs:128-163`; salts from `derive_output_salts_24`), two clones that pick the same input build identical output commitments, so the pool's one-nullifier rule is the only coordination that safety needs. The per-lane `reprove` outcome also occurs between unrelated users of one lane, so a clone is not the only way to meet it.

Not tested: the full chain path with two live browsers against LiteSVM and `relayer_v2`. Items 2 and 4 rest on the cited relayer source, the pool marker semantics proved and tested elsewhere (`FUNDS.md:61`, `:77`), and the eight devnet replay rejections in [DEVNET5.md](DEVNET5.md) (rows with outcome `replay`).

### 2.3 Verdicts for Z26 and Z28

Z26 is Partial. Constructing a payment needs no device memory: the nonce log is the only state that cannot be rebuilt from the seed and the chain, and section 2.1 shows what it does and does not protect. Clones need no coordination for safety. They do need it for liveness, since a stale cache makes a payment fail, and a restored profile silently loses the repeated-output guard.

Z28 is Partial, as in the document. One note cannot be spent twice. A wallet that has lost track of a payment, through the unknown-outcome path of section 2.2 item 4, offers the change note and can pay twice on a second click.

### 2.4 R39 for the CLI wallet

The document recommends generating a random seed "and back it up, as the CLI wallet does". The CLI wallet has no backup or export command (`docs/v2-128/cli-wallet/src/main.rs:2081-2095` lists `init`, `address`, `balance`, `scan`, `deposit`, `transfer`, `withdraw`, `nonce-status` and `rekey`). `init` draws a random seed and keeps it only inside the encrypted `identity.enc` (`main.rs:1442-1447`), unless `--key-file` is given, in which case the seed is the 32-byte secret of a Solana keypair. Losing `identity.enc` without `--key-file` loses the keys. R39 is Partial for the browser wallet (keys come back from the wallet signature, notes from the chain) and Not met for the CLI wallet in its default mode.

## 3. Checks of the document's claims

Confirmed against the records: the verdict counts (25 Met, 18 Partial, 13 Not met, 17 Not attempted, 7 Unverified, 80 goals, each of R1 to R47 and Z1 to Z33 once); 65,372 + 848 = 66,220 staged bytes (`BROWSERDEVNET.md`); transfer and withdrawal carriers of 1,608 and 360 bytes and the 152-byte against 0-byte deposit payloads (`UNLINK3.md:86`); the 1,248-byte recipient and 152-byte change envelopes (`UNLINK3.md:26`); the 2,024-character address (`WALLET.md:17`); a worst-case settlement of 1,274,148 CU (`REVIEW-V2.md:56`, `REFEREE-PIN5-2.md:59`); 60,000,000 / 1,274,148 = 47.09 and 117.7 per second at 2.5 slots per second; eight devnet replay rejections; the prefunded-marker test (`pool_marker_prefunded_succeeds`, `FUNDS.md:77`); the signature-derived browser key (`web/keys.js`); one `signMessage` at connect (`web/page.js:364`) and none per payment, so R7 holds within a session.

Corrections and qualifications, in the order they appear in the document:

1. **R7 and R29 single-thread time.** The document gives 6.6 to 7.4 s. The V2-PIN-5 browser records give 6.72 to 8.45 s over eight proofs (`pin15/single.json`, `proof_seconds`) and 6.98 to 7.39 s in `V2-RECORD.md:153-154`; no record contains 6.6 s. The eight-thread range of 2.6 to 3.1 s matches `pin15/parallel.json` (2.55 to 3.09 s); `V2-RECORD.md:150-154` gives 2.28 to 2.53 s on other runs, and four threads take 3.13 s (`PARITY3.md:18`). On devnet with eight threads the browser took 3.18 to 5.47 s per proof (`BROWSERDEVNET.md`, section 3).
2. **Z18 rescan time.** 1.33 s is the fresh-device rescan against a local LiteSVM validator with a short history (`pin15/single.json`, `audits.fresh_device_rescan`; `WALLET-PARITY2.md:47`). On devnet the same recovery took 69.2 s for each pool (`BROWSERDEVNET.md`, section 3). The row needs both figures.
3. **R10 privacy figure.** "Privacy is 130.24 bits" is the transcript term `D(2^20, 2^96)`, ε = 2^-130.24, at 2^20 sessions and attacker work 2^96 (`UNLINK3.md:62`). The composed single-key bound at the same operating point is ε = 1.71 × 10^-19 = 2^-62.34, which `UNLINK3.md` reports as 158.34 bits work-normalised, `log2(Q/ε)`. The three numbers are different metrics and the row should name which one it uses.
4. **R21.** "The CLI wallet uses a random seed and is unaffected" holds for `init` without `--key-file`. With `--key-file` the seed is a Solana secret key and the quantum exposure is the browser wallet's.
5. **Fix 1.** The CLI wallet does not back up its seed (section 2.4).
6. **R32.** The 60M CU block limit is not in our records, so the 47 per block and 118 per second are arithmetic on an external parameter that should be checked against the current Solana limit. The shared-writable-account limit, which the row mentions, may bind earlier.
7. **Z25.** See section 1.1, the step receipt.
8. **Z26.** Partial after the tests of section 2; the document's "have not been tested" no longer applies to the wallet-level behaviour.
9. **Z30.** The goal text can drop "unverified": V2 has no expiry field, and staleness is bounded by lane state only.

## 4. Wallet changes these findings imply

1. **Step receipt.** Stop posting `scanned` and the scan error text, or post a fixed-shape body from every step and never post when `retain_receipts` is off. This closes Z25 and the exception in R43 (`flow-worker.js:339-354`).
2. **Unknown outcome.** Write a pending record holding the input nullifier before submit (`flow-worker.js:286`). After a timeout, block further payments until the bulk marker scan shows the nullifier either spent or still unspent with a moved lane, and say which. This closes the second-click path in Z28.
3. **Withdrawal destination reads.** Take the destination's before and after balances from `getTransaction` metadata of the settling transaction (pre and post balances) and from one bulk `getMultipleAccounts` that includes decoy accounts, so no query names the destination alone (`flow-worker.js:236`, `src/local_payment_v2.rs:2015`).
4. **Scan cursor.** Fetch signature pages without `until` and filter locally, or send the cursor only to a server the user controls (`web/balance.js:49`, `:58`). The cost is a longer first page.
5. **Nonce log under restore.** The wallet cannot detect a rolled-back log. Hedging the master seed with a persistent counter and the log tail (`f5w24_prover.rs:2923`) would keep a repeated generator output from repeating a seed, but that file is part of the pinned prover and changing it is a pin decision, not a wallet-only change.
6. **Stale caches.** Refresh the scan at the start of every payment step rather than only at connect, as the CLI wallet does (`docs/v2-128/cli-wallet/src/main.rs:1833`); this removes failed payments from stale clones (`flow-worker.js:220`).
7. **Outgoing disclosure.** Add a disclosure command that takes a payee address and an amount, recomputes the recipient salt from the seed and the spent note, and checks the commitment on chain (Z23). Outgoing recovery of unknown payees needs a record of the payee, which fits in neither the 152-byte envelope nor the 1,608-byte carrier without changing wire lengths, and so changes R14.
8. **CLI seed.** Add an export and import path for the CLI seed before recommending it as the model for the browser wallet.

## 5. Reproduction

From the repository root: `node --test docs/v2-128/pqzopen/clone_selection.test.mjs`, and `python3 docs/v2-128/pqzopen/run_nonce_profiles.py <chrome-binary> . <empty-work-dir> <result.json>` (needs `websocket-client`). Both use loopback only. The on-chain items marked "not tested" need the pinned LiteSVM harness of [BROWSERDEVNET.md](BROWSERDEVNET.md) and `docs/v2-128/cli-wallet/test_cli_wallet_matrix.py`, which require the build host and its prepared tree.
