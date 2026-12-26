# V2 wallet key hierarchy (R10 candidate)

This release changes the wallets only. The on-chain programs, the verifier, the AIR and the pinned proof format are untouched: every proof is still 65,372 bytes and every verifier transaction stays below the 1,299,999 compute-unit cap (measured peaks: 1,258,415 in the CLI matrix, 1,265,993 in the signature-mode browser suite, 1,262,027 in the phrase-mode suite, 1,263,592 in the password-mode suite). The browser wallet (`v2-browser-wallet`) and the CLI wallet (`docs/v2-128/cli-wallet`) share one Rust module, `v2-browser-wallet/src/keys_v2.rs`, so a recovery phrase opens the same wallet in both.

Quantities below are labelled: **measured** (a run recorded in `docs/v2-128/pin16/`), **estimated** (arithmetic from a measurement), **checked** (an assertion in a test that ran), **not done**.

## 1. Seed modes

Every mode ends in a 32-byte master. Everything below the master is one versioned derivation (section 2).

| Mode | Master | Stored |
| --- | --- | --- |
| Recovery phrase (default) | 32 random bytes from the operating-system generator, shown once as 24 words | Browser: AES-GCM ciphertext in IndexedDB. CLI: the encrypted identity file |
| Solflare + password | `HKDF-SHA256(salt = "aspis:v2:master:solflare-password:v1", ikm = wallet_signature(64) \|\| Argon2id(password)(32), info = "aspis:v2:master:v1")` | Nothing. The master is recomputed from the wallet signature and the password at every session |
| Signature only (existing accounts) | The pre-R10 derivation, unchanged: `HKDF(signature, "account/N")` in the browser, the Solana key's signature in the CLI with `--key-file` | Nothing |
| Watch-only | None. An incoming viewing key (section 5) | The key |

The recovery phrase is a BIP-39 encoding of the 32 bytes: 256 entropy bits plus the first 8 bits of their SHA-256, as 24 words of 11 bits. The English wordlist is the official `english.txt` (2,048 words), SHA-256 `2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda`; the wallet refuses to build if the embedded copy hashes differently. The three official BIP-39 vectors for 32 bytes of `0x00`, `0x7f` and `0xff` pass. The wallet does not run the BIP-39 PBKDF2 step: the master is the entropy itself.

Creating a wallet shows the 24 words once and asks for three words at random positions before anything is stored. In the CLI a wrong word aborts before an identity file exists. `init`, `restore` and `migrate` are the commands; the phrase goes to a 0600 file (`--phrase-out-file`) or to the terminal, never to a log. In the browser the phrase is not stored anywhere except as the encrypted seed, and "Show recovery phrase" in the Backup box displays it again from that store.

Solflare + password: the wallet signs the existing fixed message (`WALLET_KEY_MESSAGE`, the same bytes as `web/keys.js`), checks the signature is deterministic, and derives the master on the device in a Web Worker. The user interface says: "Protected by your password if your Solana key is ever exposed."

Signature only keeps working. Its wallet shows a "Move funds to a new wallet" button (CLI: `migrate`). Migration creates a new recovery-phrase wallet, asks for the phrase confirmation, then pays every note of the old wallet to the new wallet's published address by ordinary private transfers (fee per note as usual) and saves the new seed. The browser suite (`e2e-migrate.json`) moved two notes, 1.926 SOL after fees, and a fresh profile restored the new wallet from its phrase.

## 2. Key tree (version 1)

All strings are ASCII bytes. `Extract(salt, ikm)` and `Expand(prk, info, 32)` are HKDF-SHA256. `u32le` is a four-byte little-endian integer.

```
spend_root = Expand(Extract("aspis:v2:keytree:v1", master), "aspis:v2:keytree:v1:spend")
view_root  = Expand(Extract("aspis:v2:keytree:v1:view-salt", spend_root), "aspis:v2:keytree:v1:view")
xwing_seed = Expand(Extract("aspis:v2:keytree:v1:view-salt", view_root), "aspis:v2:keytree:v1:xwing")
change_key = Expand(Extract("aspis:v2:keytree:v1:view-salt", view_root), "aspis:v2:keytree:v1:change-envelope")

nk_addr(d)   = derive_identity_key_24( Expand(Extract("aspis:v2:keytree:v1", spend_root), "aspis:v2:keytree:v1:nk-addr" || u32le(d)) )
nk_chg(salt) = derive_identity_key_24( Expand(Extract("aspis:v2:keytree:v1", spend_root), "aspis:v2:keytree:v1:nk-chg" || salt_bytes(40)) )
owner(d)     = derive_owner_key_24(nk_addr(d))
```

`derive_identity_key_24`, `derive_owner_key_24`, `derive_output_salts_24` and the note constructors are the existing pinned functions in `note_format_v2.rs`. They are not edited. The change note of a spend gets its salt from `derive_output_salts_24(nk_in, salt_in)` as before, and its spending key is `nk_chg(change_salt)`. A note therefore has one of two kinds of key: `nk_addr(d)` for a note paid to receiving address `d`, or `nk_chg(salt)` for a change note.

Direction of derivation. `spend_root` produces the viewing keys. Nothing derived from `view_root` produces `spend_root` or any `nk`. `owner = derive_owner_key_24(nk)` is one way. So the X-Wing key and the change-envelope key are exactly what an incoming viewing key must carry, and the spending side is not recoverable from them.

Browser accounts. Account 0 is the master itself. Account `n >= 1` has master `HKDF-SHA256(salt = "aspis:v2:keytree:v1:account", ikm = master, info = u32le(n))`. One phrase therefore opens the same main wallet in the browser and the CLI.

Legacy scheme. `KeyScheme::Legacy` reproduces the pre-R10 single-seed derivation (one `nk`, one address, `nk_chg = nk`). Version-2 CLI identity files load as `LegacyFixed`, and signature-only browser accounts keep the old code path. Both still scan and spend.

Receiving addresses. Address 0 is the published `aspis1…` address. Each deposit uses a fresh address from a counter (`next_address`, starting at 1, stored before the deposit is built so a retry never reuses one). All addresses of a wallet share one X-Wing public key, because ML-KEM has no key diversification. Two `aspis1` strings of the same wallet therefore have the same X-Wing field and are linkable by anyone who holds both strings. What the split removes is on-chain linkage: owner keys differ per deposit.

## 3. Argon2id parameters and timings

Parameters: Argon2id, version 0x13, memory 65,536 KiB (64 MiB), 20 passes, 1 lane, 32-byte output. Salt: `SHA-256("aspis:v2:argon2-salt:v1" || wallet_pubkey)`. The password is NFKC-normalised and lower-cased before use. Crate `argon2 =0.5.3`, no threads.

Measured, headless Chromium 1228 on the build host, WebAssembly with SIMD, single thread, inside a Web Worker, 3 runs (`pin16/argon2-timing-grid.json`, `pin16/argon2-timing-final.json`):

| m (KiB) | t | ms |
| --- | --- | --- |
| 65,536 | 1 | 60 |
| 65,536 | 3 | 157 |
| 65,536 | 6 | 299 |
| 65,536 | 12 | 591 |
| 65,536 | 16 | 783 |
| **65,536** | **20** | **911 to 924** |
| 65,536 | 24 | 1,100 |
| 32,768 | 12 | 279 |
| 131,072 | 6 | 612 |

The production setting is t = 20 at 64 MiB, about 0.9 s on a desktop-class core. 64 MiB is the memory a phone can allocate to a WebAssembly worker; memory, not passes, is what slows an attacker's hardware, so the budget was spent on passes at the largest memory we would ask a phone for. Measured native release timing (build host): t = 3 87 ms, t = 12 288 ms, t = 20 469 ms, t = 24 560 ms. Phones are slower than this host; we did not measure one.

Minimum passphrase strength. The password must be at least 5 distinct words, each in the BIP-39 list (NFKC, lower case, separated by spaces or hyphens). The wallet's Generate button draws six words uniformly (66 bits). The policy checks the format, not how the words were chosen, so five words picked by a person can be weaker than 55 bits. `zxcvbn` is not used.

## 4. Security statement per mode

**Recovery phrase.** The master is 256 random bits. The wallet's secrecy is the secrecy of the 24 words and of the encrypted local store. Exposing the Solana key reveals nothing about the notes, because the Solana key is not an input. The browser seals the master with AES-GCM under a non-extractable `CryptoKey` kept in IndexedDB, so a copy of the database file alone is unreadable; script running in the wallet's own origin can still ask the browser to decrypt it.

**Solflare + password.** The master needs both the Solana wallet's signature and the password. Once the signature is exposed (the Solana key leaks, or a site gets the user to sign the same message), the strength of the wallet is the strength of the password: an attacker pays one Argon2id evaluation (64 MiB, 20 passes, about 0.47 s native on one core) per guess. For a generated six-word password (66 bits) the expected work is 2^65 guesses, estimated 1.7 x 10^19 core-seconds. For a password a person chose, the strength is whatever that choice is worth. Without the signature the password alone yields nothing, because the HKDF input includes all 64 signature bytes. The user must keep both the Solana wallet and the password; there is no phrase.

**Signature only.** The master is a function of the signature alone. Anyone who obtains the signature over the fixed message, from the Solana key or from a single signing request on a page showing that message, can derive every key and read and spend every note of these accounts. The mode exists so existing accounts keep opening; the wallet offers migration to a phrase wallet.

**Watch-only.** The incoming viewing key holds the X-Wing seed, the change-envelope key and the owner keys of the first 64 receiving addresses (the CLI takes `--owners N`). With it a wallet decrypts payments to those addresses and the sender's own change envelopes. It cannot compute a nullifier, so it cannot tell which received notes are spent; the balance shows `spent_status: unknown (watch-only)` and the browser total includes spent notes. It cannot build a spend or a deposit (both wallets refuse; the browser also hides Shield and Send). Whoever holds the key sees all incoming payments to those addresses.

## 5. Scanning, gap limit, watch-only

The scan decrypts every payload addressed to the wallet's viewing keys, then resolves each opening to a spending key to a fixpoint: a note at address `d` extends the address window to `d + 20 + 1`, so a note at a high index is found even if it appears in the history before the note that extends the window. The gap limit is 20 (`GAP_LIMIT`), recorded in the code, in the stored scan state and here. A decrypted opening that no key explains yet is kept in the store (`unresolved`) and retried on the next scan, with the stored high-water mark. The window never exceeds 2^20 addresses.

The incoming viewing key is `"aspisivk1:" || base64url(version(1) || xwing_seed(32) || change_key(32) || u16le n || n owner keys (40 bytes each) || SHA-256(...)[0..4])`. Export is in the CLI (`export-ivk`) and in the browser (Backup and keys, phrase and password modes).

## 6. Privacy fixes

1. **Coin selection.** When more than one note covers a payment, the note is drawn uniformly from the sufficient ones with the operating-system generator (rejection sampling on 64-bit words, no modulo bias). Checked: `coin_selection_is_uniform_and_refuses_only_when_insufficient` (native unit test), the 8-payment CLI matrix, and the browser migration run, which pays with random selection. The scripted browser suite assumes largest-first arithmetic, so its harness passes `coin=largest` (honoured only with the test provider); the shipped default is random.
2. **Deposit payloads.** Every deposit our wallets build carries the same 152-byte change-envelope payload regardless of the note. The CLI fails closed if a payload has another length, and `deposit_payload_length_is_independent_of_the_note` checks three notes. The wallets do not build deposits to another person's address, so there is no third-party deposit length to equalise on the wallet side.
3. **Receipts.** The browser no longer posts a receipt for the scan or balance step (the old body said whether a note was found), and errors in every receipt are reduced to the word `failed`, so amounts such as "Max 563" no longer leave the device. Checked by `test/keys-flow-v2.test.mjs`, `pin9/receipt.test.mjs` and the suite's receipt audit (18 or 19 receipts per suite, 0 forbidden keys; the 40 of pin 15 included the scan and balance receipts that are no longer sent).
4. **Unknown outcome.** Before a payment leaves the device the wallet records the input note. If the answer is "outcome unknown" the record stays, and the next payment is refused ("A previous payment may still be settling") until a scan shows the note spent, or ten minutes pass with the note unspent (estimated lifetime of a relayer submission; not proved). Definite refusals (HTTP 409 and 429) clear it at once. The CLI records the nullifier and output lane and clears it when the nullifier is spent or the lane count advanced; `second_payment_blocked_while_outcome_unknown` and `payment_resumes_after_lane_advance` ran against a relayer that returns 500.
5. **Scan cursor.** Assessed, no change. `getSignaturesForAddress` is called for the Pool address with `until` set to the newest Pool signature of the previous scan and no per-note, per-key or per-address value. It depends on the public history and on when this device last scanned. The scan fetches every Pool transaction either way. `test/keys-flow-v2.test.mjs` asserts that no key or note variable appears in that call.
6. **Withdrawal destination reads. Not done.** The destination account is still read through the wallet's own RPC connection (`getAccountInfo`). Routing it through the relayer needs a read endpoint in `relayer_v2`, which changes the pinned relayer binary; the alternative in `PQZOPEN.md` (use the settled transaction's balances plus bulk reads with decoy accounts) needs the withdrawal flow reordered. Neither is in this release.

## 7. CLI wallet additions

Backup phrase on create with a confirmation quiz, `restore --phrase-file`, `new-address`, `address --index`, `deposit --address`, `export-ivk`, `migrate`, `--ivk-file` (watch-only), `--mode solflare-password --key-file K --wallet-password-file P`. With `--key-file` alone the seed is the Solana secret key's signature and the mode is signature only (no new accounts by default).

## 8. Derivation test vectors

Committed in `v2-browser-wallet/test/keys-vectors.json` and asserted by `keys_v2::tests::committed_vectors_match`: key tree for master `0x42` x 32 (`owner0`, `owner1`, `nk0`, `nk_chg`, `xwing_seed`, `change_key`, `account_master_1`, a 3-owner viewing key), the mnemonics for `0x00`, `0x42` and `0xff` x 32, and the full password-mode chain (signature `0x5a` x 64, wallet key `0x33` x 32, password `legal winner thank year wave`, production Argon2 parameters, Argon2 output and master).

## 9. Tests that ran

Source revision: see `pin16/runs.tsv`. All suites ran on the build host in capped scopes (`MemorySwapMax=0`); swaps 0 in every row. Local LiteSVM RPC server, Agave 4.2.1 runtime, signature verification on, 1,299,999 CU cap, the four pinned V2-PIN-5 programs.

| Test | Result |
| --- | --- |
| `cargo test --release -p v2-browser-wallet --lib` | 51 passed, 2 ignored (the timing test and the vector writer); includes mode round trips, wrong password, viewing key cannot derive a spend, fixpoint scan, committed vectors, issue range, full viewing key, version-1 key decode, outgoing recovery with and without payee candidates, disclosure rejection paths |
| `test/*.mjs` (`node --experimental-default-type=module --test test/`, Node 18) | 24 tests, all pass |
| CLI key suite `test_cli_keys.py` (`cli-keys.json`) | PASS: wrong confirmation word stores nothing; phrase file 0600; fresh deposit addresses; restore from phrase recovers balance and address counter; restored wallet spends; weak password refused; Solflare + password round trip and wrong password sees nothing; signature-only migrates; IVK shows notes and refuses to spend; unknown outcome blocks; resumes after lane advance; **extension:** a phrase-restored wallet recovers all three sent amounts (10, 100, 500) from chain alone, names the payee only with a candidate file and not with a wrong one; a full viewing key reports the spending wallet's exact balance while an incoming key over-reports, shows the same sent amounts and no payee, and cannot spend; a watch-only host issues two addresses, payments to them are found and spent by the spending wallet; a disclosure of one payment verifies on chain, a changed value, another transaction's signature and a wrong pool program are rejected, and an unnamed payee cannot be disclosed |
| CLI 8-payment matrix with crash recovery (`cli-matrix.json`) | PASS, max verify 1,258,415 CU |
| Browser suite, signature mode (`e2e-signature.json`) | PASS, includes fresh-device rescan |
| Browser suite, recovery phrase (`e2e-phrase.json`) | PASS, fresh device restored from the phrase, watch-only profile from an exported viewing key shows 9 notes and refuses to spend; a full-viewing-key profile shows the spending wallet's 2.776 SOL and the 5 sent payments without a payee; a watch-only profile issues two distinct addresses that the sender accepts; the restored device recovers the same 5 sent payments, a named payee is confirmed against the commitment, the exported proof of 400 units verifies in the page and a changed value does not |
| Browser suite, Solflare + password (`e2e-password.json`) | PASS, fresh device re-derives from signature and password |
| Browser migration, signature to phrase (`e2e-migrate.json`) | PASS, 2 private payments, new wallet restored on a fresh profile with 1.926 SOL |
| Argon2 timing in Chromium | table in section 3 |

CU unchanged: no verifier or pool input changed, proof bytes 65,372 in every suite, peak verify CU below the cap in all of them.

## 10. Client-proof impact

The Aeneas-translated client set is the 44 functions of `docs/v2-128/xclient/functions.tsv`. They come from `f5w24_prover.rs`, `f5w24_trace.rs` and `poseidon24.rs` (the three files `pin_check16.sh` compares against `xclient/candidate.sha256`) and from the wallet-witness section that `xclient/overlay.py` cuts out of `local_payment_v2.rs`. **No translated function changes.** The three crate sources are byte-identical to the extraction candidate. `note_format_v2.rs`, `browser_flow_v2.rs`, `received_v2.rs` and `pq_address_v2.rs` are byte-identical to pin 15.

Three pin-15 client files changed in the extension, all host-side: `envelope_v2.rs`, `local_payment_v2.rs`, `browser_payment_v2.rs`. The changes are `encrypt_change_note_24` (now a wrapper over the new `encrypt_change_note_24_with_salt`; same layout and length, the salt is caller-chosen), `HostPrepareHost24` (new field `spent_tag`, new `seal_change` used by `encrypt_withdrawal_change` and `encrypt_transfer_envelopes`), `parse_payment_24` (optional `spent_tag_key` in the request) and the one-line struct initialiser in `browser_payment_v2.rs`. The overlay leaves envelope encryption in the wallet ("encryption stays in the wallet"), and none of these functions is among the 44. One caveat is older than this release: the `local_payment_v2.rs` that the committed extraction was cut from (hash `f58c50f5...` in `xclient/candidate.sha256`) is a different text from the pin-15 file (`1c434751...`), and `overlay.py` does not apply to the pin-15 text (the `let (_, mem_sibs)` anchor is absent). The extraction was therefore not rerun for pin 15 or this candidate, and no check ties the wallet-side witness code to it; that gap is not changed by this release.

Twelve of the 47 files in `pin15/folded-client.sha256` differ: the nine of the first release (`Cargo.toml`, `balance_v2.rs`, `lib.rs`, `v2_wallet_e2e.py`, `web/balance.js`, `web/dupnf.js`, `web/flow-worker.js`, `web/index.html`, `web/page.js`) and the three above. The new file `history_v2.rs` is in the pin-16 list. Both `Cargo.lock` files gain only the four packages of the first release.

Functions whose behaviour changes without a translated body changing, to be restated if the model describes them:

- `balance_v2::flow_balance` (wrapper over the resolver) and the new `flow_balance_tree`, which now also returns outgoing history and, for a full viewing key, marks tagged inputs spent.
- `flow_notes_keyed` and `flow_change_keyed`: change key different from the input key.
- `encrypt_change_note_24` and the host `seal_change`: the 24-byte KDF salt is the spend tag, not random, when the request carries `spent_tag_key`.
- New, with no Lean model: the key tree and resolver (`keys_v2`, `scan_resolve_v2`), the issue range, `spent_tag`, `outgoing_history`, `verify_disclosure`. Statements to add: the resolver returns the key whose owner matches the opening; a note resolved to address `d` or issued address `k` is spendable with `nk_addr(d)` or `nk_addr(ISSUE_BASE + k)`; the tag of two different input commitments differs.

The Lean replay was not rerun: no input of it changed. The xclient `candidate.sha256` lists `Cargo.lock`, so its hash line for that file must be regenerated.

## 11. Pin candidate R10

`docs/v2-128/pin16/` and `docs/v2-128/pin_check16.sh`. This is a candidate, not a replacement for pin 15: `pin_check15.sh` fails on the nine changed files by design. `pin_check16.sh` runs `pin_check5.sh` (must report 38/38), the 35 unchanged pin-15 files, the new folded-client list, the SRI value against the recorded wasm hash, the historical receipts, and the evidence files. Artefact hashes are in `pin16/artifacts.tsv`: the WebAssembly module (2,318,502 bytes, `cfe50420...`; pin 15 was 1,934,949 bytes), its JavaScript glue (`1938483b...`), the CLI wallet (`111fb483...`), its crash-hook variant used by the matrix (`573cfd70...`) and the native `wallet_v2` binary (`caf5fe1a...`), all built with remapped paths and `--locked`. The CLI suites ran against exactly these two CLI binaries. The wasm that ran in the browser suites is the pinned one. In `pin16/runs.tsv` the RSS of a suite is its Python driver; the suites ran inside a 12 GiB cgroup scope.

## 12. Extension: outgoing recovery, disclosure, full viewing key, issued addresses

This section adds four wallet features to both wallets. None changes an instruction, an envelope length, the AIR, the verifier or a circuit relation. `owner = derive_owner_key_24(nk)` and the nullifier derivation are untouched.

### 12.1 Spend tag (what the change envelope carries now)

The change envelope is 152 bytes: a 16-byte header, a 24-byte `salt24`, and a 112-byte AEAD ciphertext whose plaintext is exactly 96 bytes (8 header, 40 owner, 4 value, 4 asset, 40 salt). There is no spare plaintext byte, so an outgoing record (payee and amount) cannot be encrypted into it without making the envelope longer, and a longer envelope is visible to every observer and to the carrier digest. That route is closed.

`salt24` was `getrandom`. It is public, it is an HKDF input and part of the AAD, and no rule requires it to be random, only distinct per envelope. A key-tree wallet now writes

`salt24 = HKDF-Expand(PRK = tag_key, info = "aspis:v2:spent-tag" || input_commitment, 24)`

where `input_commitment` is the 40-byte commitment of the note the payment spends, and `tag_key = HKDF-Expand(PRK_s, "aspis:v2:keytree:v1:spent-tag", 32)` with `PRK_s` the spend-root PRK of section 2. An observer sees 24 bytes that are pseudorandom to anyone without `tag_key`, exactly as before; the envelope length, the carrier length and every on-chain field are unchanged. Two spends have different input commitments (the pool admits a note once), so their tags and the derived AEAD keys differ. A holder of `tag_key` who knows a note's commitment can recompute its tag and recognise which transaction consumed that note. `tag_key` is one way from the spend root and is not derivable from the incoming viewing key. Wallets from before this release, and pre-tree accounts, write random `salt24`; their spends carry no tag and are not recognised by tag.

### 12.2 Outgoing recovery

A restored spending wallet rebuilds its sent history from seed and chain:

1. The scan keeps, for every pool spend, the public request fields (fee, recipient commitment, change commitment, withdrawal amount and destination) and the change envelope's `salt24`.
2. Tags of all notes the wallet recovered are computed; a spend whose `salt24` equals a note's tag identifies the spent note.
3. The change note of that spend is one the wallet decrypts with the change key, which gives the change value. For a transfer, `amount = input_value - change_value - fee`. For a withdrawal, amount and destination are public instruction fields.
4. The recipient salt is `derive_output_salts_24(nk_in, salt_in)` (Faerie Gold D1 fixes it in the circuit). For each candidate payee owner key the wallet recomputes `H(owner, amount, asset, recipient_salt)` and compares it with the recipient commitment; a match confirms that payee.

What this recovers: every payment's amount, fee, time and the note it spent, from seed and chain alone. The payee is recovered when it is among the candidates: the wallet's own addresses, addresses it paid earlier in this install (a local sent log keyed by the spent note), and addresses the user supplies (`--payee-file` in the CLI, "Name payee" in the browser). A payee that is none of these is not recoverable from chain data: the chain holds only its commitment, and the recipient owner key is inside a hiding commitment and a post-quantum encrypted envelope that only the recipient can open. The wallet shows such a payment as "to an address not yet named". Recovery is not complete in that one respect, by construction of the on-chain format.

### 12.3 Disclosure

`cli_wallet_v2 disclose --signature SIG --out-file F` (or `--note-commitment CM --note-signature SIG` for a held note) writes a package. The browser's "Sent payments" list has an "Export proof" button. A package holds `pool_program`, `pool_account`, `domain`, the settlement `signature` and `slot`, the role, and for a note the opening `{owner, value, asset, salt}` and its commitment, plus an optional payee address. It holds no nullifier key, no input note, no change note and no other payment. For a withdrawal it holds only the signature (the amount and destination are public).

`verify-disclosure --package F --rpc URL [--pool PROGRAM]` (browser: "Check a payment proof") fetches the finalized transaction and checks: the transaction succeeded and carries that signature; the opening reproduces the stated commitment; the commitment is the recipient or change commitment of a pool terminal request, or the commitment of a public deposit, in an instruction of the stated pool program addressed to the stated pool account and domain. It prints the payee owner key, value and asset, and whether a supplied payee address has that owner key. No Merkle path is shipped: the pool inserts the commitment of a successful terminal request, so the instruction binding is what ties the opening to the chain, and a path adds only the sibling hashes. The verifier must know the real pool program (pass `--pool`) and compare the printed pool account and domain with the deployment's published values; the package states them, it cannot prove them.

A recipient of a payment can export the same package for the note it received. The sender can disclose only a payee it has recovered (12.2).

### 12.4 Full viewing key

`export-fvk` (browser: "Export full viewing key") writes `aspisfvk1:` followed by base64url of the incoming viewing key fields plus `tag_key`. It cannot spend: it holds no `nk`, no spend root and no master.

It does not compute nullifiers. That was the request, and it is not possible with the frozen circuit: the nullifier of a note is a function of `nk` and the note salt, and `nk` is the spend witness (`owner = derive_owner_key_24(nk)` must hold). Any key that can compute nullifiers for notes it has not yet seen is either `nk` itself or a function from which `nk` follows, so it spends. What a full viewing key does instead: with `tag_key` it recognises which note each tagged payment consumed (12.1), reads the change value, and shows outflows, spent notes and the full balance. The holder of an incoming viewing key alone does not see spends and over-reports the balance (the test shows both). Limits: only spends by wallets of this release (tagged) are recognised; the key does not show payees (12.2 needs `nk`); it shows amounts and fees.

A watch-only wallet opened from a full viewing key marks tagged inputs spent and reports `spent_status = "tracked through spend tags"`.

### 12.5 Watch-only address issuing

The owner key of an address is `derive_owner_key_24(nk_d)`, a hash image, and `nk_d` is a spend secret. A viewing-side holder therefore cannot compute the owner key of an address the spending wallet has not told it about: every `nk_d` it could compute would let it spend. Deriving address data from the viewing side alone needs an owner map with algebraic structure, which is a circuit change. That is not done.

The restructuring that works without a circuit change: the spending wallet pre-computes the owner keys of an issue range, addresses `ISSUE_BASE + k` with `ISSUE_BASE = 65,536`, separate from the deposit counter (`1, 2, ...`), and the viewing key carries them. The incoming and full viewing key format is now version 2: `ver(1) = 2 | flags(1) | xwing_seed | change_key | [tag_key] | n u16 | n deposit-range owners | m u16 | m issue-range owners | SHA-256[0..4]`; version 1 keys still decode. The default export holds 64 issue-range addresses. A watch-only host runs `issue-address` (browser: "New receiving address"), which gives the next unused one with the X-Wing public key from the viewing key; it keeps its own counter and refuses when the table is used up, telling the user to export a fresh viewing key.

The spending wallet always scans the first 64 issue-range owners and extends the window by the gap limit (20) after each match, exactly as for deposit addresses, resolving a payment to `nk_addr(ISSUE_BASE + k)` and tagging it `issue:k` (the note is spendable with that key). A payment to an issued address beyond 64 is found if it follows a chain of matches with gaps of at most 20. Issuing from two hosts with the same viewing key hands out the same addresses (address reuse, not loss of funds).

## 13. Not done

- Nullifier computation by a viewing key (12.4): not possible without a circuit change; spend visibility by tag is what exists. Spends by wallets before this release, and by pre-tree accounts, are not recognised.
- Payee recovery for a payee outside the candidate set (12.2): impossible from chain data.
- A path-based (Merkle) disclosure (12.3): not shipped; the instruction binding is used.
- Disclosing from a full viewing key: needs `nk`, so only the spending wallet or the recipient can disclose.
- Withdrawal destination reads through the relayer (section 6, item 6).
- The Lean model of the key tree and the resolver (section 10).
- A phone measurement of Argon2id.
- Hardware wallet signing for the password mode.
