# Quantum-Safe Notes Pin Record — Draft (`codex/pq-pin-20261207`)

**Status:** GATED CANDIDATE DRAFT — NOTHING DEPLOYED. No devnet transaction was sent and no key directory was read. Every claim below is labelled as what it is (**PROVED IN LEAN**, **EMPIRICAL TEST**, **ARGUED IN A WRITTEN PROOF**, or **OUTSIDE EVERY THEOREM**).

---

## 1. What Changes

This step sits on top of the owner-approved prover pin step (`archive wip/privacy/pin-step`, `b18b390bccd`) and upgrades Aspis's on-chain encrypted note delivery from classical X25519 HPKE (`ASC8` v1) to hybrid post-quantum **X-Wing** recipient notes plus symmetric change notes (`ASC8` v2).

### 1.1 On-Chain Programs

#### Pinned sBPF v0 Builds (`build/programs/build-programs.sh`, `cargo-build-sbf 3.1.13`, `platform-tools v1.52`, `rustc 1.89.0`)

| Program | Status | Old SHA-256 (bytes) | New SHA-256 (bytes) | ELF format / sBPF flags |
|---|---|---|---|---|
| Verifier (`aspis_r1_cost_probe_program.so`) | **UNCHANGED** | `a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61` (`964,880 B`) | `a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61` (`964,880 B`) | `ELF64`, `EM_SBPF` (`0x107`), `e_flags = 0x0` (sBPF v0) |
| **Pool (`aspis_pool.so`, v0)** | **CHANGED** | `093ce4c23662f16e0576ecbab302db63822723139e62ddb7bbceb20fac017cc4` (`399,104 B`) | **`c9d21cc14aa6f46cb35eff99ee9de4276f848d0c6d7d5ff4055051454f9ab126`** (**`398,248 B`**, `−856 B`) | `ELF64`, `EM_SBPF` (`0x107`), `e_flags = 0x0` (sBPF v0) |
| Registry (`aspis_registry.so`) | **UNCHANGED** | `7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab` (`209,280 B`) | `7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab` (`209,280 B`) | `ELF64`, `EM_SBPF` (`0x107`), `e_flags = 0x0` (sBPF v0) |
| Upload (`aspis_upload.so`) | **UNCHANGED** | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` (`25,992 B`) | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` (`25,992 B`) | `ELF64`, `EM_SBPF` (`0x107`), `e_flags = 0x0` (sBPF v0) |

#### Devnet-Deployable sBPF v3 Pool Build (`build/programs/build-programs-devnet.sh`, `Agave v4.4.2`, `cargo-build-sbf 4.5.0`, `platform-tools v1.57`, `rustc 1.95.0-dev`)

| Program | Source Change | Old Devnet v3 SHA-256 (3 Dec, bytes) | New Devnet v3 SHA-256 (bytes) | ELF format / sBPF flags | Path-Independent |
|---|---|---|---|---|---|
| **Pool (`aspis_pool.so`, v3)** | **NONE** (exact unchanged tip source) | `cd081d2dfcf5357beea757c8a7a4f261349042823a7ee4212ec6d9855ff3eb03` (`365,840 B`) | **`daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`** (**`365,736 B`**, `−104 B`) | `ELF64`, `EM_BPF` (`0xf7`), `e_flags = 0x3` (sBPF v3) | **YES** (byte-identical across two distinct build paths) |

- **SIMD-0500 devnet rule:** Solana devnet activated SIMD-0500 (`B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g`, epoch 1224 / slot 528,768,000), which **refuses** new deployments and upgrades of sBPF v0/v1/v2 executables (`Detected sbpf_version required by the executable which are not enabled`). The unchanged Pool source compiled as sBPF v3 (`daae4b10…`, `365,736 B`) is the binary that would be deployed to devnet; existing immutable v0 programs (Verifier, Registry, Upload) remain untouched and continue executing normally via CPI from an sBPF v3 Pool.

### 1.2 Carrier Format: `ASC8` v1 -> `ASC8` v2

The `SPL Noop` instruction immediately preceding the Pool settlement instruction carries the encrypted note ciphertexts and is bound to the 388-byte `ASQ8` v2 statement via its 32-byte `delivery_digest = SHA-256("aspis-delivery-digest-v1" || ciphertexts)`.

- **Old `ASC8` v1 (now rejected by Pool v2 with `0x41532038` `InvalidDeliveryCarrier`):**
  - Fixed length **`496 B`** (`208 B` header + `144 B` recipient slot + `144 B` change slot).
  - Private transfer hashed `carrier[208..496]` (`288 B`). Withdrawal required an all-zero `144 B` recipient slot (checked by a byte loop) and hashed `carrier[352..496]` (`144 B`).
- **New `ASC8` v2 (enforced by `programs/aspis-pool/src/pair_forest.rs:2627`, `check_delivery_carrier_bytes_v1`):**
  - Header **`208 B`**: magic `"ASC8"` (`0..4`), `version = 2` (`4`), `kind` (`5`: `1` = private transfer, `2` = withdrawal), `presence_mask` (`6`), `scheme_id` (`12`; bytes `13..16` reserved zero).
  - Total carrier length checked on chain: **`320..=2,700 B`** (`POOL_V2_DELIVERY_CARRIER_MIN_BYTES = 320`, `POOL_V2_DELIVERY_CARRIER_MAX_BYTES = 2700`).
  - Ciphertext digest range: **`carrier[208..len]`** for both private transfers and withdrawals (the empty 144-byte withdrawal slot and its zero-check loop are removed).
  - **Crypto-agility — Pool does NOT pin the encryption scheme:** The Pool checks only `carrier[12] != 0` (`scheme_id != 0`) and `320 <= len <= 2700`. Any nonzero `scheme_id` byte is accepted by the Pool, allowing future KEM migrations without redeploying the Pool program. Exact scheme enforcement (`scheme_id = 0x02`) and exact canonical lengths (preventing padding spam and length fingerprinting) are enforced off-chain by the wallet and relayer (`crates/aspis-wallet/src/relayer.rs`).
- **Canonical lengths under `scheme_id = 0x02` (X-Wing + symmetric change):**
  - **Private transfer carrier:** **`1,576 B`** = `208 B` header + `1,232 B` recipient X-Wing envelope + `136 B` symmetric change envelope (worst-case SPL rollover+fee wire size `2,794 B`, leaving `1,302 B` spare below the `4,096 B` SIMD-0385 transaction limit; LiteSVM `relayer_stage2` measured `2,596 B` fee=0 / `2,761 B` fee=37).
  - **Withdrawal carrier:** **`344 B`** = `208 B` header + `136 B` symmetric change envelope (`−152 B` vs v1; worst-case SPL rollover+fee wire size `1,595 B`, leaving `2,501 B` spare; LiteSVM `relayer_stage2` measured `1,529 B` fee=0 / `1,562 B` fee=37).
  - **Self-deposit encrypted payload:** **`136 B`** symmetric change envelope (well under the unchanged `512 B` deposit cap; zero deposit-handler change).

### 1.3 Wallet Note Encryption (`crates/aspis-pq-notes`) and Solflare-Signature Key Derivation

Both envelopes reuse the exact v1 `80 B` `ASPN` plaintext (`owner_key`, `value`, `asset_id`, `salt`) and the exact v1 `144 B` `ASNC` public context AAD (`POOL_V1_FORMAT_BINDING`, `pool`, `deployment_domain`, `leaf_index`, `note_commitment`).

- **Recipient note envelope (`ASNE` v2, kind `0x01`, `1,232 B`):**
  - `16 B` header (`"ASNE"`, version `2`, kind `0x01`, KEM ID `0x647A`, KDF ID `0x0001`, AEAD ID `0x0003`, AEAD len `96`, reserved `0x0000` — **no view tag**; scanning always runs full decapsulation + AEAD with no early return).
  - `1,120 B` **X-Wing** KEM ciphertext (`draft-connolly-cfrg-xwing-kem-11`: `1,088 B` FIPS 203 `ML-KEM-768` ciphertext `ct_M` || `32 B` `X25519` ephemeral public key `ct_X`), combined via `SHA3-256(ss_M || ss_X || ct_X || pk_X || label)`.
  - `96 B` RFC 8439 `ChaCha20-Poly1305` ciphertext (`80 B` `ASPN` v1 plaintext + `16 B` Poly1305 tag), keyed via domain-separated `HKDF-SHA256` from the X-Wing shared secret and `ASNC` context.
- **Change / self-deposit note envelope (`ASNE` v2, kind `0x02`, `136 B`):**
  - `16 B` header (`"ASNE"`, version `2`, kind `0x02`, KEM ID `0x0000`, KDF ID `0x0001`, AEAD ID `0x0003`, AEAD len `96`, reserved `0x00`, plus 1-byte `view_tag` at byte `15` for fast owner-only scanning).
  - `24 B` per-note random OS salt (`getrandom`), combined with the wallet's symmetric `ChangeNoteKey` via domain-separated `HKDF-SHA256`.
  - `96 B` RFC 8439 `ChaCha20-Poly1305` ciphertext (`80 B` `ASPN` v1 plaintext + `16 B` tag).
- **Verified key derivation — Solflare signature ONLY (no separate seed anywhere):**
  Every long-term Aspis wallet key (spending/nullifier key, owner key, legacy v1 X25519 viewing secret, v2 X-Wing decapsulation key, and v2 symmetric change-note key) is derived deterministically from the single fixed Solflare Ed25519 `signMessage` signature; there is no separate backup seed or secondary secret anywhere in the browser page or wallet crates:
  1. `signIn` (`demo-solflare-browser/web/keys.js:13`) calls `provider.signMessage(enc(MESSAGE), 'utf8')` -> 64-byte Ed25519 signature.
  2. `hkdf(signature, 'account/N')` (`demo-solflare-browser/web/keys.js:9`, salt `"aspis-wallet-seed-v1"`; Rust mirror: `derive_account_seed_from_solflare_signature` in `crates/aspis-pq-notes/src/kdf.rs:208`) -> 32-byte `account_seed`.
  3. `flow_identity_from_seed` (`demo-solflare-browser/src/browser_flow.rs:25`, called directly by `demo-solflare-browser/web/page.js:62,79`) derives every subkey from that single 32-byte `account_seed`:
     - `notes::identity_key_from_seed(&seed)` -> `nullifier_key`; `aspis_statement::derive_owner_key(&key)` -> `owner_key`;
     - `notes::viewing_secret_from_seed(&seed)` -> legacy v1 `ViewingSecretKeyV1` (`SHA-256("aspis/view-key/v1" || account_seed)`);
     - `derive_pq_wallet_keys_from_account_seed(&AccountSeed::from_bytes(seed), 0)` (`crates/aspis-pq-notes/src/kdf.rs:282`), which calls `derive_xwing_key_from_account_seed` (`kdf.rs:259`, `HKDF-SHA256`, salt `"aspis:pq-notes:v2:account-kdf"`, info `"aspis/pq-xwing-key/v2"`) -> `XWingDecapsulationKey`, and `derive_change_key_from_account_seed` (`kdf.rs:271`, same salt, info `"aspis/pq-change-key/v2"`) -> `ChangeNoteKey`. (The end-to-end Rust helper `derive_pq_wallet_keys_from_solflare_signature` at `kdf.rs:305` mirrors the exact `keys.js` + `flow_identity_from_seed` composition.)
  4. `demo-solflare-browser/web/page.js` does not import the standalone random-seed test helper `flow_identity`; per-note salts, X-Wing ephemeral encapsulation randomness, and STARK proving coins continue to use fresh OS/WebCrypto randomness (`getrandom`).

### 1.4 The 2,011-Character Direct PQ Payment Address (`crates/aspis-pq-notes/src/address.rs`)

- Raw binary payload: **`1,253 B`** = `1 B` version (`0x02`) + `32 B` canonical M31 `owner_key` + `1,216 B` X-Wing public key (`1,184 B` `ML-KEM-768` encapsulation key || `32 B` `X25519` public key) + `4 B` SHA-256 checksum (`SHA-256("aspis:pq-address:checksum:v2" || version || owner_key || xwing_pk)[0..4]`).
- Text encoding: `"aspis1"` (`6` chars) + `2,005` MSB-first 5-bit Base32 characters over the unambiguous Bech32 alphabet (`qpzry9x8gf2tvdw0s3jn54khce6mua7l`) = **`2,011` ASCII alphanumeric characters** (zero punctuation; case-insensitive and whitespace-tolerant decoding; uppercase `ASPIS1...` fits ISO/IEC 18004 QR Alphanumeric Mode in QR v29-L / v34-M).
- Human verification fingerprint: `8` Base32 characters (`XXXX-XXXX`, 40 bits of `SHA-256("aspis:pq-address:fingerprint:v2" || version || owner_key || xwing_pk)`).

---

## 2. Claims Classified by Evidence Type

### 2.1 PROVED IN LEAN (Machine-Checked on Translated Rust `AspisX2`)

- **Scope boundary (plain statement):** The Lean custody and solvency theorems are statements about the **Aeneas translation of the Pool Rust source** (`proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean`, SHA-256 `ed00f0f1f8c2cccbd0568c89a9e5794f6492667173f5a41f8c3b0e49fcad6f49`). The translation is linked to any compiled SBF binary **only by the empirical differential fidelity test** in Section 2.2.
- **Pool custody and solvency headlines re-proved for the new v2 Pool translation** (detailed receipts in `docs/pq-notes/PQ-POOL-RESULT.md`):
  - **Sealed object root of record:** `OFFLOADS/codex-pq-pool-v2-20261207-c` — **`1,017 / 1,017`** `.olean` modules compiled green (`1,005` pure `AspisX2` transitive cone + `12` `contracts.*` Lean 4 `LEAN_PATH` namespace-completion siblings; `0` failed; single-version environment check `VERDICT=SINGLE_ENVIRONMENT_ASPISX2_OK` with `0` stale cross-root edges).
  - **Headlines re-audited (`FundAxiomsV14` ∪ `PoolV2CarrierAudit`):** **`126 / 126`** unique theorems audited (`FundAxiomsV14`: `100`; `PoolV2CarrierAudit`: `39`; `0 sorryAx`, `0 native_decide`, `0` new external axioms relative to published `FundAxiomsV11`, using only Lean's standard axioms plus the existing 76 translated-library axioms).
  - **Custody & solvency statements unchanged:** `0` SPL-token, relayer-fee, or native-SOL custody/solvency headline statements changed (`deposit_layer1_*`, `withdraw_layer1_25`, `layer2_all_kinds41`, `sequence_solvency58`, `withdraw_fee_layer1_30`, `layer2_all_kinds_fee31`, `sequence_solvency_fee58`, `native_*`, and maximal leaves `tx_witness42_*`).
  - **Carrier theorems restated (9 existing modules updated + 2 new modules `AspisV2CarrierFixtures`, `PoolV2CarrierAudit`):** prove that `AspisX2.pair_forest.check_delivery_carrier_bytes_v1` enforces `len ∈ [320, 2700]`, `version = 2`, `scheme_id != 0`, and `hashv("aspis-delivery-digest-v1", carrier[208..]) == expected_digest`; refuses legacy v1 carriers (`carrier[4] = 1`), too-short (`< 320 B`), too-long (`> 2,700 B`), and zero-scheme (`carrier[12] = 0`) carriers before `hashv`; and accepts concrete exported LiteSVM v2 withdrawal (`344 B`) and transfer (`1,576 B`) carriers.
  - **Lane isolation (verified by `tools/pq-pin/check_pool_cone.py`):** **`0`** modules of the prover, privacy, redirect, or completeness lanes appear in the Pool rebuild cone (`1,005` pure / `1,017` staged).

### 2.2 EMPIRICAL TEST (Differential Measurement, NOT a Proof)

- **Pool F2 differential fidelity harness in the tree (`build/proofs/fidelity/pool/run.sh <pool.so>`):**
  Links the unedited Aeneas translation `AspisX2` (`Funs.lean` `ed00f0f1…`, `Types.lean` `ac8a4199…`, linked native `f2run` `cf9fdeea…`) to compiled SBF ELFs executed in LiteSVM across **382 concrete inputs** (`12` CPI boundary units + `315` R3A full + `27` R3A extension + `28` v2 carrier/stage-2 cases) plus **2 planted-fault controls** (`byte` return-data bit flip + `error` `Custom(4243)` on `v2-stage2-transfer-0`):
  - **Against sBPF v0 Pool ELF (`c9d21cc1…`, `398,248 B`):** **`382 / 382` IDENTICAL (`0` disagreements)** + **`2 / 2` planted controls detected** (`DIFFERENT`, exit `1`).
  - **Against devnet-deployable sBPF v3 Pool ELF (`daae4b10…`, `365,736 B`):** **`382 / 382` IDENTICAL (`0` disagreements)** + **`2 / 2` planted controls detected** (`DIFFERENT`, exit `1`).
  - **Not covered by this empirical test:** runtime log strings, compute-unit counts, verifier internal execution (fed as an oracle from the same ELF run), Token/System program internals, native-SOL settlements, chained multi-tx sequences, or universal all-input equivalence.
- **LiteSVM settlement & rejection test (`relayer_stage2`):**
  - **Against v0 Pool ELF (`c9d21cc1…`):** `4 / 4` accepted settlements + `52 / 52` rejections (`4 / 4` `LegacyV1Carrier` `Custom(1095966776)`).
  - **Against v3 Pool ELF (`daae4b10…`):** `4 / 4` accepted settlements (`transfer` 0/37: `2,596`/`2,761 B`, `1,256,713`/`1,268,338 CU`; `withdrawal` 0/37: `1,529`/`1,562 B`, `1,263,328`/`1,275,415 CU` — `1.5–2.5k CU` lower than v0) + `52 / 52` rejections (`4 / 4` `LegacyV1Carrier` `Custom(1095966776)`, all unchanged, all nullifier absent).
- **Local SIMD-0500 validator deploy/upgrade check (`Agave v4.4.2` `solana-test-validator`, devnet feature set):**
  With SIMD-0500 (`B8JJXCy5…`) and SIMD-0433 (`EhisBfVt…`) active and all 30 devnet-inactive features deactivated, preloading the current devnet Pool (`cd081d2d…`, `365,840 B`, upgradeable):
  - Both v0 Pool (`c9d21cc1…`) in-place upgrade and fresh deploy were **REFUSED** with `Detected sbpf_version required by the executable which are not enabled`.
  - Both v3 Pool (`daae4b10…`, `365,736 B`) in-place upgrade and fresh deploy **SUCCEEDED**; `solana program dump` matched `daae4b10…` byte-for-byte (`365,736 B`, authority retained).

### 2.3 ARGUED IN A WRITTEN PROOF, NOT MACHINE-CHECKED

- **Recipient-key anonymity against a quantum attacker (`archive/wip/privacy/pq-anon`, commit `b5040189382`, `PROOF.md`):**
  - Argues `Pay-ANO-CCA` and `Env-ANO-CCA` for the exact Aspis X-Wing recipient note envelope (`1,232 B`, no view tag) in the Quantum Random Oracle Model (QROM) without assuming any hardness for X25519 (the adversary may be given `sk_X0, sk_X1`; `ct_X` is independent of `pk_X`, and implicit rejection is discharged via FIPS 203 `J(z || c)`).
  - **Status:** Written mathematical reduction (with only an abstract algebraic composition check in `lean/pq/`; per owner decision, there is **no** machine-checked Lean proof of the QROM reduction or of `crates/aspis-pq-notes`).
  - **Explicit assumptions of the written argument:** `ML-KEM-768` QROM `wANO-CCA`, `IND-CCA`, decryption failure bound `delta_M`, and weak robustness `delta_WROB` (noting that Maram & Xagawa's published QROM `ANO-CCA` proof targeted Round-3 Kyber rather than verbatim FIPS 203 Algorithms 16–21); QROM/O2H for `SHA3-256`, `SHAKE256`, `SHA-256`, `HKDF-SHA256`, and `Poseidon2`; `ChaCha20-Poly1305` PRF and Poly1305 integrity; 256-bit secret root seed entropy; and honest fresh random note salt.

### 2.4 OUTSIDE EVERY THEOREM

- **Confidentiality of encrypted note ciphertexts:** Rests on the cryptographic security of X-Wing (`ML-KEM-768` + `X25519`), `HKDF-SHA256`, and `ChaCha20-Poly1305` (for recipient notes) and symmetric `ChangeNoteKey` + `HKDF-SHA256` + `ChaCha20-Poly1305` (for change notes and self-deposits). None of the cryptographic primitives in `crates/aspis-pq-notes` are formally verified in Lean.
- **Scope of the machine-checked privacy theorems:** The Lean zero-knowledge privacy theorems (single-payment, many-payment, and browser/Rust page release) prove indistinguishability of the **STARK proof transcript** given the public statement (which includes the 32-byte `delivery_digest`). They do not cover decryption or recipient linkage of the encrypted note ciphertexts carried in `ASC8`.
- **Historical v1 notes on chain:** Notes encrypted under `ASC8` v1 (`144 B` X25519 HPKE) before this step remain permanently readable on chain to a future quantum attacker (harvest-now-decrypt-later).
- **L1, network, and wallet-derivation surfaces:** Solana L1 Ed25519 signatures, public withdrawal amounts and destinations, relayer fees, transaction timing/IP metadata, and compromise of the Solflare `signMessage` signature used by the demo browser page to derive wallet keys all sit outside every theorem.

---

## 3. Notes Created Before This Step (Legacy v1 Compatibility)

**Verified behaviour (code + tests):** Existing notes created before this step **can still be scanned and spent** into new v2 post-quantum outputs, with zero on-chain migration.

1. **Why commitments and nullifiers stay valid:** Note commitments (`Poseidon2(owner_key, value, asset_id, salt)`) and nullifiers (`Poseidon2(nullifier_key, salt)`) are unchanged and already hash-based.
2. **Read-only v1 scanning (`crates/aspis-wallet/src/notes.rs:312`, `scan_note_any`):**
   - `scan_note_any` inspects `payload[4]` (the `ASNE` version byte):
     - Version `1` (`144 B` X25519 HPKE): validates v1 framing and decrypts with `keys.v1_viewing_secret` (`scan_note_v1`).
     - Version `2`, kind `0x01` (`1,232 B` X-Wing): decrypts with `keys.v2_xwing_secret`.
     - Version `2`, kind `0x02` (`136 B` symmetric change): decrypts with `keys.v2_change_key`.
   - The browser balance scanner (`demo-solflare-browser/src/balance.rs:30,101`) supplies all three keys to `scan_note_any`, and `crates/aspis-pool-wallet-v1/src/lib.rs:688` (`scan_note_any_v2`) implements the same three-way dispatch.
3. **Tests verified on this merged candidate:**
   - `crates/aspis-wallet/src/delivery.rs:561` (`v1_note_remains_spendable_into_v2_pq_outputs`): derives legacy v1 keys and v2 PQ keys from the same account seed, seals a `144 B` v1 note, recovers it via `scan_note_any`, verifies `note_matches_spending_key_v1` against the PQ wallet's `nullifier_key`, builds a v2 private transfer spending that v1 note into a `1,232 B` X-Wing recipient note and a `136 B` symmetric change note (`1,576 B` `ASC8` v2 carrier), and verifies both v2 outputs scan cleanly.
   - `crates/aspis-wallet/src/delivery.rs` (`delivery::tests::*`) and `crates/aspis-wallet/src/deposit.rs:183` test mixed v1/v2 scanning; all `89 / 89` `aspis-wallet` tests pass in both default and `release-quick` builds.
4. **Limitation:** Spending a pre-step v1 note creates PQ-protected v2 output notes, but does not erase the historical v1 ciphertext already recorded in older ledger blocks.

---

## 4. Deployment Plan and Cutover Record (plan in 4.1 to 4.5; carried out on devnet on 7 December 2026, see 4.6)

No program is upgraded and no devnet transaction is sent by this job. A future devnet deployment of this step requires the following exact order. The order was rehearsed on a local validator (timings in Section 4.5); the rehearsal found one defect, now fixed (paragraph "Found by the rehearsal" at the end of Section 4.5).

### 4.1 Exact Cutover Order

1. **The owner's word:** Explicit owner sign-off on this pin record (including acceptance of the unaudited `ml-kem 0.3.4` notice in Section 5), the proposed `README.md` privacy sentences, whether to include the camera QR-scan UI (`archive/wip/pq-notes2`) before public cutover, and authorization to execute the devnet cutover window.
2. **Everything prebuilt, then old page and relayer stopped (one coordinated switch begins here):** Before the window opens, the new relayer binary, the new page folder (with its `pkg`) and the new Pool ELF are already built and checked (steps 4 to 6 below list how). In the window, confirm zero in-flight payments on `aspis-devnet-relayer`, back up the live page folder, `demo_server.py`, the `relayer` binary, `relayer.json` and `server.json` (the current 3 December devnet Pool ELF `cd081d2d…`, `365,840 B`, is already archived), then stop `aspis-devnet-demo` and `aspis-devnet-relayer`. Both stay stopped until step 6. The old page must not run between the upgrade and the switch: it would build an old-format payment, the upgraded Pool would refuse it, and the page would show "Try again", which misleads the user into retrying something that can never succeed.
3. **Drain and sweep of devnet funds held under the old Pool program:**
   - **What "drain" means for this Pool:** `aspis-pool` has **no** admin, governance, or upgrade-authority sweep/drain instruction (its only four production instructions in `programs/aspis-pool/src/processor.rs:1293–1349` are `AS8I` initialize, `AS8C` checkpoint, `AS8D` deposit, and `ASQ8` STARK-proven private transfer/withdrawal). The native-SOL vault PDA (`8WEENWDcFpbfgypvTLyfCqLj98mbRm1SuWyZ4gKToQkV` under master `AH5EozTFaNRmLF7FhHkDTr3DX5xDCcjTLYY7rCqRpcNi`) can release lamports **only** against a valid STARK-proven withdrawal (or relayer fee) created by the holder of each unspent note's `nullifier_key`. (The dormant legacy USDC vault under `6NSpssKad…` holds only abandoned test USDC.) Therefore, draining before shutdown means:
     - each controlled test wallet withdraws its own unspent notes through the old page/relayer *before* step (2)'s final relayer stop (or via the old relayer running locally in private maintenance mode), leaving at minimum the vault's `329,600`-lamport rent-exempt minimum, the `8 × 0.001 SOL` genesis provision leaves from `setup_sol`, and any notes held by external/uncontrolled test wallets;
     - optionally sweeping excess working SOL off the relayer's `funding` / `payer` accounts (leaving enough for restart, or re-funding in step (5));
     - intentionally keeping **one small known pre-upgrade v1 test note** (e.g. `0.005–0.01 SOL` on a controlled test wallet) unwithdrawn if executing the legacy-note spend acceptance check in step (7).
   - **What is left if a test wallet's notes are NOT withdrawn:** Per Section 3, note commitments, nullifiers, Merkle roots, and the `1 unit = 0.001 SOL` scale are **100% unchanged** by the v1 -> v2 carrier upgrade. Any unwithdrawn v1 note remains readable via `scan_note_any` and spendable into new v2 PQ outputs after the upgrade.
   - **Is a drain technically required for this upgrade, and why does the rule ask for it?** **Technically no** — unlike the 3 December stage-8 -> pin upgrade (which altered 6-decimal SPL unit scaling by 1,000×), unwithdrawn v1 notes do not break or lose value across this upgrade. The deployment rule still asks for a drain/sweep to (a) minimize blast radius before any in-place upgrade of an upgradeable program holding vault funds, (b) start the post-upgrade vault from a clean, auditable baseline for accounting checks, and (c) close out any pre-upgrade test balances while the old v1 stack is still running.
4. **Upgrade in place by the upgrade authority with the v3 ELF (`daae4b10…`), run from the owner's own machine:**
   - **Where this runs:** The upgrade authority's key is a file on the owner's own machine. It is not on the build host and is never copied there. The write-buffer, upgrade and dump-and-compare commands of this step are therefore run from the owner's machine with the Agave 4.4.2 command-line tool (macOS build, installed in its own folder, separate from any other Solana tool installation). The download digest of that tool was checked against the digest the publisher lists. The ELF built on the build host is copied to the owner's machine and its SHA-256 is checked there before use.
   - Verify local sBPFv3 Pool ELF (`build/programs/build-programs-devnet.sh`): `365,736 B`, `e_flags = 0x3`, SHA-256 `daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`.
   - Write the ELF to a buffer, then upgrade Pool `4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1` in place from that buffer using upgrade authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` (Agave 4.4.2 `solana program write-buffer`, then `solana program upgrade`; or `solana program deploy --program-id 4hxEyo… --upgrade-authority …`, which does both). The fee payer is the same account as the authority (see Section 4.2). There is no separate `program extend` step: the upgrade sizes `ProgramData` from the buffer (`365,840 B` to `365,736 B`).
   - Dump the on-chain program (`solana program dump 4hxEyo… dumped.so`) and confirm byte-for-byte SHA-256 identity (`daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`, `365,736 B`). A mismatch is a rollback trigger (Section 4.3).
   - **The Pool stays upgradeable:** Do **not** pass `--final` or revoke upgrade authority (Owner Decision item 62); verify `Authority: CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` in `solana program show 4hxEyo…`.
   - **Untouched programs:** Verifier (`EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ`), Registry (`9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q`), and Upload (`9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5`) remain immutable v0 programs; zero transactions touch them.
5. **New relayer installed and started (prebuilt before the window):** Build `relayer` from the pinned commit (`cargo +1.94.1 build --release --locked --manifest-path crates/aspis-wallet/Cargo.toml --features release-quick --bin relayer`; this commit includes the request-size fix described in Section 4.5). Install it by replacing the `relayer` binary in the demo's relayer folder, keeping the old binary there as a backup, with the existing native-SOL pool (`AH5Eoz…`) config. Restart `aspis-devnet-relayer` and verify `GET /relay/fees` answers. A fees endpoint that does not answer after restart is a rollback trigger while no new-format payment exists yet (Section 4.3).
6. **New page installed and started (prebuilt before the window):** Build the page with `build/page/build-page.sh` at its fixed build path; the page's WASM hash of record comes from that build, because the hash depends on the build path. (The script sets `RUSTFLAGS='--cfg getrandom_backend="wasm_js" -C panic=unwind -C target-feature=+exception-handling,+bulk-memory -C link-arg=-zstack-size=268435456 …'`, runs `cargo +nightly-2026-09-17 build --release --locked -Z build-std=std,panic_unwind --target wasm32-unknown-unknown --lib` and `wasm-bindgen --target web --out-dir web/pkg`.) Install it by replacing the page folder (with its `pkg`) in the demo service's folder on the build host, keeping the old folder as a backup, then restart `aspis-devnet-demo`. Verify `GET /demo/config.json` and the served WASM SHA-256 against the hash of record. The page's front server (`demo_server.py`) is part of this replacement: its `/relay/` body limit must be 58,259 bytes (Section 4.5).
   - **Steps 2 to 6 are one coordinated switch.** Old page and old relayer stop (step 2), the Pool is upgraded (step 4), the new relayer and the new page start (steps 5 and 6), in one window, with both new services already built. Nobody is sent to the old page in between; the service is simply down. Expected downtime on devnet is in Section 4.5.
7. **Acceptance checks:**
   - **First v2 settlement:** Shield native SOL on a test wallet (verifying `136 B` symmetric deposit envelope), execute a private transfer to a second test wallet's `2,011`-char `aspis1…` PQ address (`1,576 B` `ASC8` v2 carrier), confirm recipient scan sees the note, and execute a public withdrawal (`344 B` `ASC8` v2 carrier); confirm vault lamports equal `329,600 + unspent_units × 10^6` and zero user pubkey leaks in relayer transactions.
   - **Legacy v1 note spend:** On the test wallet holding the pre-upgrade v1 note, scan via the new page (confirming `scan_note_any` recovers the `144 B` v1 note), spend it into v2 PQ recipient + change outputs, verify the old nullifier marker is created and the new v2 outputs scan cleanly.

### 4.2 SOL Cost and Buffer Recovery

**Funds on the day.** The upgrade authority account `CVZJcAv9…` holds about `10.3` test SOL on devnet (topped up from the web faucet on 7 December 2026). That is far more than the roughly `0.945 SOL` the window needs in total (buffer rent about `0.942 SOL` plus about `0.002 SOL` in transaction fees). The buffer's rent (about `0.942 SOL`) and the excess lamports on `ProgramData` are refunded to the **fee payer**. On the day the upgrade authority is also the fee payer, so it pays and is refunded as one account, and its balance after the window is its balance before minus the transaction fees only.

| Cost Component | Devnet (`2,575` lamports/byte, SIMD-0437-3) | Mainnet reference (`6,960` lamports/byte) | Permanent or Recoverable |
|---|---:|---:|---|
| ProgramData size change (`365,840 B` -> `365,736 B`, `−104 B`) | **`0 SOL`** extend rent (`−267,800` lamports rent req. under SIMD-0433 truncation) | **`0 SOL`** extend rent | Permanent (`0` added) |
| Temporary buffer account (`37 B` header + `365,736 B` ELF = `365,773 B`) | ~**`0.9422 SOL`** (`942,195,075` lamports working balance) | ~**`2.5467 SOL`** | **100% recoverable** |
| Write-buffer + create + `Upgrade` tx fees (~`409` txs × `5,000` lamports) | ~**`0.00205 SOL`** (`~2,045,000` lamports) | ~**`0.00205 SOL`** | **Net permanent cost** |
| Pool re-initialization (`setup_sol`) | **`0 SOL`** (existing native-SOL pool `AH5Eoz…` kept in place) | `0 SOL` | N/A |

- **How the buffer's SOL is recovered:** On a successful `solana program deploy`, the BPF Upgradeable Loader's `Upgrade` instruction **automatically closes the temporary buffer account and refunds 100% of its rent SOL** to the spill account, which is the fee payer, in the same transaction. If the upload aborts mid-way before `Upgrade`, run `solana program close <buffer_address> --authority <upgrade_authority>` (or `solana program close --buffers`) to close any orphaned buffer and recover 100% of its lamports.

### 4.3 Rollback (CORRECTED: the earlier text of this section was wrong)

**Correction.** The earlier draft said that upgrading the Pool back to the 3 December program restores the old demo. That is true only while no new-format transaction exists on chain. Once any new-format transaction exists on chain (a new-format deposit, private transfer or withdrawal, all of which carry the new envelope sizes), the OLD page cannot even start: it stops while syncing, with a wrong-envelope-length error, because it reads the whole chain history and rejects the first new-format record. Rolling the Pool back does not remove that record, so it does not fix the old page. After the first new-format payment the only way is forward: fix the new stack, or keep the demo down.

Under SIMD-0500, no sBPF v0 ELF can be deployed or redeployed on devnet, so rollback means the archived 3 December sBPFv3 v1 Pool ELF (`cd081d2dfcf5357beea757c8a7a4f261349042823a7ee4212ec6d9855ff3eb03`, `365,840 B`).

**Triggers and actions**

| When it happens | Action |
|---|---|
| Before the first new-format payment: the dump hash after the upgrade does not match `daae4b10…` | Roll back: stop the services, upgrade `4hxEyo…` back to the archived 3 December ELF, verify the dump SHA-256, put the backed-up relayer binary and page folder back, restart the two services. |
| Before the first new-format payment: the relayer's fees endpoint (`GET /relay/fees`) does not answer after restart | Roll back, as above. |
| The first new-format payment fails (any of: new-format deposit, private transfer, withdrawal, old-note spend) | **Halt and fix forward.** Do not roll back: the old page would not start if the failing attempt already left a new-format transaction on chain, and nobody can tell from the outside whether it did without checking the chain. Keep the demo down, fix the new stack, and redeploy it. |
| Any time after the first new-format transaction exists | No rollback. Fix forward, or keep the demo down. |

**Costs of the rollback that remains possible.** `ProgramData` goes from `365,736 B` back to `365,840 B` in the upgrade itself (the upgrade sizes `ProgramData` from the buffer; no `program extend` step exists, and the command-line tool would refuse an extension of only `104 B`, since it rejects extensions below `10,240 bytes`). The cost is another buffer (about `0.942 SOL`, refunded to the fee payer) and about `0.002 SOL` in transaction fees. Measured locally: 4.4 s (Section 4.5).

**What happens to notes created before a rollback (only possible in the narrow window with no new-format transaction):** none exist by definition of that window. After the first new-format payment, new-format notes stay on chain, their commitments are in the append-only tree and the vault's lamports are unchanged. A new-format-capable page, or an offline scanner (`scan_note_any`), reads them. No funds are lost, but the old demo cannot be restored.

### 4.4 What Breaks for Pages Built Before This Step

- **All new spends fail immediately:** Any pre-step page, wallet, or relayer constructs a `496 B` `ASC8` v1 carrier (`version = 1`), which BOTH the upgraded v2 Pool (`Custom(1095966776)` / `0x41532038` `InvalidDeliveryCarrier`, before verifier CPI) and the upgraded relayer reject cleanly without changing on-chain state or spending funds.
- **Scanning new v2 payments fails on old pages:** Pre-step pages only parse `ASC8` v1 (`496 B`) and `ASNE` v1 (`144 B`) and cannot decode `1,576 B` / `344 B` `ASC8` v2 carriers or decrypt `1,232 B` X-Wing / `136 B` symmetric notes.
- **Address format incompatibility:** Pre-step pages cannot decode `2,011`-character `aspis1…` PQ addresses, and post-step v2 pages require a `2,011`-character `aspis1…` address (carrying an X-Wing public key) to encrypt a private transfer — they cannot send a v2 private payment to a legacy 64-byte X25519-only address.
- **Open browser tabs:** Users with an already-open pre-step tab must reload to obtain the new JS and WASM bundle before transacting or scanning post-step notes.

### 4.5 Rehearsal Timings and the Defect the Rehearsal Found

**Local timings** (measured on a local validator; these are local figures, not devnet figures):

| Step | Local time |
|---|---:|
| `write-buffer` | 3.6 s |
| `upgrade` | 0.5 s |
| rollback (upgrade back to the old program) | 4.4 s |
| new-format deposit | 6.5 s |
| new-format private transfer | 15.8 s |
| new-format withdrawal | 14.8 s |
| spend of an old-format note | 14.6 s |
| relayer build | 66 s |
| page build | 82 s |

**Expected devnet downtime:** about 5 to 8 minutes, with everything prebuilt. The buffer write is about 401 transactions on devnet, and that dominates the window; the upgrade itself is one transaction.

**Found by the rehearsal.** The relayer accepts a payment as one HTTP body whose exact length is fixed by `PublicationRequest::decode` in `crates/aspis-wallet/src/relayer.rs`: `388` request bytes + `56,503` proof bytes + the ciphertexts, which are `1,232 + 136` bytes for a private transfer and `136` bytes for a withdrawal. A new-format transfer body is therefore `58,259` bytes and a withdrawal body `57,027` bytes. Two HTTP size limits still held the old note format's value `57,200`: the content-length check in the relayer's request reader (`crates/aspis-wallet/src/bin/relayer.rs`) and the `/relay/` body limit in the demo's front server (`demo-solflare-browser/devnet/demo_server.py`). Both refused every new-format transfer; the page showed "Relayer unavailable (500)" on a transfer while withdrawals passed. Fixed in commit `316dc485d1f`: the library now exports `MAX_REQUEST_BYTES` (`REQUEST_BYTES + PROOF_BYTES + V2_TRANSFER_CIPHERTEXTS_BYTES`, `58,259`), the relayer binary uses it, the front server uses `58259`, tests pin the lengths and the reader, and `demo-solflare-browser/test/relay-cap-check.py` fails if the front server's number drifts. Details and gate results are in `docs/pq-notes/PQ-CAP-RESULT.md`. A relayer binary or front server built or installed before this commit must not be used for the cutover.

---

### 4.6 Cutover Record: Devnet, 7 December 2026 (DONE)

Sections 4.1 to 4.5 were written as a plan. This section records what was done. The devnet cutover was carried out on 7 December 2026 on the owner's go (21:01 UTC, confirmed again at 21:08 UTC), from candidate `f3d6ef022a8`, after two local rehearsals (section 4.5).

Order and times (UTC):

- demo front server and relayer stopped 21:09:08;
- buffer written by the upgrade authority 21:09:15 to 21:09:21 (buffer `Biga1ZnHij7ApMNRP34RfoRk4nmHNfetm6RKEPWeW7t4`);
- upgrade transaction `MmEstFtXgQYx3tGVuB33xquzJsyXoi4pMDWtdfu9tsX2pQHLdftx6WbznkvzxsHvomyTmAG3hLe67LUcJpN2MtC`, finalized at slot 530,592,749;
- on-chain program dumped and checked: sha256 `daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085`, 365,736 bytes, upgrade authority unchanged (`CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`);
- relayer (sha256 `670d2f93de831cfe7e45ce6c3346d46aa398ab2ec7efaf576c3af231d9139b71`), front server (`a994d589f02a2f2dd5e804f97ea98bda40c60c39e780262f524bc64dc5f33143`) and page (wasm `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`, built by `build/page/build-page.sh` at its fixed path; two clean builds gave the same bytes) switched in;
- services restarted 21:09:57. The public demo was unavailable for about 50 seconds.

Cost: the upgrade authority paid 0.0015572 SOL net, in fees for the buffer writes and the upgrade; the buffer's rent was refunded in the upgrade transaction.

Acceptance, through the Solflare 2.44.2 browser extension with a devnet test wallet on the public page, one step at a time:

- sign-in and a scan that found the wallet's notes from before the upgrade (0.294 SOL);
- a deposit of 0.05 SOL (`26FhXb1hRx6gYpaB55zkPjC4Dw8Dh1eMZZN32bU5gP4ZZkY4nYumctY5EjSjZxL1Bd6QCzLHgrjpaEdGYBbAQGGV`, slot 530,595,103), the first new-format transaction;
- a private payment of 0.01 SOL to a second account of the same wallet, which spent the 0.294 SOL note from before the upgrade into new-format outputs (change 0.281, recipient 0.010); the recipient's scan found 0.010;
- a public withdrawal of 0.005 SOL, received at the destination.

The test wallet's public key appears in neither relayer settlement transaction. The previous relayer, front server and page are kept on the build host.

Independent read-only check by the privacy lead on a public devnet RPC node: the upgrade transaction and the first deposit are finalized without error at the slots given above; the upgrade authority's balance after the upgrade was 10.325756706 SOL.

Not covered: Solflare's mobile app, other wallets, and load. From this point there is no return to the previous page (section 4.3): the chain holds new-format transactions.

State at the time of writing: devnet and the public page run this candidate commit, which is not yet on the public main branch; the pin record on main describes the previous Pool until the notes pin lands.

## 5. New External Dependencies (15 `(crate, version)` Pairs: Maintainers & Audit Status)

All 15 new `(crate, version)` pairs introduced by the PQ notes work (`5` new crates + `10` new versions across `aspis-pq-notes`, `aspis-wallet`, `demo-solflare-browser`, and `aspis-pool-wallet-v1`; `0` copyleft, `0` C/FFI). Maintainer/repository metadata below was verified directly from each pinned crate's `Cargo.toml` in the Cargo registry cache; audit status is explicitly reported without guessing:

| # | Crate | Version | Kind | Licence | Maintainer / Repository | Independent Audit Status |
|---:|---|---:|---|---|---|---|
| 1 | `ml-kem` | `0.3.4` | New (direct) | `Apache-2.0 OR MIT` | RustCrypto (`github.com/RustCrypto/KEMs`) | **NO independent audit published** — `ml-kem-0.3.4/README.md` states verbatim: *"⚠️ Security Warning: The implementation contained in this crate has never been independently audited!"* |
| 2 | `kem` | `0.3.0` | New (direct) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/traits`) | Not checked (trait-only crate) |
| 3 | `module-lattice` | `0.2.4` | New (trans.) | `Apache-2.0 OR MIT` | RustCrypto (`github.com/RustCrypto/KEMs`, companion crate to `ml-kem`) | Not checked (companion to unaudited `ml-kem 0.3.4`) |
| 4 | `shake` | `0.1.0` | New (direct) | `MIT OR Apache-2.0` | RustCrypto Developers (`github.com/RustCrypto/XOFs`) | Not checked |
| 5 | `sponge-cursor` | `0.1.0` | New (trans.) | `MIT OR Apache-2.0` | RustCrypto Developers (`github.com/RustCrypto/utils`) | Not checked |
| 6 | `sha3` | `0.12.0` | New ver. (direct) | `MIT OR Apache-2.0` | RustCrypto Developers (`github.com/RustCrypto/hashes`) | Not checked for `0.12.0` |
| 7 | `keccak` | `0.2.2` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/sponges`) | Not checked for `0.2.2` |
| 8 | `pkcs8` | `0.11.0` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/formats`) | Not checked for `0.11.0` |
| 9 | `spki` | `0.8.1` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/formats`) | Not checked for `0.8.1` |
| 10 | `der` | `0.8.3` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/formats`) | Not checked for `0.8.3` |
| 11 | `const-oid` | `0.10.3` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/formats`) | Not checked for `0.10.3` |
| 12 | `curve25519-dalek` | `5.1.0` | New ver. (trans.) | `BSD-3-Clause` | dalek-cryptography / Isis Lovecruft & Henry de Valence (`github.com/dalek-cryptography/curve25519-dalek`) | Not checked for `5.1.0` |
| 13 | `ctutils` | `0.4.9` | New ver. (trans.) | `Apache-2.0 OR MIT` | RustCrypto Developers (`github.com/RustCrypto/utils`) | Not checked for `0.4.9` |
| 14 | `smallvec` | `1.16.6` | New ver. (dev) | `MIT OR Apache-2.0` | The Servo Project Developers (`github.com/smallvec/smallvec`) | Not checked (dev-dependency only) |
| 15 | `solana-define-syscall` | `5.4.0` | New ver. (dev) | `Apache-2.0` | Anza Maintainers (`github.com/anza-xyz/solana-sdk`) | Not checked (dev-dependency only) |
