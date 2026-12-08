# PQ Notes Step 1 Result & Step 2 Change Plan (`gm-pq1`)

> Note added 8 December 2026. This is a dated record of work done on 7 December 2026, when the prover had two builds. The release of 8 December 2026 retires the default build (`client-default`) and keeps the build the page uses (`client-quick`). Mentions of the default build below describe what was run at the time; its translation and the proofs compiled against it are kept in the archive and are not part of this release.

**Status:** STEP 1 GREEN (19/19 release tests pass, 0 warnings in `aspis-pq-notes`, 0 edits to existing crates); STEP 2 written (not applied).  
**Branch / Base:** `codex/pq-notes1-20261206` from `c77a28fef74` (frozen pin `141b8f6681f` + design note). Pushed only to `archive wip/pq-notes1`.

## 1. What Was Built (`crates/aspis-pq-notes`)

Standalone `#![forbid(unsafe_code)]` crate (`crates/aspis-pq-notes/`, own `[workspace]`, zero changes to root `Cargo.toml` or existing crates):

- **`src/xwing.rs`** — X-Wing hybrid KEM (`X25519` + `ML-KEM-768`) per **`draft-connolly-cfrg-xwing-kem-11`** (23 September 2026; `-12` does not exist on IETF datatracker as of 6 December 2026). Uses audited RustCrypto/dalek crates only (zero hand-written lattice arithmetic). Enforces FIPS 203 §7.2 encapsulation key modulus validation (`EncapsulationKey768::new`), caches the expanded decapsulation key in memory per §5.5.1 (only the 32-byte packed seed is serializable), and zeroizes all secret material on drop.
- **`src/envelope.rs`** — Two fixed-size v2 envelopes reusing the exact v1 80-byte `ASPN` plaintext and 144-byte `ASNC` public context (`POOL_V1_FORMAT_BINDING`, `pool`, `deployment_domain`, `leaf_index`, `note_commitment`):
  - **Recipient X-Wing envelope (`1,232 B`):** `0..4` `"ASNE"`, `4` version=`2`, `5` kind=`0x01`, `6..8` KEM=`0x647a` (X-Wing draft-11 §7), `8..10` KDF=`0x0001` (HKDF-SHA256), `10..12` AEAD=`0x0003` (ChaCha20-Poly1305), `12..14` ct_len=`96`, `14` reserved=`0x00`, `15` `view_tag` (1 B derived via HKDF from the full X-Wing `ss` + context — never from X25519 alone), `16..1136` X-Wing ciphertext (`1,120 B`), `1136..1232` ChaCha20-Poly1305 ciphertext (`80 B` + `16 B` tag). KDF salt = `SHA-256("aspis:pq-notes:v2:recipient-kdf-salt" || header[0..15] || ASNC_144 || kem_ct_1120)`; AAD = `header[0..16] || ASNC_144`.
  - **Symmetric change-note envelope (`136 B`):** `0..4` `"ASNE"`, `4` version=`2`, `5` kind=`0x02`, `6..8` KEM=`0x0000`, `8..10` KDF=`0x0001`, `10..12` AEAD=`0x0003`, `12..14` ct_len=`96`, `14` reserved=`0x00`, `15` `view_tag`, `16..40` random 24-byte OS salt, `40..136` ChaCha20-Poly1305 ciphertext (`80 B` + `16 B` tag). KDF salt = `SHA-256("aspis:pq-notes:v2:change-kdf-salt" || header[0..15] || ASNC_144 || salt_24)`; AAD = `header[0..16] || salt_24 || ASNC_144`.
- **`src/kdf.rs`** — Solflare-signature derivation (Owner Decision 3): reproduces `keys.js` (`HKDF-SHA256(salt="aspis-wallet-seed-v1", ikm=sig_64, info="account/{N}")`) and legacy v1 keys (`identity_key`, `owner_key`, `v1_viewing_secret`, `solana/{N}`) verbatim, then derives `xwing_seed` and `change_key` from `account_seed` with `HKDF-SHA256(salt="aspis:pq-notes:v2:account-kdf", info="aspis/pq-xwing-key/v2" | "aspis/pq-change-key/v2")`. Spend keys (`nullifier_key`, `owner_key`) and v1 viewing keys are byte-for-byte unchanged.
- **`src/address.rs`** — Direct PQ payment address (Owner Decision 2): `version(1 B = 0x02) || owner_key(32 B) || xwing_pk(1,216 B) || sha256_checksum(4 B)` = `1,253 B`, encoded as `"aspis1"` + 5-bit Base32 over the unambiguous Bech32 alphabet (`qpzry9x8gf2tvdw0s3jn54khce6mua7l`) = **`2,011` ASCII alphanumeric characters** (zero punctuation, survives mobile double-tap copy-paste, iOS auto-capitalization, and chat/SMS line wrapping). Uppercase `ASPIS1...` fits **QR Version 29-L** (133×133, max 2,132) or **QR Version 34-M** (153×153, max 2,119) in QR Alphanumeric Mode (well under QR v40-L's 4,296 cap). Includes an **8-character human fingerprint** (`40` bits of domain-separated SHA-256 in the same unambiguous alphabet, displayed as `XXXX-XXXX`).

## 2. Pinned Versions

Toolchain: `rustc 1.93.0` (`254b59607`), `cargo 1.93.0` (Apple Silicon Mac).  
Pinned runtime crates in `crates/aspis-pq-notes/Cargo.toml`: `ml-kem = "=0.3.4"` (features `["zeroize"]`), `x25519-dalek = "=3.0.0"` (`["precomputed-tables", "static_secrets", "zeroize"]`), `chacha20poly1305 = "=0.11.0"` (`["alloc", "zeroize"]`), `hkdf = "=0.13.0"`, `sha2 = "=0.11.0"`, `sha3 = "=0.12.0"`, `shake = "=0.1.0"`, `kem = "=0.3.0"`, `subtle = "=2.6.1"`, `zeroize = "=1.8.1"`, `getrandom = "=0.4.3"`, plus path deps `aspis-core` and `aspis-statement`.  
Test-only `[dev-dependencies]` (exact SIMD-0385 pins matching `aspis-wallet`): `solana-address = "=2.6.1"`, `solana-hash = "=4.4.0"`, `solana-instruction = "=3.4.0"`, `solana-message = "=4.2.4"`, `solana-signature = "=3.4.1"`, `solana-transaction = "=4.1.5"`, `wincode = "=0.5.0"`.

## 3. Sizes, Timings, and Measured Settlement Wire Budget (vs. 4,096 B Limit)

| Item / Settlement Case | Size | Notes / Headroom |
|---|---:|---|
| X-Wing secret seed / public key / ciphertext | `32` / `1,216` / `1,120 B` | `draft-connolly-cfrg-xwing-kem-11` §5.1 |
| Recipient X-Wing note envelope | `1,232 B` | `16 B` hdr + `1,120 B` KEM ct + `96 B` AEAD (`73.1 µs` enc, `67.9 µs` scan miss) |
| Symmetric change-note envelope | `136 B` | `16 B` hdr + `24 B` salt + `96 B` AEAD (`0.37 µs` scan miss; fits 512 B deposit cap) |
| Direct PQ address (raw / text / fingerprint) | `1,253 B` / `2,011 chars` / `8 chars` | `aspis1...` (`ASPIS1...` QR v29-L / v34-M alphanumeric) |
| Baseline v1 Transfer (same-page 20k / rollover 21k, fee) | `1,681 B` / `1,714 B` | `496 B` carrier; `+2,415` / `+2,382 B` spare (measured) |
| Baseline v1 Withdrawal (same-page 21k / rollover 22k, fee) | `1,714 B` / `1,747 B` | `496 B` carrier; `+2,382` / `+2,349 B` spare (measured) |
| **v2 PQ Transfer (same-page 20k / rollover 21k, fee)** | **`2,761 B` / `2,794 B`** | **`1,576 B` `ASC8` v2 carrier; `+1,335` / `+1,302 B` spare below 4,096 B (measured)** |
| **v2 PQ Withdrawal (same-page 21k / rollover 22k, fee)** | **`1,562 B` / `1,595 B`** | **`344 B` `ASC8` v2 carrier; `+2,534` / `+2,501 B` spare below 4,096 B (measured)** |

## 4. Test Results

Command: `cargo test --release --manifest-path crates/aspis-pq-notes/Cargo.toml -p aspis-pq-notes` — **exit 0, 19 passed (15 unit + 4 integration), 0 failed, 0 ignored, 0 warnings in `aspis-pq-notes`, wall 0.35 s**:
- All 3 official `draft-connolly-cfrg-xwing-kem-11` Appendix C test vectors match bit-for-bit (`pk`, `ct`, `ss`, decap).
- Non-canonical ML-KEM-768 public keys (coefficient `>= 3329`, FIPS 203 §7.2) are rejected.
- End-to-end Solflare payment + change round trips, wrong key rejection, commitment-mismatch fail-closed pre-check, tampered `view_tag`/ML-KEM ct/X25519 ct/AEAD ct/tag/public context (`leaf_index`, `pool`) rejection, and malformed framing rejection.
- View-tag false positives: 2,048 unrelated trials each for recipient and change envelopes confirm ~1/256 false positives occur and 100% are rejected by AEAD (zero false recoveries).
- Determinism (`from_seed`, `*_with_seed`, `*_with_salt`, KDF) and freshness (randomized encap/change salt).
- Legacy Solflare key invariance (`account/0`, `solana/0`, `identity_key`, `owner_key`, `v1_viewing_secret` unchanged and distinct from `xwing_seed` and `change_key`).
- Mobile address round trips (uppercase QR, iOS auto-cap, wrapped `\r\n`, whitespace, 1-char tamper/truncation, fingerprint uniqueness).
- Real SIMD-0385 `v1::Message` + `wincode` settlement transaction wire measurements for all 8 v1/v2 cases above.

## 5. STEP 2 — Exact Change List (Written, Not Applied)

### 5.1 Statement & Pool Program (On-Chain — New Pool Version)
- **`crates/aspis-statement/src/pool_v1/delivery_digest.rs:10-31,44-54`**:
  - Retain v1 constants (`POOL_V1_DELIVERY_CARRIER_BYTES = 496`, `VERSION = 1`) for reference/read-only decoding, and add v2 range constants: `POOL_V2_DELIVERY_CARRIER_VERSION = 2`, `POOL_V2_DELIVERY_CARRIER_HEADER_BYTES = 208`, `POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET = 12` *(note: byte 6 is already `presence_mask` `0b11`/`0b10` in `tx_v1_ciphertext_carrier_v2.rs:297`, whereas bytes `12..16` are reserved zero)*, `POOL_V2_DELIVERY_CARRIER_MIN_BYTES = 320` (withdrawal with symmetric change >= 112 B), `POOL_V2_DELIVERY_CARRIER_MAX_BYTES = 2700` (fits well inside 4,096 B tx and caps `sol_sha256` at <= 2,700 CU), and `POOL_V2_DELIVERY_RANGE_START = 208` (both transfer and withdrawal hash `carrier[208..len]`, eliminating the empty 144 B withdrawal slot).
  - Update unit tests at lines `44-54` to cover v2 bounded ranges.
- **`programs/aspis-pool/src/pair_forest.rs:2625-2699`** (`check_delivery_carrier_bytes_v1` -> new Pool version check):
  - Lines `2631-2636`: import v2 constants.
  - Lines `2661-2673`: replace fixed `len != 496` and `carrier[4] != 1` with `carrier[4] == 2` and `len >= POOL_V2_DELIVERY_CARRIER_MIN_BYTES && len <= POOL_V2_DELIVERY_CARRIER_MAX_BYTES` (or accept v1 strictly at `len == 496` if dual-accept during transition — see Open Question 5). Check `carrier[5] == kind` (`1` transfer / `2` withdrawal) and non-zero `carrier[12]` (`scheme_id`).
  - Lines `2674-2694`: for `version == 2`, both transfer and withdrawal use `start = 208` (`&carrier[208..]`), removing the withdrawal's 144-byte zero-check loop (`lines 2679-2693`) — saves ~1,000 CU on withdrawal and eliminates the Aeneas loop helper `check_delivery_carrier_bytes_v1_loop`.
  - **`programs/aspis-pool/src/pair_forest.rs:5657-5855`**: update unit tests (`test_carrier_payload`, `delivery_carrier_digest_binding_for_both_transitions`) for v2 lengths (`1,576 B` transfer, `344 B` withdrawal), out-of-range rejection (`< 320`, `> 2700`), and digest mismatch.

### 5.2 Wallet & Relayer Crates
- **`crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs:28-52,69-108,249-360,404-410`**:
  - Add v2 variable-length carrier encoding/decoding (`version = 2`, `presence_mask` at byte `6`, `scheme_id = 0x02` at byte `12`, `bytes[13..16] == [0; 3]`, transfer payload = `recipient_1232 || change_136` at `208..1576`, withdrawal payload = `change_136` at `208..344`), keeping v1 (`496 B`) decode read-only for historical scanning.
- **`crates/aspis-wallet/src/delivery.rs:26-78,128-184`**:
  - Generalize `SealedDelivery` from fixed `[u8; 144]` to scheme-typed v2 payloads (`recipient: Option<[u8; 1232]>`, `change: [u8; 136]`) backed by `aspis-pq-notes`; `delivery_digest` hashes `recipient || change` (transfer) or `change` (withdrawal); `encrypt_outputs` encrypts recipient with `encrypt_recipient_note` and change with `encrypt_change_note`.
- **`crates/aspis-wallet/src/relayer.rs:70-144`**:
  - Enforce exact canonical payload lengths for active `scheme_id = 0x02` (`1,232 + 136 = 1,368 B` for transfer, `136 B` for withdrawal) so relayers reject arbitrarily padded spam within the Pool's `320..=2700 B` window and prevent length fingerprinting.
- **`crates/aspis-wallet/src/deposit.rs:5,57`** & **`crates/aspis-wallet/src/notes.rs:2,185-198`**:
  - Self-deposits encrypt with `encrypt_change_note` (`136 B`, well under `POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES = 512`, zero deposit-program change); add `aspis-pq-notes` re-exports in `crates/aspis-wallet/src/lib.rs:10-29`.
- **`crates/aspis-pool-wallet-v1/src/scan_state.rs:28,791`**, **`lane_forest_rpc_v2.rs:50,705-975`**, **`lane_forest_durable_v2.rs:42,1461`**:
  - Dispatch on `ASC8` version & `ASNE` envelope version/kind: v1 (`ASNE` v1, `144 B`) -> legacy `scan_note_v1` (read-only); v2 recipient (`ASNE` v2 kind `0x01`, `1,232 B`) -> `scan_recipient_note`; v2 change (`ASNE` v2 kind `0x02`, `136 B`) -> `scan_change_note`.
- **Browser wallet (`demo-solflare-browser/src/browser_flow.rs:21-28`, `web/keys.js`)**:
  - `keys.js` needs **zero change** (`account/N` 32-byte seed handoff is preserved); `flow_identity_from_seed` calls `derive_pq_wallet_keys_from_account_seed` to return the v2 `aspis1...` address and 8-char fingerprint alongside legacy v1 read-only scan keys.

### 5.3 Lean Modules Touched & What Must Be Re-Proved
- **Completely untouched (zero re-extraction, zero re-proof):**
  - Verifier (`programs/aspis-verifier/`, `evidence/relayer-20261127/emissions/verifier/src/AspisX1/*`), STARK proof (`55,815 B`), `ASQ8` v2 statement (`388 B`, `delivery_digest` remains 32 B at offset 356), `ProverAspis` client emissions (`client-default`, `client-quick`), and all soundness & privacy theorem families (`PaymentRelationV1`, `V7AcceptedSpendRelationCapstone`, `CoreHiding`, `MaskingHiding`, `TheftResistance`).
- **Touched Pool emission & re-proof obligations:**
  - **`evidence/relayer-20261127/emissions/pool/src/AspisX2/Funs.lean`** (re-extracted via Aeneas on the build host in a capped scope):
    - Lines `464-533`: `POOL_V1_DELIVERY_CARRIER_*` constants replaced/extended with v2 range constants.
    - Lines `28399-28429`: `pair_forest.check_delivery_carrier_bytes_v1_loop` & `.body` (removed if v1 zero-check loop is dropped in Pool v2, or retained only under v1 branch).
    - Lines `28430-28656`: `pair_forest.check_delivery_carrier_bytes_v1` (body changes to version-2 bounded range check and `&carrier[208..]`).
    - Lines `28657-28728`: `pair_forest.require_delivery_carrier_v1` (same signature/body calling the updated check).
    - Lines `28729-28765`, `29172-29275`, `31819+`: `prepare_terminal_marker_v1`, `process_pair_forest_terminal_with_host_v1`, `processor.process_instruction` (call chain unchanged; line numbers/hashes shift in the new `AspisX2` emission).
  - **What has to be re-proved / re-carried:**
    1. Re-extract `AspisX2/{TypesExternal,Types,FunsExternal,Funs}.lean` on the build host and verify zero new `FunsExternal` axioms and `#print axioms`.
    2. Re-carry the Funds/Pool proof (`STAGE4-CARRIES.md` Funds/Pool row): show the updated `check_delivery_carrier_bytes` still runs strictly before any nullifier-marker creation, CPI, or account mutation (`pair_forest.rs:2761`), cannot panic for any `sysvar_data` slice, and passes the `delivery_digest` binding check identically; `AtomicSettlementV1`, `PreparedSettlementV1`, `PreparedVerifiedSettlementV1`, and `V7EightLaneCustodySettlement` remain structurally unchanged once `prepare_terminal_marker_v1` is re-carried against the new `AspisX2` emission.
    3. Re-run the Pool F2 fidelity suite (emitted Lean `AspisX2` vs rebuilt Pool SBF ELF vs host Rust) with updated v2 carrier fixtures.

## 6. Open Questions for the Owner (Plain Words)

1. **Keep or drop the 1-byte view tag?** We put a 1-byte `view_tag` inside the existing 16-byte header (0 extra wire bytes), derived from the **full** X-Wing shared secret (never from X25519 alone, so a quantum attacker learns nothing from it). On change notes it cuts scan time in half (`0.37 µs`). On recipient notes, because computing the full X-Wing secret already runs decapsulation (`67.9 µs`), it only skips ChaCha20-Poly1305 decryption (~1% savings). Keep it (0 wire cost, faster change scans) or zero that byte out on recipient notes as `PQ-NOTES-DESIGN.md` §7 suggested?
2. **Phone QR & copy-paste test:** The direct payment address (`aspis1...`, containing both `owner_key` and the X-Wing public key) is **2,011 characters** (`ASPIS1...` fits QR v29-L / v34-M). Before freezing the format, do you want us to print a test QR on a real iPhone/Android screen and test copy-paste in WhatsApp/Telegram/Solflare to confirm scanning feels fast enough? (Omitting `owner_key` only saves 51 chars — 1,960 vs 2,011 — and would force sharing two strings.)
3. **`ASC8` v2 header byte for `scheme_id`:** `PQ-NOTES-DESIGN.md` §9 suggested byte 6 for `scheme_id`, but byte 6 is already used as `presence_mask` (`0b11`/`0b10`) in the live carrier code (`tx_v1_ciphertext_carrier_v2.rs:297`), while bytes `12..16` are free zero-reserved bytes. Confirm putting `scheme_id` at byte `12` (keeping `presence_mask` at byte `6`).
4. **New Pool v2 transition rule:** Should the new Pool v2 accept **only** `ASC8` v2 (`320..=2700 B`, simpler Lean proof with no v1 zero-check loop), or accept both v1 (`496 B`) and v2 during a grace period? (Remember: old v1 notes are already spendable into v2 outputs with zero migration because commitments are unchanged.)
5. **Public security claims (Lead's checks 1 & 5):** (a) Per Lead's check 1, Bao & Pan (ePrint 2026/396) only prove X-Wing anonymity classically when *both* components are anonymous; until we verify or prove the hybrid post-quantum anonymity statement for our exact construction, public docs should state recipient key privacy against a quantum attacker as a reasoned assumption rather than a published theorem. (b) Per Decision 3, we kept Solflare `signMessage` derivation; wallets must warn users that anyone who obtains that signature has all Aspis keys and that only deterministic RFC 8032 signers are safe.
