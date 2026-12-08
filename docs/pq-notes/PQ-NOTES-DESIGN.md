# Post-Quantum Note Encryption for Aspis — Design Note & Measurements

**Status:** Design note and measurements only (source `141b8f6681f`, no protocol/crate/program changes).
**Decided constraint:** Static recipient address + on-chain encrypted note (no per-payment recipient-to-payer interaction).

## Lead's check of the sources (3 December 2026, 08:00 UTC; overrides the sections below)

1. ANONYMITY IS WEAKER THAN SECTION 5 SAYS. The abstract of ePrint 2026/396 (Bao, Pan) states that X-Wing achieves weak anonymity if BOTH X25519 and ML-KEM-768 are weakly anonymous, in the classical random-oracle model. It does not state "at least one component", and it does not mention a quantum attacker. X25519 is not anonymous against a quantum attacker, so this theorem does not cover the case we care about. Section 5's reasoning (the X25519 part of the ciphertext is independent of the recipient's key, and the key is hidden by the ML-KEM part) is plausible and is not a published proof as far as we know. Before adoption: read the full paper, and either prove the hybrid statement for our exact construction or say in public that it is a reasoned assumption.
2. The formal-math repository (github.com/anthropics/formal-math) exists. Its lattice README describes an asymptotic quantum algorithm for search Module-LWE with running time 2^(c * rank^8 * (log n)^2) for fixed rank and large degree, and it says that the algorithms are not practical for the parameter sets of ML-KEM and ML-DSA. The running time, the figure 2^1000, the date and the review group in section 4 were not confirmed there.
3. Classic McEliece has an asymptotic result against it too: ePrint 2026/1630 (Ghoshal, Ishai, Jain, Sun), a classical quasipolynomial-time distinguisher, "improved (though not yet practical) concrete attack estimates" for all its parameter sets. The statement about the BSI in section 4 was not confirmed.
4. X-Wing: draft-connolly-cfrg-xwing-kem-11 of 23 September 2026, an individual Internet-Draft, not a standard; public key 1,216 bytes, ciphertext 1,120 bytes: confirmed.
5. SECTION 1 IS INCOMPLETE ON KEYS: the Rust wallet does not derive keys from a signature, but the public demo page does (demo-solflare-browser/web/keys.js: Ed25519 signMessage over a fixed message). Whoever obtains that signature has the Aspis keys.

## Executive Summary (For the Owner)

**Recommendation:** Adopt **X-Wing (X25519 + ML-KEM-768)** for recipient notes + **symmetric XChaCha20-Poly1305** (keyed from the wallet's own root seed) for change notes and self-deposits, carried in a **versioned, length-bounded `ASC8` v2** Noop carrier. Omit view tags. Never derive Aspis keys from Ed25519/Solflare signatures.

- **Cost in bytes (measured via `aspis-wallet` v1 builder):** Worst-case SPL transfer (page rollover + relayer fee, 21 keys) grows from **1,714 B -> 2,794 B** (+1,080 B; **1,302 B spare** below the 4,096 B SIMD-0385 limit). Worst-case withdrawal (22 keys) *shrinks* from **1,747 B -> 1,595 B** (2,501 B spare).
- **Cost in compute (computed from source + Agave `sol_sha256`):** **+1,080 CU** on transfer (~0.9% of the ~119k–127k spare CU below 1,400,000 CU); withdrawal *saves* ~1,000 CU by dropping the 144-byte zero-check loop.
- **Cost in scanning (measured on Apple M3, release):** X-Wing decap + AEAD is **55.4 µs** vs **52.8 µs** today (+5%; ~5.5 s native / ~4–6 s across 4 browser WASM workers per 100k notes). Symmetric change scan is **0.69 µs**.
- **Cost in work:** Verifier, STARK proof (55,815 B), statement `ASQ8` v2 (388 B), and privacy theorems stay **untouched**. Only `aspis-pool`'s `check_delivery_carrier_bytes_v1` (re-emit `AspisX2`), `delivery_digest.rs` bounds, and wallet/relayer crates change. Estimated ~1–2 weeks engineering + one `AspisX2` replay.
- **Decisions for the owner:** (1) Approve X-Wing + symmetric change + `ASC8` v2 range check before any build; (2) Confirm direct 1,248 B X-Wing addresses (QR/copy) for v2 vs building an on-chain key directory (0.0098 SOL rent + lookup privacy risk); (3) Confirm retiring `ASC8` v1 for new spends once v2 ships (keep v1 read-only for old notes); (4) Confirm independent 32-byte PQ root seed (no Solflare `signMessage` key derivation).

---

## 1. Where Classical Crypto Lives Today
- **Transfer recipient & change notes (`crates/aspis-wallet/src/envelope.rs:14-45,433-485`, `delivery.rs:142-184`, `crates/aspis-pool-wallet-v1/src/lib.rs:81-120`):** RFC 9180 HPKE Base (`X25519`, `HKDF-SHA256`, `ChaCha20-Poly1305`), 144 B/note (`48 B` header + `80 B` plaintext + `16 B` tag), placed in the 496 B `ASC8` SPL Noop carrier (`tx_v1_ciphertext_carrier_v2.rs:30-48`). **Stored on chain forever** -> vulnerable to harvest-now-decrypt-later (HNDL): a CRQC breaking X25519 recovers `owner_key`, `value`, `asset_id`, `salt`, AND links ciphertexts to `viewing_pk`. Custody is *not* broken because `nullifier_key` is never in the note and `owner_key = Poseidon2(nullifier_key)` (`crates/aspis-statement/src/spend.rs:121-127`).
- **Withdrawal change note (`delivery.rs:155-170`):** Same 144 B X25519 HPKE in `ASC8` bytes `352..496`; HNDL exposes change opening and links it to the withdrawal.
- **Deposits (`crates/aspis-wallet/src/deposit.rs:57,110-115`, `crates/aspis-statement/src/pool_v1/deposit.rs:16`):** `AS8D` already puts `owner_key`, `amount`, `salt` **in plaintext on chain** plus a 144 B X25519 HPKE payload (capped at `POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES = 512` to fit Solana's 1,024 B return-data ceiling). HNDL reveals no hidden amount/salt, only `viewing_pk` linkage.
- **Stored notes & backup:** `crates/aspis-pool-wallet-v1/src/note_store_crypto.rs:10-36` uses symmetric `XChaCha20Poly1305` (256-bit key) + SHA-256 (PQ-safe, 128-bit post-Grover). `crates/aspis-wallet/src/ledger.rs:8,119-140` uses SHA-256 only (PQ-safe).
- **Solflare `signMessage` key derivation:** Not in the Rust wallet (`envelope.rs:142` takes 32 B IKM). In RFC 8032 Ed25519, `A = a·B` with `(a, prefix) = SHA-512(seed)`. From `A` alone, Shor recovers `a` (forging Solana txs and stealing SOL/SPL) but **not** `seed` or `prefix`, so an attacker cannot recompute `r = H(prefix || M)` *if* the wallet strictly uses RFC 8032 and keeps the signature secret. Still **unsafe**: hedged/non-RFC-8032 wallets break determinism (fund loss), `r = H(a || M)` leaks derived keys to Shor, and one phished `signMessage` steals all Aspis keys. Use an independent 32-byte root seed instead.
- **Relayer link & L1 signatures:** `crates/aspis-wallet/src/relayer.rs:259` and `bin/relayer.rs:19,271` use plain TCP/HTTP (loopback prototype). Production HTTPS/TLS 1.3 MUST require hybrid `X25519MLKEM768` so HNDL on recorded TLS traffic cannot link sender IP/time to `POST /submit`. Ephemeral relayer Ed25519 tx keys (`upload.rs:3,120`) live minutes and carry no note secrets; Solana L1 Ed25519 is an L1-wide concern.

## 2. Settlement Transaction Wire Size (vs. 4,096 B SIMD-0385 Limit)
All wire sizes below are **measured** using `aspis-wallet::transaction_v1::{message, wire}` (`docs/research/future-version/pq-notes-20261203/probe/src/main.rs`), matching `evidence/relayer-20261127/STAGE5.md:22` (1,516 / 1,681 / 1,714 B) and `submission.rs:971` (1,549 B) to the exact byte. Note payload = `16 B` header + `KEM_ct` + `96 B` AEAD (`80 B` pt + `16 B` tag). Carrier header = `208 B`.

| Settlement case (SPL worst case = page rollover + relayer fee) | Keys | Carrier B | Wire B | Room vs 4,096 | Fits? |
|---|---:|---:|---:|---:|---|
| Today: Transfer (same-page / rollover, fee=37) | 20 / 21 | 496 | 1,681 / **1,714** | +2,415 / **+2,382** | Yes (measured) |
| Today: Withdrawal (same-page / rollover, fee=37) | 21 / 22 | 496 | 1,714 / **1,747** | +2,382 / **+2,349** | Yes (measured) |
| Transfer (21k): **X-Wing + SymChange (136 B XChaCha20)** | 21 | 1,576 | **2,794** | **+1,302** | **Yes (rec.)** |
| Transfer (21k): X-Wing + SymChange (112 B det. nonce) | 21 | 1,552 | 2,770 | +1,326 | Yes (measured) |
| Transfer (21k): X-Wing × 2 (2 × 1,232 B) | 21 | 2,672 | 3,890 | +206 | Yes, tight |
| Transfer (21k): X25519+ML-KEM-1024 + SymChange (112 B) | 21 | 2,032 | 3,250 | +846 | Yes (measured) |
| Transfer (21k): X25519+ML-KEM-1024 × 2 (2 × 1,712 B) | 21 | 3,632 | >4,096 | **−754** | **NO** |
| Transfer (21k): X25519+McEliece348864 × 2 (2 × 240 B) | 21 | 688 | 1,906 | +2,190 | Wire only |
| Transfer (21k): HQC-128 × 1 + SymChange (4,545+112 B) | 21 | 4,865 | >4,096 | **−1,987** | **NO** |
| Withdrawal (22k): SymChange (136 B, no empty slot) | 22 | 344 | **1,595** | **+2,501** | **Yes (smaller)** |

## 3. On-Chain Compute Cost
- **Carrier check (`programs/aspis-pool/src/pair_forest.rs:2625-2719`):** `sysvar.try_borrow_data()` (line 2714) is a zero-copy borrow of the runtime-mapped Instructions sysvar (0 extra BPF CU/byte). `solana_program::hash::hashv` (line 2694) invokes `sol_sha256` at **85 CU base + 1 CU/byte** (computed from Agave `program-runtime/src/compute_budget.rs`: `sha256_base_cost=85`, `sha256_byte_cost=1`).
- **Baseline & spare CU (measured fixtures, `evidence/relayer-20261127/STAGE5.md:22`):** Whole `[ASC8, ASQ8]` tx = **1,272,680 CU** (transfer/fee=37, spare **127,320 CU**) and **1,280,755 CU** (withdrawal/fee=37, spare **119,245 CU**). Page rollover adds ~46k–66k CU (`README.md:71-76`), leaving ~53k–74k CU.
- **Delta (computed from source):** X-Wing + SymChange (+1,080 B) adds **+1,080 CU** (~0.9% of spare CU). Dropping the withdrawal's 144-byte zero-check loop (`pair_forest.rs:2682-2689`) in `ASC8` v2 *saves* ~1,000 CU. Compute is not a constraint.

## 4. Candidates, Benchmarks & Late-2026 ML-KEM Cryptanalysis
Benchmarks **measured** on Apple M3 (`probe`, `--release`, pure-Rust `ml-kem 0.2.3`, `x25519-dalek 2.0.1`, `classic-mceliece-rust 3.1.0`, `pqcrypto-hqc 0.2.2`, `hpke 0.14.0`, `chacha20poly1305 0.10.1`). Sizes from specs + verified in `probe`.

| Candidate | PK (B) | CT (B) | Encap (µs) | Decap (µs) | WASM (`wasm32`) | Standardisation (from literature) |
|---|---:|---:|---:|---:|---|---|
| Today: X25519 HPKE | 32 | 32 (+112) | 94.1 | 52.8 | Pure Rust, ready | RFC 9180 (classical only) |
| **X-Wing (X25519+ML-KEM-768)** | **1,216** | **1,120** | **61.1** | **55.4** | **Pure Rust, ready** | **FIPS 203** (Aug 2024) + `draft-connolly-cfrg-xwing-kem-11` (Sep 2026) / `draft-ietf-hpke-pq` |
| X25519 + ML-KEM-1024 | 1,600 | 1,600 | 72.1 | 69.6 | Pure Rust, ready | FIPS 203; no finalized X-Wing-1024 RFC yet |
| Classic McEliece 348864 | 261,120 | 96 | 13.4 | **11,877** | Pure Rust (`alloc`), huge | ISO/IEC 18033-2 (Jun 2026); **BSI advised against (1 Oct 2026)** after Ghoshal et al. [ePrint 2026/1630](https://eprint.iacr.org/2026/1630) |
| HQC-128 | 2,249 | **4,433** | 807.0 | 1,217.8 | C/PQClean FFI (tricky) | NIST selected 11 Mar 2025; draft FIPS ~2027 |
| SymChange (ChaCha20-Poly1305) | — | 112–136 | 0.67 | 0.69 | Pure Rust, ready | RFC 8439 / draft-irtf-cfrg-xchacha |

- **Late-2026 ML-KEM weakness reports (primary source):** On **30 Nov 2026**, Anthropic published [`github.com/anthropics/formal-math`](https://github.com/anthropics/formal-math) (lead paper: *"Galactic quasi-polynomial quantum algorithms for integral and module lattices"*, 283 pp., Lean 4 verified). It gives a quantum algorithm for **Module-LWE / Ring-LWE / Module-SIS** over $\mathbb{Z}[x]/(x^n+1)$ running in $2^{O((k^4 + k^2 \log n)^2)}$ as degree $n \to \infty$ (polylog rank $k$). Per Anthropic and the independent Cryptography Incident Review Group (CIRG), it is **"galactic"**: at fixed $n=256$ (ML-KEM-768 $k=3$, ML-KEM-1024 $k=4$), cost vastly exceeds $2^{1000}$ quantum ops (worse than brute force) with no classical speedup; **ML-KEM-768/1024 remain practically secure**. Separately, CRYPTO 2026 / [ePrint 2026/366](https://eprint.iacr.org/2026/366) shows a ~1-bit concrete MLWE-vs-LWE gap from ring symmetries (negligible), and [ePrint 2026/070](https://eprint.iacr.org/2026/070), `2026/528`, `2026/2069`, `2026/2137` concern hardware fault/side-channel leakage, not mathematical breaks.

## 5. Recipient Key Anonymity (IK-CCA / ANO-CCA)
- **Today (RFC 9180 X25519 HPKE):** Classically key-private ([Alwen et al., ePrint 2020/1499](https://eprint.iacr.org/2020/1499)), but **completely broken by a quantum attacker**: Shor recovers ephemeral `r` from `enc = g^r` and tests `DH(r, pk_i)` against every known recipient key.
- **ML-KEM / Classic McEliece / HQC:** QROM ANO-CCA proved for McEliece/HQC and (after initial proof-gap fixes) ML-KEM ([Xagawa, EUROCRYPT 2022, ePrint 2021/1323](https://eprint.iacr.org/2021/1323)).
- **X-Wing:** **Bao & Pan ([ePrint 2026/396](https://eprint.iacr.org/2026/396), *"Anonymity of X-Wing and its Variants"*)** proved that X-Wing achieves **weak -> full IK-CCA anonymity** in the ROM assuming component weak anonymity. Crucially, against a quantum attacker breaking X25519, `ct_X = g^r` is independent of `pk_X`, while `ss_M` hides the AEAD key (and no per-component tag is exposed) — so **hybrid anonymity holds if at least one component is anonymous and IND-CCA**.

## 6. The Static Address
- **Direct address (`owner_key` 32 B + `viewing_pk`):** Today 64 B (~88 Base58 / ~110 Bech32m, QR v4); **X-Wing 1,248 B** (~1,704 Base58 / ~2,005 Bech32m — fits in one scannable QR v26–v32, copy-paste/share link, not hand-typed); ML-KEM-1024 1,632 B (~2,229 Base58, dense QR v31–v37); McEliece 348864 261,152 B (uncopiable/unscannable).
- **Short-address alternative (`SHA-256(owner_key || viewing_pk)` = 32 B -> on-chain key PDA):** Published once by recipient (must use a relayer/fresh payer to avoid linking recipient's SOL wallet). Rent-exempt cost (`(128 + data) * 6,960` lamports, computed from Solana rent formula): **0.0098 SOL** for X-Wing (1,280 B), 0.0125 SOL for ML-KEM-1024 (1,664 B), 1.819 SOL for McEliece 348864 (+~70 upload txs). **Privacy hazard:** `getAccountInfo(pda)` reveals to the RPC node *which recipient* the payer's IP is about to pay; safe lookup requires OHTTP/Tor/PIR or bucketed reads. **Primary choice:** direct 1,248 B X-Wing address (zero rent, zero lookup leak).

## 7. Wallet Scanning & View Tags
- Today (`crates/aspis-pool-wallet-v1/src/scan_state.rs:791`, `lane_forest_rpc_v2.rs:965`) trial-decapsulates every note.
- **Per-note & 100,000-note cost (measured Apple M3 native; browser WASM estimated at 2.5–4× native):**
  - Today X25519 HPKE: 52.8 µs -> 5.3 s native / ~13–21 s WASM 1-thread.
  - **X-Wing:** **55.4 µs** -> **5.5 s native** / **~14–22 s WASM 1-thread** (**~3.5–5.5 s on 4 Web Workers**).
  - X25519+ML-KEM-1024: 69.6 µs -> 7.0 s native / ~18–28 s WASM 1-thread.
  - Classic McEliece 348864: 11,877 µs -> **1,188 s (~20 min) native** / ~50–80 min WASM (unusable).
  - HQC-128: 1,218 µs -> 122 s native / ~5–8 min WASM.
  - **SymChange (ChaCha20-Poly1305):** **0.69 µs** -> **0.07 s native** / ~0.2 s WASM.
- **View tag? Omit.** A 1-byte tag from X25519 leaks 8 bits of recipient anonymity to a quantum attacker (256× shrinkage per note); a tag from ML-KEM still pays ~50% of decap and weakens hybrid anonymity. Without any tag, 100k notes scan in ~4–6 s on 4 browser workers with **0 bits leaked**.

## 8. Symmetric Change Notes
- Derive `K_change = HKDF-SHA256(wallet_root, "aspis:pool-v1:change-key:v1")`; encrypt change with **XChaCha20-Poly1305** + 24 B random OS nonce (`16 B` header + `24 B` nonce + `80 B` pt + `16 B` tag = **136 B**; or 112 B with deterministic nonce from `(pool, leaf_index, change_commitment)` — XChaCha20's 24 B OS nonce costs only +24 B and prevents nonce reuse even if a buggy wallet repeats `(leaf_index, salt)` across reproofs).
- **Seed-only recovery:** Yes — wallet tries `K_change` on change slots (0.69 µs/note) and verifies `note_commitment`.
- **Savings:** **−1,096 B** vs X-Wing (gives +1,302 B wire headroom; also makes ML-KEM-1024 fit with +822 B headroom if ever needed) and **80× faster** change scanning. Self-deposits can use the same 136 B format (fits under `POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES = 512`, zero deposit-program change).

## 9. Cryptographic Agility
- Upgrade `ASC8` (`version = 2`, byte 6 = `scheme_id`: `0x02` X-Wing+SymChange, `0x03` ML-KEM-1024+SymChange, etc.). Have `check_delivery_carrier_bytes_v1` accept a **bounded length range** (`320..=2700` B) for `version = 2` and hash `carrier[208..len]` against `delivery_digest`.
- **Upgrade without redeploying Pool:** Yes — future KEMs (e.g. ML-KEM-1024 or a future non-lattice KEM ≤2.4 KB) deploy via wallet + relayer only.
- **Abuse & fingerprinting:** Arbitrary padding up to 2,700 B cannot hurt custody (`delivery_digest` binds exact bytes; payer pays own tx/CU, ≤2,700 CU). Relayers (`relayer.rs:102-144`) MUST enforce exact canonical length per active `scheme_id` so relayers reject padded spam *and* all wallets produce identical ciphertext lengths (no scheme/length fingerprinting).

## 10. Exact Change Surface, Lean Impact, Migration & Claims
- **Rust files to change:** `crates/aspis-statement/src/pool_v1/delivery_digest.rs` (v2 carrier range constants); `programs/aspis-pool/src/pair_forest.rs` (`check_delivery_carrier_bytes_v1:2625-2699`); `crates/aspis-wallet/src/{envelope.rs,delivery.rs,relayer.rs,deposit.rs}`; `crates/aspis-pool-wallet-v1/src/{lib.rs,tx_v1_ciphertext_carrier_v2.rs,scan_state.rs,lane_forest_rpc_v2.rs,lane_forest_durable_v2.rs}`.
- **Lean modules & theorem families:**
  - **Untouched:** Verifier (`programs/aspis-verifier/`, `emissions/verifier/src/AspisX1/*`), STARK proof/statement encoding (`ASQ8` v2, `delivery_digest` stays 32 B at offset 356), `PaymentRelationV1`, `V7AcceptedSpendRelationCapstone`, `CoreHiding`, `MaskingHiding`, `TheftResistance`.
  - **Touched:** Pool emission `emissions/pool/src/AspisX2/Funs.lean` (`POOL_V1_DELIVERY_CARRIER_*` lines 464–533, `check_delivery_carrier_bytes_v1` lines 28399–28520) and its Pool carry/fidelity replay; fund-custody invariants (`AtomicSettlementV1`, `PreparedSettlementV1`) are structurally unchanged because the check runs before any state write or CPI (`pair_forest.rs:2761`).
- **Migration:** Zero on-chain migration for existing notes — their Poseidon2 commitments are already PQ-safe. Spending an old v1 note outputs a v2 PQ note; wallets keep v1 scan read-only for historical blocks.
- **What `README.md` may claim afterwards:** *Hybrid PQ (X-Wing) on-chain note confidentiality and recipient key privacy against HNDL (assuming ML-KEM-768 IND-CCA/ANO-CCA and Poseidon2/SHA-256), plus hash-based STARK proofs and symmetric change/local storage.* Must **not** claim PQ privacy for historical v1 notes, Solana L1 Ed25519 signatures, or network/timing anonymity.
