# V2-PIN-8 and the split nullifier key

V2-PIN-8 adds the [split nullifier key](NKSPLIT.md) to [V2-PIN-7](V2-PIN-7.md) so a full viewing key detects every spend of every recovered note without spend tags or change envelopes, while keeping the spending secret private. The Pool, Registry and Upload binaries stay byte-identical to V2-PIN-7, so existing version 5 pools continue on V2-PIN-7 and new pools register the V2-PIN-8 verifier under a distinct deployment domain. After staging the 65,372-byte proof and 848-byte afterstate, the Pool verifies and settles each payment in one transaction.

In signed LiteSVM matrices across both authority bumps and both registry formats, verification plus settlement peaked at 1,267,909 CU with native proofs and 1,268,035 CU with browser proofs. A search over 1,500,000 candidate query sets per layout peaked at 1,278,205 CU, leaving 21,795 CU below 1,300,000. In headless Chromium 149 with SIMD128, browser proving took a median of 2.420 seconds on eight threads and 6.767 seconds on one thread. These figures are measurements, and payment generation requires no grinding.

## Circuit changes and versioning

The circuit separates the spending authorisation secret `sk` from the nullifier key `nk`, each represented as ten canonical field words modulo $p = 2^{31} - 1$. In block 3 the prover computes the authentication digest `ak = H(0x41530009, sk)` using the existing rate-14 Poseidon2 sponge. In block 0 the prover computes `owner = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0:10]` by placing `ak` in initial lanes 10 to 19, placing the tweak `0x41531007` in lane 23, and absorbing `nk` into lanes 0 to 9. Blocks 25 and 26 still compute `nf = H(0x41530002, nk || salt)`. The copy schedule adds one unconditional link (link 139, index 138, tag `0x4400008a`) copying row 59 words 0 to 9 to row 0 words 10 to 19, while keeping all 138 earlier links at their original slots and tags. This change activates two additional rows (215 active rows and 809 inactive rows over 1,024 rows), shifts coefficient indices 0 and 752 into the active set, and moves the first balancing row for the $D$ matrix to row 960.

The witness, transcript, verifier adapter, address format, viewing keys, pool and registry are versioned together to prevent cross-version confusion between V2-PIN-7 and V2-PIN-8 pools.

| Surface | V2-PIN-7 value | V2-PIN-8 value |
|---|---|---|
| Input witness | `PairInputNoteWitness24` (`nullifier_key`) | Adds `auth_secret: Digest24` |
| Transcript domain tag | `v2-f5h-a2t-gaff-b21-q21-fg5` | `v2-f5h-a2t-gaff-b21-q21-nk1` |
| Verifier profile binding | `db47c8a2...` (salted) | `SHA-256("aspis:v2-pin8:nksplit:f5w24:profile-binding:v8")` |
| Verifier release binding | `847c81e2...` (salted) | `SHA-256("aspis:v2-pin8:nksplit:f5w24:release-binding:v8")` |
| Default deployment domain | `[0x55; 32]` | `SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")` |
| Payment address (`aspis1...`) | Version byte `0x03` | Version byte `0x04` (rejects `0x03` as unsupported version) |
| Viewing keys | `aspisfvk1:` / `aspisivk1:` | `aspisfvk2:` / `aspisivk2:` (version byte `3`, pool and domain scoped) |
| Registry entry | Verifier ELF `2c304c5d` | Verifier ELF `391ae187` |

The Pool retains master format version 5, byte 50 stored vault-authority bump, slot expiry checks, and all settlement paths unchanged. The verifier adapter keeps every entry point and check unchanged, updating only `PROFILE_BINDING` and `RELEASE_BINDING`.

### Deviations from NKSPLIT for the Lean model

The circuit equations, domain constants (`0x41530009`, `0x41531007`, `0x41530002`), copy link 139, 215 active rows, transcript tag `b21-q21-nk1` and HKDF key hierarchy match [NKSPLIT.md](NKSPLIT.md) without change. Three engineering details were fixed when porting onto V2-PIN-7 and Client R15 so the separate model-proof job can track them directly. First, the pool scope in `HKDF-SHA256.Extract("aspis:v2:split:1" || pool || domain, account)` is the 32-byte Pool master PDA (`pool_account`, the same 32 bytes carried in `PaymentPublic24::pool`). Second, the payment address bumps `PQ_ADDRESS_V2_VERSION` from `0x03` to `0x04` while keeping the `aspis1` prefix and checksum domain, so each version rejects the other cleanly with `UnsupportedVersion`. Third, an incoming viewing key (`aspisivk2:`) never carries the on-chain change AEAD key; it derives a distinct local-storage sealing key using salt `"aspis:v2:split:1:ivk-local-seal"` over `(xwing_seed, pool, domain)` so watch-only caches remain encrypted on disk without granting change decryption.

## Wallet key tree and viewing keys

Both the browser WebAssembly wallet (`v2-browser-wallet`) and the Rust CLI wallet (`cli_wallet_v2`) implement the NKSPLIT HKDF tree under label `L = "aspis:v2:split:1"`. From a 32-byte account seed and the 32-byte `(pool, domain)` scope, the wallet derives `prk`, `sk = D(E(prk, ":auth"))`, `ak = H(0x41530009, sk)`, `full = E(prk, ":full")`, `incoming = E(full, ":incoming")`, `xwing_seed = E(incoming, ":xwing")` and `change_aead = E(full, ":change-aead")`. Nullifier keys use disjoint labels `:deposit || u32le(i)`, `:issue || u32le(k)` and `:change || encode(salt)`, with both address families bounded to $2^{20}$ indices.

A full viewing key (`aspisfvk2:`) encodes `(version=3, kind=1, pool, domain, ak, full)` with a four-byte SHA-256 checksum and never contains the account seed, `prk` or `sk`. An incoming viewing key (`aspisivk2:`) encodes `(version=3, kind=0, pool, domain, xwing_seed)` together with bounded deposit and issue owner tables. When a watch-only wallet imports `aspisfvk2:`, the wallet decrypts incoming and change envelopes, resolves every deposit, issued and change note to its `nk`, recomputes `nf = H(0x41530002, nk || salt)` locally and checks finalised `ASNF24V1` on-chain nullifier markers. The full viewer therefore detects every spend of every recovered note even when a spender omits spend tags. The full viewer also issues fresh addresses up to index $2^{20} - 1$. A watch-only wallet importing `aspisivk2:` recognises incoming notes in its bounded tables, cannot decrypt change envelopes, cannot compute nullifiers and reports spent status as unknown. Both recovery phrase restoration (24-word BIP-39 mnemonic) and Solflare-plus-password restoration (Argon2id over Solana signature and passphrase) derive the same 32-byte master seed as Client R13 and feed it into `SplitKeyTree`. Client R14 parallel proof staging and Client R15 fast-payment overlap (`POST /prepare` overlapped with proving, local balance updates and long-poll status) remain intact.

## Pinned artefacts

I built the verifier for SBF v3 with Solana tools v1.57 using [profile N](ELFSIZE.md) and zero frame diagnostics. The Pool, Registry and Upload ELFs match V2-PIN-7 byte for byte. I built the production WebAssembly bundle with `rustc 1.94.1`, `wasm-bindgen 0.2.130`, SIMD128, bulk memory and remapped paths, and verified zero host-path or username strings in the binary.

| Artefact | Bytes | SHA-256 prefix | Notes |
|---|---:|---|---|
| `aspis_pool.so` | 313,712 | `6e7e3627` | Unchanged from V2-PIN-7 (release, 28 frame diagnostics) |
| `aspis_r1_cost_probe_program.so` | 984,848 | `391ae187` | V2-PIN-8 split-key verifier (profile N, 0 frame diagnostics) |
| `aspis_registry.so` | 179,312 | `0ff3ed91` | Unchanged from V2-PIN-7 (profile N, 0 frame diagnostics) |
| `aspis_upload.so` | 19,512 | `cd59a36c` | Unchanged from V2-PIN-7 (profile N, 0 frame diagnostics) |
| `v2_browser_wallet_bg.wasm` | 2,408,452 | `9c6a12bc` | Production WASM, SRI `sha256-nGoSvFeL1+H0sCdaQY6h/x+LOlapYuMbOEvkkBmAEjE=` |

The full digests live in [pin24-elf.tsv](pin24/receipts/pin24-elf.tsv) and [wasm-prod.tsv](pin24/receipts/wasm-prod.tsv).

## Signed LiteSVM and browser measurements

I ran the signed eight-payment SOL and SPL matrix across both authority bumps (254 and 241) and both registry formats (1 and 2) from empty Pool accounts under a signed limit of 1,299,999 CU. Every proof occupied 65,372 bytes (66,220 bytes staged with the 848-byte afterstate). Every replay failed with protected state unchanged, and expiry checks matched V2-PIN-7.

| Authority bump | Registry format | Payments | Rejections with unchanged state | Peak payment CU |
|---:|---:|---:|---:|---:|
| 254 | 1 | 8 | 32 | 1,258,493 |
| 254 | 2 | 8 | 32 | 1,265,245 |
| 241 | 1 | 8 | 32 | 1,261,157 |
| 241 | 2 | 8 | 32 | 1,267,909 |

For browser proving I generated all eight matrix proofs in headless Chrome 149.0.7827.55 with SIMD128 and cross-origin isolation on eight threads (SharedArrayBuffer worker pool) and on one thread, then replayed both eight-proof sets through signed LiteSVM (`bump = 241`, registry format 2) and matched every proof SHA-256. All sixteen browser proofs succeeded on attempt zero.

| Payment | Fee | Native CU | Browser 8T CU | Browser 8T s | Browser 1T CU | Browser 1T s |
|---|---:|---:|---:|---:|---:|---:|
| SOL transfer | 0 | 1,242,860 | 1,241,784 | 2.789 | 1,248,923 | 7.403 |
| SOL transfer | 37 | 1,250,743 | 1,247,705 | 2.423 | 1,247,711 | 6.584 |
| SOL withdrawal | 0 | 1,245,342 | 1,248,556 | 2.359 | 1,242,960 | 6.579 |
| SOL withdrawal | 37 | 1,243,004 | 1,250,206 | 2.333 | 1,250,105 | 6.767 |
| SPL transfer | 0 | 1,242,356 | 1,241,406 | 2.406 | 1,247,308 | 6.861 |
| SPL transfer | 37 | 1,261,284 | 1,259,911 | 2.430 | 1,258,218 | 6.834 |
| SPL withdrawal | 0 | 1,254,487 | 1,250,882 | 2.513 | 1,251,998 | 6.766 |
| SPL withdrawal | 37 | 1,267,909 | 1,268,035 | 2.416 | 1,264,566 | 6.731 |

The median browser proving time was 2.420 seconds on eight threads (range 2.333 to 2.789 seconds) and 6.767 seconds on one thread (range 6.579 to 7.403 seconds). These intervals cover decoding the prepared statement and trace and returning the 65,372-byte proof; scanning, witness preparation, durable nonce reservation and settlement lie outside the interval.

I ran the eleven single-check split-key rejection tests from [NKSPLIT.md](NKSPLIT.md#circuit-and-signed-rejection-tests) on both SPL transfer and SPL withdrawal with fee 37 (22 signed transactions total). Every transaction reached the V2-PIN-8 verifier, failed with invalid instruction data and preserved all protected accounts ([nk-rejections.txt](pin24/receipts/nk-rejections.txt)). I also ran the full V2-PIN-7 signed rejection suites ([negative.json](pin24/receipts/negative.json): 177 rejections with state unchanged and 22 controls; [record-negative.json](pin24/receipts/record-negative.json): 95/95 passed) and the 3,056-transaction FUZZ6 mutation suite ported to V2-PIN-8 ([fuzz8.json](pin24/receipts/fuzz8.json): 82 accepted, 2,974 rejected with state unchanged, 0 anomalies, 0 compute-budget hits on rejections, peak 1,270,145 CU on `ASQ2_SPL-withdrawal-fee37`).

In the worst-case compute search over 1,500,000 candidate query sets per layout ([worst-cu.json](pin24/receipts/worst-cu.json)), all eleven cases passed under 1,299,999 CU. The peak reached 1,278,205 CU on a page rollover with a prefunded marker (`pool_rol127_wc_max_odd_prefunded`, 347, 347 and 307 siblings, 1,061 parents and 558 odd siblings, 21,795 CU below 1,300,000). This search measures costly sampled fixtures and does not constitute a uniform upper bound over all admitted proofs.

For the wallet and relayer integration gate ([wallet16-litesvm.json](pin24/receipts/wallet16-litesvm.json)), all 56 `v2-browser-wallet` Rust unit tests, the R14/R15 `relayer_v2` unit tests, the Node.js production WASM checks (`test_wasm_node.mjs`) and the live signed LiteSVM CLI lifecycle passed. In the live LiteSVM run against the pinned V2-PIN-8 ELFs, Alice initialised a recovery-phrase wallet, exported `aspisfvk2:` and `aspisivk2:`, issued address `k = 0` from the watch-only FVK wallet, deposited 400 units, transferred 100 (fee 37) to Bob's Solflare-plus-password wallet (`1,245,854` CU, `overlapped_prepare = true`, `local_update = true`), transferred 80 (fee 37) from change to her FVK-issued address (`1,253,202` CU), and Bob withdrew 40 (fee 37, `1,253,006` CU). The watch-only FVK wallet recovered all four notes and detected both spends by recomputing nullifiers (`226` unspent, `2` spent, matching Alice's spending wallet without spend tags), while the watch-only IVK wallet reported unknown spent status (`0` spent detected) and both watch-only wallets refused spending. Restoring Alice from her 24-word phrase and Bob from his Solana key and password reproduced identical addresses, owners and balances.

## Numerical ranks and conditional bounds

Using [check_pin8.py](pin24/check_pin8.py) on the overlaid V2-PIN-8 sources, finite-field elimination reproduced the four numerical ranks (measured) and the three conditional arithmetic figures from [NKSPLIT.md](NKSPLIT.md#security-argument-and-assumptions): Trace 119/220, Mask 91/744, Helper 209/809 and $D$ 319/744; copy-list charge $2^{-277.71}$ (within the existing `469(3724a)^2` allowance); conditional proof-record privacy distance below $2^{-130.24}$ (excluding wallet key hiding, envelopes and network metadata); and two-hop HKDF key-tree ratio $\log_2(\text{work}/\text{loss}) \approx 160$ at work $2^{96}$.

## Translations

I regenerated strict Charon 0.1.315 and Aeneas `0d21a9ec` translations with Rust nightly 2026-09-17 and verified every emitted module with Lean 4.36.0-rc2 (`sorry = 0`, `axiom = 0`, `opaque = 0`, `0` errors). The Pool translation is unchanged from V2-PIN-7.

| Namespace | PIN-7 Funs | PIN-8 Funs | PIN-8 Types | Charon functions |
|---|---|---|---|---:|
| `AspisV2Pool` | `25c09b9f` | `25c09b9f` | `02421c92` | 772 |
| `AspisV2` (verifier) | `34321ed9` | `a99cc563` | `887b02d9` | 1,557 |
| `AspisV2Prover` | `16506334` | `4c82b27d` | `a88d9e6c` | 1,009 |
| `AspisV2Client` | `83aeeae3` | `d9787e0d` | `f2631736` | 1,168 |

Full LLBC digests (raw and path-normalised), raw Lean file digests and per-step GNU time measurements are recorded in [pin24-llbc.tsv](pin24/pin24-llbc.tsv), [pin24-raw-lean.sha256](pin24/pin24-raw-lean.sha256) and [emission.tsv](pin24/receipts/emission.tsv).

## Run totals

All heavy commands ran on `BUILD_HOST` inside individual `systemd-run --user --scope` cgroups with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2` and release optimisation, with zero swaps across every run.

| Group | Commands | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|---:|
| [Signed matrices, negatives, FUZZ8 and CU search](pin24/receipts/runs.tsv) | 14 | 0 | 545.41 | 544,424 | 0 |
| [Wallet unit tests, CLI/service, LiteSVM, WASM and Chrome 8T/1T](pin24/receipts/runs.tsv) | 14 | 0 | 394.27 | 644,392 | 0 |
| [Charon, Aeneas and standalone Lean checks](pin24/receipts/emission.tsv) | 21 | 0 | 1,631.21 | 4,658,268 | 0 |

## Open obligations

This document establishes the V2-PIN-8 implementation, wallet key tree, artefact pins, strict Charon/Aeneas emissions and signed LiteSVM and browser measurements. The Lean proofs for V2-PIN-8 follow in [NKMODEL](NKMODEL.md): rebuilding the payment relation, packed selectors, copy and degree bounds, completeness and extractor for the split-key circuit (under way in the separate model job); certifying the four rank minors, balanced masking, sampler and retry coupling against the V2-PIN-8 prover; proving the split key-tree, viewer-non-spendability, witnessed compression and authentication preimage games under explicit cryptographic assumptions; refining the re-emitted `AspisV2`, `AspisV2Prover` and `AspisV2Client` translations to the model and recomposing the Pool theorems; and proving a uniform compute-unit bound across all admitted proofs and Pool layouts.

## Reproduction

Run `bash docs/v2-128/pin_check24.sh .` at the repository root to reconstruct the full V2-PIN-8 (Client R16) source tree from commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the R12, R13, R14, PIN-7, R15 and [v2_wallet16.py](pin24/v2_wallet16.py) overlays, verify all 38 modified file digests against [pin24-sources.sha256](pin24/pin24-sources.sha256), check the copy schedule, numerical ranks and arithmetic bounds with [check_pin8.py](pin24/check_pin8.py), and validate all committed receipts. Pass `--elf-dir DIR`, `--emission-dir DIR` and `--wasm-dir DIR` to compare compiled binaries and raw Lean emissions.

On `BUILD_HOST`, build and test the verifier and signed LiteSVM suites from a fresh sibling of the prepared workspace using [overlay.py](pin24/overlay.py), [harness_pin8.py](pin24/harness_pin8.py) and [run_fuzz8.sh](pin24/run_fuzz8.sh). Emit the three translations with [emit_pin8.sh](pin24/emit_pin8.sh) and [emit_client8.sh](pin24/emit_client8.sh). Build and run the wallets, production WASM, Node checks and 8T/1T headless Chrome benchmarks with [run_client8.sh](pin24/run_client8.sh).
