# PQ Notes Step 2 Result (`gm-pq2`)

> Note added 8 December 2026. This is a dated record of work done on 7 December 2026, when the prover had two builds. The release of 8 December 2026 retires the default build (`client-default`) and keeps the build the page uses (`client-quick`). Mentions of the default build below describe what was run at the time; its translation and the proofs compiled against it are kept in the archive and are not part of this release.

**Status:** STEP 2 GREEN — v2-only Pool (`398,248 B` reproducible SBF ELF `c9d21cc1…`), statement & wallet crates wired to `aspis-pq-notes`, recipient view tag dropped per lead note (`LEAD-NOTE-VIEWTAG.md`), all release tests + LiteSVM heaviest-payment & v1-rejection checks green, Phone Test Kit ready. **Never deployed; pushed only to `archive wip/pq-notes1`.**  
**Owner decisions applied (6 Dec 2026 + lead update):** (1) **drop 1-byte view tag on recipient notes** (byte 15 reserved zero; recipient scan always runs full X-Wing decapsulation + AEAD with no early return, matching `archive wip/pq-anon` `lean/pq/EnvelopeSpec.lean:373`), **keep 1-byte view tag on symmetric change notes**; (2) Phone Test Kit built before freezing address format; (3) `scheme_id = 0x02` at carrier byte 12 (`presence_mask` stays at byte 6); (4) new Pool accepts **only** v2 carriers; (5) hybrid PQ anonymity proof is a separate job.

## 1. Code Changes Applied
- **`crates/aspis-pq-notes/src/envelope.rs`**: Dropped view tag on recipient envelopes (`validate_recipient_envelope` enforces `payload[14..16] == [0, 0]`; `scan_recipient_note_with_outcome` always runs full decapsulation + AEAD with no early return); kept 1-byte view tag on change-note envelopes; added `recipient_scan_has_no_view_tag_and_no_early_return` (256 trials, 0 early returns) and `change_view_tag_false_positives_are_caught_by_aead` (2,048 trials).
- **`crates/aspis-statement/src/pool_v1/delivery_digest.rs`**: Added v2 carrier constants (`VERSION = 2`, `HEADER_BYTES = 208`, `SCHEME_OFFSET = 12`, `SCHEME_XWING_V2 = 0x02`, `MIN_BYTES = 320`, `MAX_BYTES = 2700`, `RANGE_START = 208`, canonical transfer `1,576 B` / withdrawal `344 B`) while retaining v1 constants read-only.
- **`programs/aspis-pool/src/pair_forest.rs`**: Updated `check_delivery_carrier_bytes_v1` (lines 2625–2688) to enforce v2-only carriers (`carrier[4] == 2`, `320 <= len <= 2700`, `carrier[5] == kind`, `carrier[12] != 0`, digest over `&carrier[208..]`), removing the withdrawal 144-byte zero-check loop; added `v2_only_carrier_acceptance_and_v1_rejection`.
- **`crates/aspis-pool-wallet-v1/src/{tx_v1_ciphertext_carrier_v2,lib,scan_state,lane_forest_durable_v2,lane_forest_rpc_v2}.rs`**: Added v2 variable-length carrier encode/decode (`from_terminal_pq_v2`, `1,576 B` transfer / `344 B` withdrawal, `scheme_id` at byte 12, `presence_mask` at byte 6) keeping v1 (`496 B`) decode read-only, plus unified v1/v2-recipient/v2-change scanner dispatch (`scan_note_any_v2`). *(Legacy single-tree modules in `aspis-pool-wallet-v1` carry pre-existing removed `aspis-pool` imports; `tx_v1_ciphertext_carrier_v2.rs` is compiled and tested via `aspis-wallet::ciphertext_carrier`.)*
- **`crates/aspis-wallet/src/{lib,notes,delivery,relayer,deposit,native,keeper,spend,session,submission}.rs`**: Wired `aspis-pq-notes`: `SealedDelivery` uses `1,232 B` X-Wing recipient + `136 B` symmetric change envelopes; `PublicationRequest` enforces exact canonical `scheme_id = 0x02` sizes (`1,368 B` transfer / `136 B` withdrawal); self-deposits (`deposit.rs`, `native.rs`, `keeper.rs`) emit `136 B` symmetric envelopes (under `512 B` cap); v1 notes stay spendable into v2 outputs (`delivery::tests::v1_note_remains_spendable_into_v2_pq_outputs`).
- **`tools/r1-cost-probe/src/bin/relayer_stage2.rs`** (+ `relayer_stage6_fuzz.rs`, `programs/aspis-pool/tests/fee-fault-token/src/lib.rs`): Updated LiteSVM harness for v2 carriers (with recipient byte 15 = `0x00`) and added `CarrierMode::LegacyV1Carrier` rejection against the new Pool SBF ELF.

## 2. Build-Host Verification Receipts (All in `6G`/`8G` `MemorySwapMax=0` Scopes, 0 Swaps)
| Target (`BUILD_HOST`, `~/project-offloads/gm-pq2-20261206`) | Exit | Result | Wall | Peak RSS |
|---|---:|---|---:|---:|
| `aspis-statement` (`--release`, `r0,pool-v1-kernel`) | 0 | **341 passed, 0 failed** (incl. `v2_carrier_bounds_cover_canonical_pq_sizes`) | 30.48s | 742,464 KiB |
| `aspis-pool` (`--release`, deployed features) | 0 | **129 passed, 0 failed** (incl. `v2_only_carrier_acceptance_and_v1_rejection`) | 40.50s | 555,364 KiB |
| `aspis-pq-notes` (`--release`) | 0 | **20 passed, 0 failed** (incl. `recipient_scan_has_no_view_tag_and_no_early_return`) | 1.71s | 218,192 KiB |
| `aspis-wallet` (`--release --lib --bins --tests`) | 0 | **86 passed, 0 failed, 3 ignored** (incl. `pq_v2_carrier_*`, `v1_note_remains_spendable_*`) | 3.75s | 341,756 KiB |
| **Pool SBF ELF** (`cargo-build-sbf 3.1.13`, `platform-tools v1.52`, `rustc 1.89.0`, passes `a` & `b`) | 0 | **398,248 B** (−856 B vs pre-PQ), **byte-identical (`a == b`)**, SHA-256 `c9d21cc14aa6f46cb35eff99ee9de4276f848d0c6d7d5ff4055051454f9ab126` | 34.93s / 35.17s | 646,432 KiB |
| LiteSVM `relayer_stage2` (`pool c9d21cc1…` + verifier `d84b95ce…` + real SPL Token + SPL Noop) | 0 | **4/4 settlements + 52/52 rejections green** (incl. `LegacyV1Carrier` rejected with `0x41532038` before verifier) | 1:11.67 (incl. 2 STARK proofs) | 573,360 KiB |

### LiteSVM Measured Wire Sizes & Compute Units (vs. `4,096 B` / `1,400,000 CU`)
| Transition (SPL, real ASQ8 v2 verifier) | Carrier | Wire Bytes | Spare Bytes | Total CU | Spare CU |
|---|---:|---:|---:|---:|---:|
| Transfer (`fee = 0`) | `1,576 B` | `2,596 B` | `+1,500 B` | `1,258,205` | `141,795` |
| **Transfer + Fee (`fee = 37`, heaviest wire)** | **`1,576 B`** | **`2,761 B`** (`2,794 B` rollover) | **`+1,335 B`** (`+1,302 B`) | **`1,270,404`** | **`129,596`** |
| Withdrawal (`fee = 0`) | `344 B` | `1,529 B` | `+2,567 B` | `1,265,372` | `134,628` |
| **Withdrawal + Fee (`fee = 37`, heaviest CU)** | **`344 B`** | **`1,562 B`** (`1,595 B` rollover) | **`+2,534 B`** (`+2,501 B`) | **`1,277,935`** | **`122,065`** |

## 3. Owner Phone Test Kit (`docs/research/future-version/pq-notes-20261203/phone-test/`)
- **TEST DATA ONLY** (fixed public test seeds `0xa1×64`, `0xb2×64`, `0xc3×64` — never send real funds), reproducible via `cargo run --release --manifest-path crates/aspis-pq-notes/Cargo.toml --example phone_test_vectors`:
  - `test-1-alice.txt` / `test-1-alice-qr.png`: `2,011` chars, fingerprint **`QR8C-46ZE`**, strict QR **v27-L Alphanumeric** (`125×125`)
  - `test-2-bob.txt` / `test-2-bob-qr.png`: `2,011` chars, fingerprint **`PRUH-QQ9U`**, strict QR **v27-L Alphanumeric** (`125×125`)
  - `test-3-carol.txt` / `test-3-carol-qr.png`: `2,011` chars, fingerprint **`WYVM-Z352`**, strict QR **v27-L Alphanumeric** (`125×125`)
- **Verification**: All 3 QR PNGs decoded bit-for-bit to exact 2,011-char `ASPIS1…` strings by Apple `Vision` (`VNDetectBarcodesRequest`); `index.html` provides copy buttons, offline pure-JS SHA-256/Base32 paste & fingerprint verifier (verified across 3 vectors × 4 cases in Node), and interactive checklist; `CHECKLIST.md` covers iPhone Camera, Solflare, WhatsApp, Telegram, Notes, and fingerprint checks.

## 4. Lean Modules Changed & Re-Proof Obligations (`#print axioms`: N/A, no Lean re-proof run in Step 2)
- **Untouched (zero re-extraction / re-proof):** Verifier (`emissions/verifier/src/AspisX1/*`), STARK proof, `ASQ8` v2 statement (`388 B`), `ProverAspis` (`client-default`, `client-quick`), and soundness/privacy families (`AspisFormal/Pool/{PaymentRelationV1,V7AcceptedSpendRelationCapstone}.lean`, `AspisFormal/{CoreHiding,MaskingHiding,TheftResistance}.lean`).
- **Changed Pool emission (`evidence/relayer-20261127/emissions/pool/src/AspisX2/`):**
  - `AspisX2/Funs.lean`: replaces v1 constants (`L464–533`) with `POOL_V2_DELIVERY_CARRIER_{VERSION,MIN_BYTES,MAX_BYTES,SCHEME_OFFSET}` & `POOL_V2_DELIVERY_RANGE_START`; **removes** `pair_forest.check_delivery_carrier_bytes_v1_loop` & `.body` (`L28399–28429`); updates `pair_forest.check_delivery_carrier_bytes_v1` (`L28430–28656`); shifts hashes/lines in `require_delivery_carrier_v1`, `prepare_terminal_marker_v1`, `process_pair_forest_terminal_with_host_v1`, `processor.process_instruction`.
  - `AspisX2/{TypesExternal,Types,FunsExternal}.lean`: zero new types and zero new `FunsExternal` axioms expected (confirm on re-emission).
- **Must be re-proved / re-carried before release:** (1) Charon + Aeneas re-emission of `AspisX2/*` on build host (`6G`/`8G`, `#print axioms` clean, 0 new external axioms); (2) re-carry `STAGE4-CARRIES.md` Funds/Pool proof (`prepare_terminal_marker_v1` still runs `require_delivery_carrier_v1` before any marker creation/CPI/mutation; loop-free `check_delivery_carrier_bytes_v1` never panics for `len >= 320 >= 208`), re-binding `AspisFormal/Pool/{AtomicSettlementV1,PreparedSettlementV1,PreparedVerifiedSettlementV1,V7EightLaneCustodySettlement}.lean`; (3) re-run Pool F2 fidelity + stage-6 fuzzer on ELF `c9d21cc1…` with v2 carrier fixtures; (4) separate job for Owner Decision 5 (hybrid PQ recipient-key anonymity proof).
