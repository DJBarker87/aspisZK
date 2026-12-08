# Scope Statement: Aspis Browser-Page Privacy Theorem (Final `PTOP.R2L.Rel2.*`)

This document states, in plain words for an outside reader, exactly what the final browser-page
privacy theorem (`PTOP.R2L.Rel2.privacy_browser_page_release`, its corollaries and store instances
in `Rel2RelBrowser.lean` and `Rel2RelRust.lean`, and its two-payment exhibit in `Rel2Exhibit.lean`)
proves, what it assumes, what it does **not** cover, and what source files were translated into Lean.

Every item below cites the exact Rust or JavaScript `file:line` at this tree (branch `codex/release-unified-20261207`):
- **Frozen prover pin**: `141b8f6681f` (prover sources as pinned; the prover pin step of 7 December 2026 is described in `docs/privacy/PINSTEP-RESULT.md`)
- **Wallet**: `crates/aspis-wallet` at this tree. The module `browser_prover` in `crates/aspis-wallet/src/spend.rs` (lines 883 to 990) is unchanged since the wallet commit `cf78a80c7ce` that the translation was first made from (a `git diff` between the two touches `spend.rs` only in two test lines, 423 and 551, before the module); the line numbers below are the same at both.
- **Page**: `demo-solflare-browser` at this tree (page JS and page crate; the JS files cited below are unchanged since the page-rebuild commit `2e72c4532a4` except `web/flow-worker.js`, which changed in content on three lines, not in line count, and `src/browser_payment.rs`, which lost the progress callback). The page built from these sources has run on devnet since 7 December 2026: wasm sha256 `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`, built by `build/page/build-page.sh` at its fixed path (`docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 4.6).

**Status**: the theorems named here are closed pending the release rebuild. The theorem is about the wallet function `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`, the Lean translation of the function of the same name in `crates/aspis-wallet/src/spend.rs` at this tree. It is not a statement about the wasm bytes or the page's JavaScript. The note-encryption change that went to devnet with the same page (X-Wing notes, `crates/aspis-pq-notes`) is outside this theorem, which is about the proof transcript; see `docs/pq-notes/PQ-PIN-RECORD-DRAFT.md`.

together with either the Lean theorem that covers it or the literal verdict **not covered**.

---

## 1. What the Theorem's Observer Sees (Covered)

The per-call object of the final theorem IS the **unmodified emitted wallet function**
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`
(`proofs/extracted/page-wrapper/WrapD/Funs.lean:160-262`, zero body copy) instantiated directly
at the oracle digest provider (`oracleWrapDDigest` = `Asm.oracleDigest`) and campaign entropy
(`Asm.callEntropy`). **No progress callback exists in the proved wallet source**:
`ProgressSink`, `PROGRESS_HASH_CALLS`, `ProgressDigest`, `ProgressSecrets`, and the
`demoProgress` binding were removed in Rust at wallet commit `cf78a80c7ce`, and `demo-solflare-browser/src/browser_payment.rs` at this tree no longer declares `demoProgress`. The page replaces the progress UI with a time-based proving bar (`demo-solflare-browser/web/progress.js`, rising with elapsed time towards 95%, about 82% at the expected proving time of 16 s or the device's last measured session time, and filling when the proof finishes) and uses the fixed-record nonce file. The page built from this tree has been the page on devnet since 7 December 2026 (hash of record in the header above); the earlier statement here, that the page JS and the wallet were not yet merged, no longer applies.

In the security game (`emittedWrapDCampaignObs`, `WrapDRel.lean` / `Rel2RelBrowser.lean`), an
adaptive adversary interacts with the honest browser prover over a fixed list `U` of
`RealCompiledPayment` entries, making at most `q` random-oracle queries, `n` honest spend calls,
`k` verification queries, and `p` own-proving calls (`L = (seen s0).card` initial nonce-store
entries). For each honest spend call, the observer sees:

| Behaviour / Wire Field | Source `file:line` | Coverage |
|---|---|---|
| Public payment statement (`Transfer` or `Withdrawal`, via `public_of`) | `crates/aspis-wallet/src/spend.rs:919-927` (at this tree) | Covered directly over emitted `WrapD` by `PTOP.R2L.WrapDCore.wrapD_eq_clientQuick_retry_then_post` (`WrapDCore.lean:773-799`) and `PTOP.R2L.Rel2.privacy_browser_page_release` (`Rel2RelBrowser.lean:65-200`) |
| Retrying masked prover (`prove_masked_retrying_from_timed_with_digest`, `Variant::S2`, `NonDegenerateCheck`, up to 8 attempts, parameterized over `E: EntropySource, D: Digest32, S: StateOnlyMaskNonceStore`) | `crates/aspis-wallet/src/spend.rs:929-954` (at this tree) | Covered directly over unmodified emitted `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` by `WrapDCore.wrapD_eq_clientQuick_retry_then_post`, `WrapD.emittedWrapDCampaignObs_eq_rust_page_release`, and `Rel2.privacy_browser_page_release` |
| All three `InvalidSuccessfulCount` checks (`attempts == 0`, `attempts > 8`, `attempts != entered`) | `crates/aspis-wallet/src/spend.rs:955-957` (at this tree) | Covered by `WrapDCore.wrapD_invalidSuccessfulCount_unreachable` (proved unreachable after any `Ok` retry return) and retained directly in emitted `WrapD` |
| Selected account index (`attempts - 1`, `wrapping_sub`) and `one_tx::pack` + `one_tx::verify_unobserved` + `PROOF_BYTES` (`55,815 B`) + `encode_pool_v1_pair_verified_afterstate_v1` (`688 B`) + `prefix ++ body` (`56,503 B` framed proof) | `crates/aspis-wallet/src/spend.rs:958-979` (`cf78a80c7ce`), `crates/aspis-wallet/src/relayer.rs:79,85,95` | Covered directly in unmodified emitted `WrapD` and `emittedWrapDCampaignObs` by `WrapD.emittedWrapDCampaignObs_eq_rust_page_release` and `Rel2.privacy_browser_page_release` |
| Every `PublicationError` branch (retry `Prover(e)`, `InvalidSuccessfulCount`, `one_tx::pack` `Prover(e)`, `one_tx::verify_unobserved` `Prover(e)`, `PackedLength`, `Afterstate(e)`) | `crates/aspis-wallet/src/spend.rs:947-978` (at this tree) | Covered by `WrapDCore.wrapD_err_reply_eq_none` and `WrapD.emittedWrapDReply_eq_pvfinal_post` (every `Err` maps to wire reply `none` with updated store `store1`; `flow-worker.js:115` never sends `POST /submit/async` on error; see §3 for the separate demo test-harness `POST flow-receipt`) |
| Wallet upload-key generation (`CallKeys::draw`, 8 derived pubkeys + intra-call duplicate-key abort) | `crates/aspis-wallet/src/upload.rs:46-76` (`upload.rs:62-67` dup check) | Covered by `uploadCampaignLaw` (`FixKeys`) in `privacy_browser_page_release`. Note: the relayer page drops `artifact.upload()` (`relayer.rs:82-90`), so giving the observer the selected pubkey is strictly stronger than what the relayer receives |
| Fixed-size OPFS nonce file (`nonces.bin`, `K = 65,536` 80-byte slots; slot counter advancing first even on write/flush failure; capacity refusal; damaged-file starting state `stopped`; reload reading back failed-write records) | `demo-solflare-browser/web/rpc_bridge.js:10,27-30,52-72,154-158,187` (at this tree), `demo-solflare-browser/src/rpc_bridge.rs:266-268` | Covered for any store satisfying `WalletStoreContractLive`, instantiated unconditionally for the shipped fixed-size nonce file (`PTOP.R2L.Rel2.pageNonceFileStore_contractLive` and `privacy_browser_page_release_nonceFile`) and for the no-OPFS in-memory fallback (`privacy_browser_page_release_inMemoryStore`), **subject to the store model assumption and Safari/Firefox caveat in §2.2** |
| Mid-campaign and mid-retry OS RNG (`getrandom`) failures at any attempt `k < 8` (draw 0) and arbitrary per-call draw `j = 1..15` failures | `crates/aspis-prover/src/state_only_entropy.rs:384-405` | Covered via `schedAvail A rngCap availTail` (unconstrained on draws `1..15` and attempts `k > rngCap i`, exercised live in `Rel2Exhibit.lean`). See §1.1 for runs where draw 0 returns zero |

### 1.1 What Happens When Draw 0 Returns All-Zero (`40 * n / 2^256`)

In `state_only_entropy.rs:384-405`, `StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy`
loops `for _ in 0..16` calling `entropy.fill(&mut [0u8; 64])`, stopping as soon as draw `j` yields
nonzero 32-byte `field_mask_entropy` and `leaf_salt_seed` halves. On any draw satisfying
`NonZeroTape0Aux n p` (all `8 * n` attempts have nonzero slot-0 `field_mask_entropy` and
`leaf_salt_seed`), `generate_for_mask_nonce_with_entropy` terminates at draw `0` and **never reads
slots `1..15`**. What happens in a run where draw `0` **is** all-zero (so Rust would advance to
draw `1..15`)? The entire probability mass of that event is bounded unconditionally and charged
inside the `+ 40 * n / 2^256` term (`nonZeroSecretsExtra n`) of `releasePrivacyBound`:
- `¬ NonZeroTape0Aux n p` has probability `≤ 16 * n / 2^256` (`Fix31LiveCampaign.randAuxLaw_not_nonZeroTape0Aux_le`), charged with factor `2` (`32 * n / 2^256`) across the real/simulated worlds;
- `KeysFresh (insert zeroState (seen s0)) K` forbids all `8 * n` nonces from equaling `zeroState`, adding `1` to `L` and contributing `8 * n / 2^256`;
- Total: `32 * n / 2^256 + 8 * n / 2^256 = 40 * n / 2^256`.

Consequently, `schedAvail` places no restriction whatsoever on draws `1..15` (`availTail i k j`
for `j ≥ 1` may fail arbitrarily per call, per attempt, and per draw).

### 1.2 Quantitative Bound (`releasePrivacyBound`)

The theorem states the exact unrounded advantage bound `releasePrivacyBound q k n p L :=
pagePrivacyBound q k n p L + 40 * n / 2^256`, proved equal to `releasePrivacyBoundClosed q k n p L`
for all `1 ≤ n` (`Fix31RelBound.releasePrivacyBound_eq_closed`):

```text
Let B = q + 1111*k + 56846432*p + 28424742*n
    T = q + 1111*k + 56846432*p + 28426179*n + 1
    C_n = 4*n*(8*n - 1)   (= choose(8*n, 2))

releasePrivacyBoundClosed q k n p L
  = n * B * (1/2^159 + 2/2^186 + 8/2^192)
  + n * (2/2^108 + 2512/2^159 + 112/2^190 + 2/2^200)
  + 384 * n * (n - 1) / 2^190
  + 3 * n^2 * (T * (1/2^186 + 107080/2^256) + 28676024/2^256)
  + C_n * (1/2^192 + 1/2^256)
  + 8 * n * L / 2^256
  + 40 * n / 2^256
```

For `k = p = 0`, `L ≤ 2^80`:
- At `q = 2^100, n = 1`: `1 / 2^59 < releasePrivacyBound < 1001 / (1000 * 2^59) < 1 / 2^58` (`≈ 2^-59.00`; `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n1`).
- At `q = 2^100, n = 2^20`: `1 / 2^39 < releasePrivacyBound < 103 / (100 * 2^39) < 1 / 2^38` (`≈ 2^-38.97`; `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n20`).
- Rounded corollary (`PTOP.R2L.Rel2.privacy_browser_page_release_rounded`): `≤ (q + k + n + p) / 2^100` for all `1 ≤ n ≤ 2^20`, `L ≤ 2^80` (non-trivial iff `q + k + n + p < 2^100`).
- Unrounded non-triviality (`< 1`): `q ≤ 2^158` at `n = 1` (vacuous at `q = 2^159`); `q ≤ 2^138` at `n = 2^20` (vacuous at `q = 2^139`); `n * q ≤ 2^158` for all `1 ≤ n ≤ 2^20`.

### 1.3 Form of Record for Post-Processing Read Lists

Statements about **which** hash inputs the wrapper post-processing reads are made about the
explicit oracle program `wrapDPostProgExplicit`
(`proofs/privacy/real-prover/redirect-support/RSupWrapDPostDistinct.lean`). The privacy theorem itself
(`PTOP.R2L.Rel2.privacy_browser_page_release` and its corollaries) does not depend on
`wrapDPostProg` or its read list: as verified in Audit 34, the privacy proof uses only
post-processing results and read counts.

---

## 2. Explicit Assumptions and Store Behaviour

1. **Random-Oracle Model (ROM) for Host SHA-256 (`prover::HostSha256` vs `oracleWrapDDigest`)**:
   - The theorem applies directly to the unmodified emitted function
     `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`
     (`WrapD/Funs.lean:160-262`) instantiated at the oracle digest provider `oracleWrapDDigest`
     (`Asm.oracleDigest`) and `Asm.callEntropy`.
   - The shipped browser page calls the emitted one-line caller
     `WrapD.spend.browser_prover.prove_payment_for_publication` (`WrapD/Funs.lean:266-282`), which
     passes `prover::HostSha256` and `OsEntropy {}` (`PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq`,
     `WrapDCore.lean:155-164`). Interpreting the theorem for the shipped page assumes SHA-256
     (`aspis_prover::host_hashv`, `crates/aspis-prover/src/lib.rs:82`) behaves as a random oracle.

2. **Shipped Nonce-File Store (`nonces.bin`, `pageNonceFileStore`) & In-Memory Fallback**:
   - The page sets its nonce file to a fixed size before it creates any secret, so after start a nonce reservation fails only when the fixed capacity K is used up or on a device-level write or flush error. Neither depends on note data: the first depends only on the number of reservations made, and the second only on the state of the device.
   - *(Applies to Safari and Firefox until tested)*: In browsers that do not charge the file's size at start, a reservation can also fail on device storage exhaustion, which depends on the device, not on note data.
   - **Pre-allocation test evidence so far**: Chrome 158 headless (origin-private file system): `truncate(64 MiB)` on a sync access handle raised `estimate().usage` from `166 B` to `67,109,030 B` at once; a `96`-byte record written inside the region left usage unchanged; a `truncate` past quota threw `QuotaExceededError`; the `5 MiB` `nonces.bin` (`K = 65,536` × `80` bytes) is charged to origin quota at creation. Safari and Firefox are not yet tested.
   - **In-memory fallback (browsers without OPFS)**: When the browser has no origin-private file system (`typeof navigator.storage?.getDirectory !== 'function'`, `rpc_bridge.js:21,35,66`), the page uses the demo's in-memory fallback (`metrics.ledger = 'in-memory-fallback'` — no file, no capacity limit, lost on reload; **not** the shipped persistent store). That fallback is covered by the separate instance `PTOP.R2L.Rel2.privacy_browser_page_release_inMemoryStore` (`inMemoryPairKeyStore`). (If OPFS is present but open, permission, truncate, read, corruption, or flush fails at start, `createRpcBridge` throws and fails closed rather than falling back to memory.)
   - **Lean model & JS check**: `PTOP.R2L.Rel2.pageNonceFileStore` (`Rel2NonceFile.lean`, generic in `K : Nat`, shipped `pageNonceCapacity = 65536`) satisfies `WalletStoreContractLive` unconditionally (`pageNonceFileStore_contractLive`), discharging `wc` in `PTOP.R2L.Rel2.privacy_browser_page_release_nonceFile`. The earlier `jsOpfsJournalStore` journal model is no longer the page's store and is removed from the headlines.
   - **The theorem does NOT rely on the store rejecting duplicates**: privacy rests on fresh uniform 256-bit OS nonces (`KeysFresh` in `uploadCampaignLaw`, paying `C_n / 2^256 + 8 n L / 2^256`), not on cross-call duplicate rejection (`Audit32.forgetful_store_satisfies_walletStoreContractLive`).

3. **No Progress Callback**:
   - Wallet commit `cf78a80c7ce` removed `ProgressSink`, `PROGRESS_HASH_CALLS`, `ProgressDigest`, `ProgressSecrets`, and the Rust `demoProgress` binding completely, so neither `AtomicCounterRelaxedRow`, `ProgressSinkRow`, nor the non-throwing JS callback assumption exists in the proved wallet source. At this tree the page crate no longer declares `demoProgress` and the page JS uses the time-based bar.

4. **Complete Hypothesis Inventory (34 Explicit Hypotheses = 33 `Prop`-sorted + the structure hypothesis `wc`; 0 Class (B); 0 `PlatformWord64`)**:
   - The full, mechanically checked list of all **34** explicit hypotheses of
     `PTOP.R2L.Rel2.privacy_browser_page_release` (`Rel2RelBrowser.lean:65-130`) is in `OWNER-APPROVAL-LIST.md`; the before/after of the prover pin step is in `CHANGES-PIN-STEP.md`. The statement had 43 before the pin step (42 `Prop`-sorted plus `wc`):
     - **14** Class (A) library rows adopted before 7 December 2026 (+ 3 exhibit-only Class (A) fields in `StdRowsNoPlatform`); 19 before the pin step, and `contents`, `hopt32`, `andT`, `andW`, `has_slice` no longer bind;
     - **8** Class (A7) library rows adopted on 7 December 2026 (`"yes to both"` on `0f94d4d622e:lean-fix32/OWNER-APPROVAL-LIST.md`; `hAtom` removed, `intoIter` and `htry_arr` discharged from `Aeneas.Std`, `zRow` used in its one-clause consequence `zZeroize`; after the pin step `rangeRow`, `tfRow`, `optEq`, `hopt_as_ref` no longer bind);
     - **0** Class (B) unapproved library rows;
     - **6** allocation-success assumptions (`reserve72 : I2.StdVecTryReserveExactRows72Success`, which says that one specific 72-element `try_reserve_exact` succeeds, is not a library row and was not put to the owner as one; `hAlloc57`, `halloc`, `havail8`, plus model allocation callbacks `weights_total` and `evaluation_total`);
     - **5** store/per-payment conditions (`wc`, `h0`, `hdistinct`, `returned`, `hA`; `wc` discharged in `_nonceFile` and `_inMemoryStore`; all 5 discharged in `Rel2Exhibit`);
     - **1** adversary budget definition (`hclass'`).
   - Plus **45** allowlisted `ProverAspis` external opaque constants (all **6** `WrapAspis` atomic constants are gone). The count of 45 is from the earlier axiom audit; `docs/privacy/PINREP-RESULT.md` records the audit of the 40 headlines after the pin step.

---

## 3. What the Theorem Does NOT Model (`not covered`)

| Unmodeled Surface | Exact Rust / JS `file:line` | Verdict |
|---|---|---|
| Encrypted note envelopes (`ASNE` v2: a 1,232-byte recipient envelope and a 136-byte change envelope, sealed before proving and sent alongside the proof in `POST /submit/async`; the envelope format changed in the notes candidate, see `docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 1.3) | `crates/aspis-wallet/src/delivery.rs` (`encrypt_outputs`, line 165), `crates/aspis-wallet/src/relayer.rs:70-105`, `demo-solflare-browser/web/flow-worker.js:115` | **not covered** |
| Demo test-harness `POST flow-receipt` sent to the page's own origin (posts `run`, `role`, `step`, `outcome`, and `journal`, including `{error, adapter_error}` on proving failure, even when `POST /submit/async` is not called) | `demo-solflare-browser/web/flow-worker.js:136` (at this tree) | **not covered** (outside the theorem's observer) |
| Deposit's clear opening (`owner_key`, `amount`, and `salt` published in clear in the on-chain deposit instruction) | `crates/aspis-wallet/src/deposit.rs:30-36,110-116` | **not covered** |
| Direct upload's `(base, seed_k)` (unused by the relayer browser page, which drops `artifact.upload()` at `relayer.rs:82-90`) | `crates/aspis-wallet/src/upload.rs:46-85`, `crates/aspis-wallet/src/relayer.rs:176-182` | **not covered** (unused by relayer page) |
| Solana transaction metadata (fee payer, signatures, account metas, compute budget, bump hints, RPC/network timing and IP addresses) | `crates/aspis-wallet/src/terminal.rs:27-120`, `demo-solflare-browser/web/rpc_bridge.js:118-145` (at this tree) | **not covered** |
| Adaptive payment choice outside the fixed candidate payment list `U` (the theorem fixes `U` in advance) | Campaign model (`Rel2RelBrowser.lean`, `PvFinalTheorem.lean`) | **not covered** |
| Wallet's own proving in adversary-triggered `prove` queries (`ownEffects` is an abstract simulator model in `ManySpend`, not the emitted Rust prover) | Campaign model (`ManySpend`, `Rel2RelBrowser.lean`) | **not covered** |
| Browser JS nonce-file implementation, OPFS persistence, legacy `ledger.jsonl` nonce-entry import (`rpc_bridge.js:49`), and Safari/Firefox quota behaviour | `demo-solflare-browser/src/browser_payment.rs:10-13` (the `Reserver`), `src/rpc_bridge.rs:266-268`, `web/rpc_bridge.js:10,18-72,154-158,187` (at this tree) | **not covered** (assumed to behave as `pageNonceFileStore` / `inMemoryPairKeyStore`) |
| Local proving duration & time-based UI progress bar (elapsed-time curve in `progress.js`, local wall-clock timing) | `demo-solflare-browser/web/progress.js` (at this tree) | **not covered** (local UI / timing side channel) |
| Redirect resistance (`AspisRRPage` soundness theorem) | Soundness lane | **not covered** by this privacy theorem |

---

## 4. INPUT Statement (Provenance of Translated Lean and Target Page Commits)

1. **`ProverAspis` (`client-quick` emission)**:
   - Translated from frozen Rust pin `141b8f6681f` (crate `aspis-r1-cost-probe`, features
     `default + r1p-check + release-quick`) **plus** the extraction-root overlay
     `build/proofs/emission/config/client-lib-overlay.rs` (`pub mod cemit2_extraction_roots`,
     present on public `origin/main`).
   - Compiled `client-quick` `ProverAspis` `.olean`s live in sealed build root
     `pv-w32i-quick-pin3-20261206/objects` (`ProverAspis.Funs.olean` sha256 prefix `7d0bf309c3b5`;
     source `Funs.lean` sha256 `0b1049a1f64e5807907f20e10fde86fe5fb03e3506c1387fc14a604e34fe92a0`).

2. **`WrapD` (parameterized browser-wrapper emission)**:
   - Translated from `crates/aspis-wallet/src/spend.rs` (`mod browser_prover`) at this tree
     (commit `332138433a2`, **0 overlays**) using `build/proofs/emission/page-wrapper/{emit.sh, emit_wasm32.sh}`
     (Charon `454586e9`, Aeneas `0d21a9ec`, Lean `v4.36.0-rc2`). The package was first made at wallet
     commit `cf78a80c7ce`; it was regenerated in place at this tree. The regenerated files differ from
     the first emission in 14 `Source:` comment lines and in no code line, so the `WrapD` theorems
     apply to code that is the same as before; the compiled `WrapD` objects must be rebuilt from the new
     bytes in the release rebuild (`build/proofs/selection/UNIFIED-CHANGES.md`).
   - Flag form (`x86_64`) and real `wasm32-unknown-unknown` emission are **100% byte-identical**
     across all 4 emitted `WrapD/*.lean` files at this tree (`Funs.lean` sha256 prefix `7e63b1769e9a`;
     0 hits for `atomic|progress|sink`). Receipts: `build/proofs/emission/page-wrapper/RECEIPTS.md`.

3. **Target page sources and hash of record**:
   - **Wallet source**: `crates/aspis-wallet` at this tree. The theorem is about the function
     `prove_payment_for_publication_with_digest` in `mod browser_prover` of `spend.rs`.
   - **Browser page**: `demo-solflare-browser` at this tree (time-based progress bar, fixed-record nonce
     file `nonces.bin`, no `demoProgress` binding). It also carries the X-Wing note encryption of the notes
     candidate, which this theorem does not cover.
   - **Deployment and hash of record**: the page built from these sources by `build/page/build-page.sh`
     at its fixed path (the wasm hash depends on the build path) has been the public devnet page since
     7 December 2026: wasm sha256 `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`
     (`docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 4.6). The theorem is about the Lean translation of
     the wallet function, not about those wasm bytes; the link from the wallet source to the bytes is the
     translation recipe plus the build script, and the theorems are closed pending the release rebuild.

---

## 5. Final Headlines & Retired Intermediate Families

The `PTOP.R2L.Rel2.*` family (18 `quick` headline rows in `build/proofs/selection/HEADLINES.tsv`,
covering `Rel2RelBrowser`, `Rel2Exhibit`, `Rel2RelRust`, `Rel2NonceFile`, and `WrapDCore` / `WrapDRel` campaign equality)
replaces all intermediate `Fix32`, `Fix35`, and `WrapD` release headline rows. The retired `WrapAspis` emission package and
every module needed only by the old `WrapAspis` wrapper are not in `build/proofs/selection/SELECTION-QUICK.tsv`, which
records the exact import closure of the final `Rel2` headlines. `HEADLINES.tsv` has 40 rows in all (22 default, 18 quick).
