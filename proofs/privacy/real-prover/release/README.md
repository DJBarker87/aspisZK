# Browser-page and Rust-page release privacy theorems (`release`)

This folder holds the 7 release-level modules in `build/proofs/selection/SELECTION-QUICK.tsv`:

- `Rel2Defs.lean` — narrowed release definitions, schedule availability helper, one-clause wiping row (`ZeroizingArray32ZeroizeRow`), and unconditional proofs from `Aeneas.Std` of `StdTryFromSliceArrayRow` and `StdVecIntoIterU16`.
- `Rel2NonceFile.lean` — fixed-record OPFS `nonces.bin` store model (`pageNonceFileStore`) and its unconditional `WalletStoreContractLive` proof (`PTOP.R2L.Rel2.pageNonceFileStore_contractLive`).
- `Rel2RelBrowser.lean` — browser-page release privacy theorem (`PTOP.R2L.Rel2.privacy_browser_page_release`) and its rounded, concrete-budget (`q = 100`, `n = 1` and `n = 20`), `pageNonceFileStore`, and `inMemoryPairKeyStore` corollaries.
- `Rel2RelRust.lean` — Rust-page release privacy theorem (`PTOP.R2L.Rel2.privacy_rust_page_release`) and matching corollaries.
- `Rel2Exhibit.lean` — concrete two-payment non-vacuity exhibit (`PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release`) and in-session store-regime reachability (`PTOP.R2L.Rel2.rel2Exhibit_regimes_reached_by_allowed_campaign`).
- `Fix32RelRust.lean` — Rust-page ancestor theorem imported by `WrapDRel` and `Rel2Defs`.
- `Fix32RowDerivations.lean` — derivations of the array-map library rows from the owner-adopted `arrayMapProver` contract.

## What `PTOP.R2L.Rel2.privacy_browser_page_release` states

In plain words: an adaptive adversary interacting with the honest browser page over a fixed list of payments — making up to `q` random-oracle queries, `n` honest spend calls, `k` verification queries, and `p` own-proving calls, with `L` initial nonce-store entries — cannot distinguish real framed publications produced by the translated browser wrapper (`WrapD`, with no progress callback and no atomic counter) and `client-quick` Rust prover (`ProverAspis`) from a simulator that sees only public payment statements, beyond the explicit quantitative bound `releasePrivacyBound`. The theorem covers retry attempts (up to 8), `one_tx::pack` and `one_tx::verify_unobserved`, framed proof encoding, upload-key generation, mid-campaign store I/O or quota failures on `pageNonceFileStore`, and mid-campaign or mid-retry OS RNG failures.

## The 34 explicit hypotheses by class

`PTOP.R2L.Rel2.privacy_browser_page_release` has 34 explicit hypotheses after the prover pin step: 33 `Prop`-sorted binders plus the structure hypothesis `wc` (43 before the step; see `docs/privacy/real-prover/CHANGES-PIN-STEP.md`). All are catalogued verbatim with mechanically checked citations in `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md`):

- **14 Class (A)** — Rust stdlib library rows adopted by the owner before 7 December 2026 (assumed, not proved); 5 further rows of this class no longer bind.
- **8 Class (A7)** — Rust stdlib and `zeroize 1.8.1` library rows adopted by the owner on 7 December 2026 (`"yes to both"`; 7 verbatim plus 1 narrowed `ZeroizingArray32ZeroizeRow`; assumed, not proved); 4 further rows of this class no longer bind.
- **0 Class (B)** — zero unapproved library rows.
- **6 allocation-success rows** — 4 host-RAM `Vec::try_reserve_exact` rows (`reserve72 : I2.StdVecTryReserveExactRows72Success`, which says one specific 72-element reservation succeeds and is not a library row, `hAlloc57`, `halloc`, `havail8`; assumed, not proved) plus 2 model-callback rows (`weights_total`, `evaluation_total`; assumed in the general theorem, discharged on the two exhibited payments in `Rel2Exhibit.lean`).
- **5 store and per-payment hypotheses** — 1 live store contract (`wc : WalletStoreContractLive`, discharged unconditionally for `pageNonceFileStore` and `inMemoryPairKeyStore`) plus 4 per-payment hypotheses (`h0`, `hdistinct`, `returned`, `hA`, discharged on the two exhibited payments in `Rel2Exhibit.lean`).
- **1 adversary budget definition** — `hclass' : CBoundedPost C' q k n p`.

Outside the Lean binders, the theorem assumes the random-oracle model for host SHA-256 (`prover::HostSha256` vs `oracleWrapDDigest`), that browser JS `nonces.bin` behaves as `pageNonceFileStore` with a secret-independent write/flush schedule, and 45 allowlisted `ProverAspis` external opaque constants (0 `Prop` axioms, 0 `WrapAspis` atomic constants). See `docs/privacy/real-prover/SCOPE-PAGE-PRIVACY.md` for what is covered and what is not covered.

## Which page the theorem is about

The theorem is about the wallet function `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`, the Lean translation of the function of the same name in `crates/aspis-wallet/src/spend.rs` at this tree (no progress callback, no atomic counter). The page built from this tree's wallet and page sources has run on devnet since 7 December 2026 (`docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 4.6). The theorem is about the proof transcript; the note-encryption change of the same cutover is outside it. Status: closed pending the release rebuild.

- **Status**: closed pending the release rebuild.
- **Environment**: `quick` (`build/proofs/selection/SELECTION-QUICK.tsv`).
