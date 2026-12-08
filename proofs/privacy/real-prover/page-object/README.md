# Browser-wrapper object modules (`page-object`)

This folder holds the 4 `quick`-environment modules linking the translated `WrapD` browser wrapper to the `client-quick` Rust prover publication pipeline:

- `WrapDCore.lean` — unconditional equivalence between unmodified `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` and `client-quick` retry-then-post (`PTOP.R2L.WrapDCore.wrapD_eq_clientQuick_retry_then_post`) and the thin `HostSha256` caller isolation lemma (`PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq`).
- `WrapDRel.lean` — campaign-level observation equivalence between `WrapD` and the Rust-page release object (`PTOP.R2L.WrapD.emittedWrapDCampaignObs_eq_rust_page_release`).
- `Fix32ObjCorePack.lean`, `Fix32ObjCoreVerify.lean` — `one_tx::pack` and `one_tx::verify_unobserved` bridge lemmas imported by `WrapDCore`.

- **Status**: closed pending the release rebuild.
- **Environment**: `quick` (`build/proofs/selection/SELECTION-QUICK.tsv`).
