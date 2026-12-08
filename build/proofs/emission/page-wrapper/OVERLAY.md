# What `WrapD` Is a Translation Of (Overlay & Hand-Wiring Audit)

## 1. Plain-English Statement of What Was Translated

The emitted Lean files under `evidence/wrap-emission-20261207/WrapD/` (`Funs.lean`, `Types.lean`, `FunsExternal_Template.lean`, `TypesExternal_Template.lean`) are an unmodified Charon + Aeneas translation of three entry points in module `crate::spend::browser_prover` of crate `aspis-wallet` (`crates/aspis-wallet/src/spend.rs`) at commit `cf78a80c7ce892a0ef0187e4b1ecf644d1e76844` (`archive` `wip/demo-wallet-wrap`):
1. `crate::spend::browser_prover::prove_payment_for_publication` (thin 1-line `OsEntropy {}` + `prover::HostSha256` caller)
2. `crate::spend::browser_prover::prove_payment_for_publication_with_digest` (generic in `E: EntropySource`, `D: Digest32`, `S: StateOnlyMaskNonceStore`)
3. `crate::spend::browser_prover::public_of`

No progress counter (`PROGRESS_HASH_CALLS`), no `ProgressDigest`, no `ProgressSink`, no `core::sync::atomic::*`, and no direct `aspis_prover::host_hashv` call exist in the emitted package (`grep -iE 'atomic|progress|sink|host_hashv' WrapD/*.lean` returns 0 hits in all 4 emitted files).

Both recipes (`recipe/emit.sh` flag form `--cfg=target_arch="wasm32"`, target `x86_64-unknown-linux-gnu`; and `recipe/emit_wasm32.sh` real target `--target wasm32-unknown-unknown -Z build-std=std,panic_unwind`) were executed from a clean `git archive` checkout of `cf78a80c7ce892a0ef0187e4b1ecf644d1e76844` in a fresh empty directory and produced **100% byte-identical** Lean files across all 4 emitted modules (0 bytes diff).

## 2. Source Overlay Audit

**Overlay: NO.** 0 files inserted, patched, generated, or overlaid. `crates/aspis-wallet/Cargo.lock` remained byte-identical before and after both Charon runs.

## 3. Hand-Wired Files Audit (`TypesExternal.lean` and `FunsExternal.lean`)

Both files live inside `namespace WrapD` so `WrapD` has its own isolated namespace with zero name clashes against `WrapAspis` or `ProverAspis`.

### `TypesExternal.lean` (12 items, ZERO axioms)
- **Removed vs `WrapAspis`**: the 2 opaque atomic type axioms (`core.sync.atomic.Atomic`, `core.sync.atomic.private.Align4`) are **gone**.
- **11 pure `abbrev` re-exports** to `ProverAspis.*` (L28-59): `StateOnlyAttemptEntropyError`, `StateOnlyAttemptSecrets`, `MaskedFixtureAudit`, `PoolV1PairVerifierTransportErrorV1`, `StateOnlyTraceFoundation`, `PoolV1PairLiveSnapshotV1`, `PoolV1PairVerifiedAfterstateV1`, `PoolV1PairForestTraceV1`, `PoolV1WithdrawalPublicV1`, `PoolV1PrivateTransferPublicV1`, `R1PublicChallenges`.
- **Lines that are more than a pure same-disambiguator re-export (1 item)**:
  - **L25-26**: `abbrev getrandom_2.error.Error : Type := _root_.getrandom_1.error.Error`. **Still needed**: `EntropySource::fill` (`WrapD/Types.lean:40-41`) returns `Result ((core.result.Result Unit getrandom_2.error.Error) × Self × (Slice Std.U8))`; Charon assigns crate disambiguator `#2` to `getrandom 0.3.4` in `aspis-wallet` vs `#1` in `ProverAspis` (`client-quick`).

### `FunsExternal.lean` (10 items + `WrapD.Bridge` structural converters, ZERO new axioms)
- **Removed vs `WrapAspis`**: all 4 opaque atomic function axioms (`core.sync.atomic.AtomicU32Align4U32.{load, fetch_add, store, new}`), `aspis_prover.host_hashv`, and `RealR1_client.publication.prove_for_publication` are **gone**.
- **1 direct forwarding re-export** to `ProverAspis.FunsExternal` (L164-169): `OsEntropy::fill` (referenced ONLY by the thin 1-line `prove_payment_for_publication` caller; NOT referenced by `prove_payment_for_publication_with_digest`).
- **9 forwarding `def`s** to `ProverAspis.*` (L171-251) through structural bijections in `WrapD.Bridge` (L26-160) for nominal types duplicated between `WrapD.Types` and `ProverAspis.Types`: `StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy`, `one_tx.format.PROOF_BYTES`, `one_tx.verify_unobserved`, `one_tx.pack`, `NonDegenerateCheck::accepted`, `HostSha256::clone`, `HostSha256::digest`, `prove_masked_retrying_from_timed_with_digest`, `encode_pool_v1_pair_verified_afterstate_v1`.
- **Lines that are more than a pure re-export (2 items)**:
  1. **L121-126 (`WrapD.Bridge.toProverDigest`)**: synthesizes `digest_into := fun self parts _ => dg.digest self parts`. **Still needed even with `D: Digest32` as a parameter**: Charon still prunes the unused default method `digest_into` from `WrapD.aspis_core.digest.Digest32` (`WrapD/Types.lean:30-32`) because `aspis-wallet` never calls `D::digest_into` directly (only passes `D` to the external prover/one_tx functions), whereas `ProverAspis.aspis_core.digest.Digest32` retains `digest_into`. The synthesized body matches Rust's exact default trait method (`crates/aspis-core/src/digest.rs:13-15`: `*out = self.digest(parts);`), which both `prover::HostSha256` and `Asm.oracleDigest` use.
  2. **Cross-emission source identity (L164-251)**: wiring `WrapD` (emitted from `cf78a80c7ce`) to `ProverAspis` (`client-quick`, emitted from `pin-20261202-v2`) relies on `crates/aspis-prover`, `crates/aspis-statement`, `crates/aspis-core`, and `crates/aspis-r1-cost-probe` being byte-identical between `pin-20261202-v2` and `cf78a80c7ce` (verified: `cf78a80c7ce` changed ONLY `crates/aspis-wallet/src/spend.rs` and `demo-solflare-browser/src/browser_payment.rs`).
