# Browser wrapper privacy composition for Aspis V2 (`V2-PIN-5R6` and `AspisV2Wrap2`)

This document records the completion of the four steps left open in [WRAP.md](WRAP.md) to establish browser wrapper privacy for Aspis V2 (`AspisV2Wrap2` and the `Rel2RelBrowser`-equivalent theorems in `V2.Wrap2`) on top of `V2-PIN-5`. Target not yet established for the overall Aspis V2 contract of more than 128 bits of classical attack-work security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging; the remaining non-wrapper obligations are listed in the section on remaining premises below.

## What `V2-PIN-5R5` completed and what `V2-PIN-5R6` changes

Before modifying any source file, we audited `V2-PIN-5R5` (`docs/v2-128/xclient/`, `docs/v2-128/pin11/`, and `docs/v2-128/clientproof1` through `clientproof4`) against the four items in [WRAP.md](WRAP.md) so no completed work was repeated. `V2-PIN-5R5` had already rewritten the eight-attempt loop in `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` (`wallet_driver::prove_f5w24_with_master_seed` and `client_nonce::prove_f5w24_with_nonce_store`) into Aeneas-supported form, made `crates/aspis-statement/src/poseidon24.rs` transparent to Charon and Aeneas, extracted the pure wallet helper module `client_wallet` into `AspisV2Client` (`dd53cea7`), and composed `AspisV2Client` with the multi-attempt prover, the durable OPFS storage contract `Store.DurableStorage`, and the 130.24-bit adaptive campaign privacy bound in `docs/v2-128/clientproof4/SubmittedBound15.lean` (`V2.Coupling.Fifteen.submittedComparison`).

Three client-only wrapper pieces remained outside Aeneas after `V2-PIN-5R5`, all inside `v2-browser-wallet/src/`. Client-only pin `V2-PIN-5R6` restructures those three files without changing any on-chain program, verifier, pool, shared crate, manifest, lockfile, JavaScript module, or wallet service binary.

1. In `v2-browser-wallet/src/note_format_v2.rs`, we factored out `identity_block_24<D: Digest32>`, `derive_identity_key_24_with_digest<D: Digest32>`, `sample_uniform_key_24_with_digest<D: Digest32>`, `construct_transfer_outputs_24_with_digest<D: Digest32>`, and `construct_withdrawal_change_24_with_digest<D: Digest32>`. The existing host entry points delegate to those generic functions with `LegacyHashFn(HOST_HASH)`, which removes `sha2 0.11.0`'s `hybrid_array::ArraySize` generic associated type from the Aeneas-visible code path. A differential unit test verifies that `derive_identity_key_24_with_digest` matches `Sha256` across rejection boundaries and rejects `2^31 - 1`.
2. In `v2-browser-wallet/src/local_payment_v2.rs`, we extracted `assemble_withdrawal_public_24`, `assemble_transfer_public_24`, `assemble_and_hash_request_24_with_digest<D: Digest32>`, and `check_carrier_digest_24`, and replaced the direct `sha2::Sha256` call inside `prepare_24` with `LegacyHashFn(HOST_HASH)` while keeping every `V2-PIN-5R4` canonicality guard and `V2-PIN-5R5` `pure::*` call intact.
3. In `v2-browser-wallet/src/browser_payment_v2.rs`, we extracted `PublicationError24`, `Publication24`, `Prover24`, `push_slice`, and `prove_payment_for_publication_24_with_digest<P: Prover24, D: Digest32>`. The WebAssembly entry point `BrowserPayment::new` delegates to `prove_payment_for_publication_24_with_digest` with `BrowserNonceProver { parallel }` and `LegacyHashFn(HOST_HASH)`, matching the structure of V1 `browser_prover::prove_payment_for_publication_with_digest`.

All 124 non-client `pin7` files, all 7 unchanged `V2-PIN-5` Aeneas prover source inputs, 5 of 6 `xclient/candidate.sha256` files, and 43 of 46 `pin11/folded-client.sha256` files remain byte-identical. Clean SBF v3 rebuilds on `BUILD_HOST` reproduced the exact `V2-PIN-5` verifier and pool ELFs (`72256713...`, 1,761,064 bytes; `48502802...`, 505,272 bytes, **measured**), while `v2_browser_wallet.js` (`2717c071...`, 50,799 bytes) and all four `v2-wallet-service` binaries remained byte-identical to `V2-PIN-5R5` (**measured**).

## Before and after comparison (`AspisV2Wrap` versus `AspisV2Wrap2`)

| Property | Before (`AspisV2Wrap`, [WRAP.md](WRAP.md)) | After (`AspisV2Wrap2`, `V2-PIN-5R6`) | Kind |
|---|---|---|---|
| Emitted `Funs.lean` / `Types.lean` | 2,230 / 397 lines (168 Charon functions) | 4,210 / 460 lines (240 Charon functions) | Measured |
| `browser_payment_v2` publication wrapper | Excluded (`LegacyHashFn` arrow type blocked Aeneas) | Emitted transparently (`prove_payment_for_publication_24_with_digest`, `push_slice`) | Measured |
| `local_payment_v2` pure assembly | Excluded (`sha2 0.11.0` GAT blocked Charon) | Emitted transparently (`assemble_*`, `assemble_and_hash_request_24_with_digest`, `check_carrier_digest_24`) | Measured |
| Seven Poseidon2-24 functions | 7 external axioms in `AspisV2Wrap/FunsExternal.lean` | Emitted directly; proved equal to `AspisV2Client` and pinned Pool/sponge specs | Proved |
| `hash_to_digest24` / identity key derivation | 1 external axiom (`note_format_v2.hash_to_digest24`) | Emitted directly (`identity_block_24`, `derive_identity_key_24_with_digest`); canonicality proved for arbitrary `Digest32` | Proved |
| New axioms introduced in `TypesExternal` / `FunsExternal` | 8 external axioms | 0 new axioms (every boundary forwards to pinned `AspisV2` `323ccaad` or `AspisV2Prover` `6dd16b61`) | Measured / Proved |
| End-to-end browser campaign privacy theorem | Open (pure retry model only) | Proved unconditionally for framed payloads (`privacy_browser_v2_rel2_framed`) and with live random-oracle `roDigest32` (`privacy_browser_v2_rel2`, `privacy_browser_v2_rel2_ro`) | Proved |

## Discharging the eight external axioms (`Wrap2Step3.lean`)

The extraction script [`wrap2/emit_v2_wrap2.sh`](wrap2/emit_v2_wrap2.sh) runs the pinned Charon (`57aa2359...`), `charon-driver` (`6a6552bc...`), and Aeneas (`230ee9f0...`) binaries against unmodified `V2-PIN-5R6` `v2-browser-wallet` with `--cfg=target_arch="wasm32"`, including `aspis_statement::poseidon24`, `aspis_statement::pool_v1::f5w24_types`, `aspis_statement::spend::VALUE_LIMIT`, `aspis_core::field`, and `aspis_core::digest::Digest32`. Charon succeeded with `has_errors = false` (240 functions, path-normalised LLBC `68fccf58c05ede9f7b03ee5953ce2e42ffda0597293605adbc114aba52a58969`, **measured**). Aeneas succeeded with `-abort-on-error` and emitted zero `sorry`, `axiom`, or `opaque` tokens and zero host path leaks (**measured**).

The hand-wired external modules [`wrap2/AspisV2Wrap2/TypesExternal.lean`](wrap2/AspisV2Wrap2/TypesExternal.lean) and [`wrap2/AspisV2Wrap2/FunsExternal.lean`](wrap2/AspisV2Wrap2/FunsExternal.lean) introduce zero axioms. They re-export `Trace24`, `getrandom_2.{Error, fill}`, and both `zeroize` declarations from pinned `V2-PIN-5` `AspisV2Prover` (`6dd16b61`), and forward `Slice.Insts.CoreCmpPartialEqArray.{eq, ne}`, `GEOMETRY_BYTES`, `OFF_GEOMETRY`, and `verify_unobserved` (instantiated with `slices := none`) directly to pinned `V2-PIN-5` `AspisV2` (`323ccaad`).

In [`wrap2/Wrap2Step3.lean`](wrap2/Wrap2Step3.lean), we discharge all eight external axioms from `AspisV2Wrap` and prove specifications for the newly emitted pure wrapper entry points (**proved**).

First, the twelve emitted `AspisV2Wrap2.aspis_statement.poseidon24.*` functions are definitionally equal to their counterparts in `AspisV2Client` (`dd53cea7`). Rewriting through those equalities yields `wrap2_pair_leaf_compress_24_spec` (exact equality with pinned `AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool`), `wrap2_derive_owner_key_24_spec`, `wrap2_derive_nullifier_24_spec`, `wrap2_derive_output_salts_24_spec` (Option D1 parallel squeezes), `wrap2_is_valid_deposit_position_24_spec`, `wrap2_derive_deposit_salt_24_spec`, and `wrap2_note_commitment_24_spec`. All seven depend solely on `[propext, Classical.choice, Quot.sound]`.

Second, `identity_block_24_spec` establishes the exact three-slice query `[IDENTITY_KEY_24_DOMAIN, ctr_le4, account_seed]` passed to the caller's `Digest32` provider, and `derive_identity_key_24_with_digest_canonical` proves partial correctness by partial-fixpoint induction over the nested Aeneas `ITree` loops (`loop_invariant` via `ITree.csup_ret_mem`): every terminating output satisfies `DigestCanonical` (`out[j] < 2^31 - 1` for all `0 ≤ j < 10`), depending only on standard axioms plus the pinned `zeroize` declarations (termination and uniformity are not proved in `Wrap2Step3.lean`).

Third, `assemble_withdrawal_public_24_spec`, `assemble_transfer_public_24_spec`, `assemble_and_hash_request_24_with_digest_ok_spec`, `check_carrier_digest_24_iff`, `push_slice_spec`, `wrap2_proof_bytes_eq` (`PROOF_BYTES = ok 65372#usize`), `prove_payment_for_publication_24_{prover_err, bad_len, verify_err, ok_spec}`, `proof_of_expectedRelayBody`, and `client_wallet_driver_non_s2` establish fail-closed error handling and exact `AS2REL01` payload byte layout (`8 + 429 + 848 + 65372 + 4 + 2 + carrier.len`), independent of private prover `_ranks`.

## Browser wrapper privacy composition (`Rel2RelBrowserV2.lean`)

In [`wrap2/Rel2RelBrowserV2.lean`](wrap2/Rel2RelBrowserV2.lean), we compose the unmodified emitted wrapper `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest` directly with the durable-storage multi-attempt `AspisV2Client` and `AspisV2Prover` runtime (`V2.Coupling.Fifteen.submittedComparison`) via `proverOfRetry5`.

An audit of the first draft (`022150a41a9`) caught a vacuity defect in its helper structure `Wrap2PaymentReady`: its field `hproof_ok` quantified over every `proof : alloc.vec.Vec Std.U8`, so instantiating `proof` with an empty vector implied `0 = 65372` (`False`). We removed `Wrap2PaymentReady` completely and replaced it with two stronger, non-vacuous formulations (**proved**).

1. `V2.Wrap2.privacy_browser_v2_rel2_framed` is **unconditional on the browser wrapper** (zero wrapper hypotheses) and exposes the complete `AS2REL01` framed `Publication24.body` (dropping private `_ranks`). We define the pure public post-processor `publicPublish24`, which takes a `Wire.Result` and runs the exact post-prover steps of `prove_payment_for_publication_24_with_digest` (checking `proof.length = 65372`, calling pinned `AspisV2` `verify_unobserved`, encoding `req` and `candidate_afterstate`, checking `carrier.len ≤ 65535`, and assembling the `AS2REL01` payload). Theorem `observeWrap2Framed_eq_publicPublish24` proves pointwise equality for every `Retry5.Output`, lifting via `emittedWrap2FramedDrive_eq_clientDrive` to bound the total variation distance between the unmodified emitted wrapper (`emittedWrap2FramedDrive`) and the identically framed simulator by `620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)` over `nMax = 2^20` payments and `r ≤ rMax = 2^40` random-oracle queries. Because `compileBrowserClient` feeds `simulation e keys pay client` (which does not share the real execution's `H x z`), its `digest : K → HD` parameter is independent of the live random oracle `H x z`, and `other` is fixed to `fun _ => .failedSeed`.
2. `V2.Wrap2.privacy_browser_v2_rel2` and its random-oracle corollary `V2.Wrap2.privacy_browser_v2_rel2_ro` wire the wrapper's `Digest32` provider to the live random oracle `H x z` (with `roDigest32` forwarding `H x z` through `toVerifierDigest32` straight into pinned `AspisV2` `verify_unobserved`). Instead of quantifying over arbitrary byte vectors, `Wrap2ReceiptPasses` constrains only the actual receipt `o = (Client.receipt Hx Bx j s d plan).out` returned by the prover on each payment, requiring that `req` and `candidate_afterstate` encode, `carrier.len ≤ 65535`, and whenever `o = .ok (.Ok (proof, ranks, attempt))` with `attempt.val < 8`, that produced `proof` has length 65,372 bytes and passes `verify_unobserved`. In `privacy_browser_v2_rel2` and `privacy_browser_v2_rel2_ro`, `observeWrap2` projects out only `(attempt, (pub.body.val.drop 1285).take 65372)`, so header, request, afterstate, hints, and carrier bytes are excluded from the observer's view. Theorem `wrap2ReceiptPasses_satisfiable` demonstrates non-contradiction on an encodable failure receipt (`o := .ok (.Err .AttemptsExhausted)`, taking `henc` and `hafter` as hypotheses and setting `carrier` to the empty slice); that witness discharges the honest-proof `verify_unobserved` conjunct vacuously rather than testing it on a succeeding proof under `roDigest32`.
3. `V2.Wrap2.privacy_browser_v2_rel2_bound_lt_2_neg_130` proves `(620901 : ℝ) / 10^45 + 1 / 2^211 < 1 / 2^130` (`> 130.24` bits for the simulator plus durable-storage term).

### Remaining premises and obligations

The unconditional framed theorem `privacy_browser_v2_rel2_framed` introduces no wrapper hypotheses beyond the premises inherited from `V2.Coupling.Fifteen.submittedComparison` (`docs/v2-128/clientproof4/SubmittedBound15.lean`), while `privacy_browser_v2_rel2` and `privacy_browser_v2_rel2_ro` add the per-receipt completeness predicate `Wrap2ReceiptPasses` (under the trade-off above: full framed body with `H`-independent `digest` versus live `roDigest32` with proof-slice projection). From `submittedComparison`, all three theorems retain the `discrepancy` term bounding divergence between the concrete Rust prover and the idealised multi-attempt model under `SharedLoPoints`, the durable OPFS storage contract `Store.DurableStorage`, the worker-schedule and suffix hypotheses (`published`, `after`, `jobs`, `suffix`), and the random-oracle model for `SHA-256`. Outside the browser wrapper theorem, establishing the overall Aspis V2 target of more than 128 bits of classical attack-work security without grinding requires closing the remaining soundness and prover-refinement obligations tracked in `docs/v2-128/` (including discharging the `discrepancy` term and connecting the remaining browser entry path: `BrowserPayment::new`, `LegacyHashFn(HOST_HASH)`, `prepare_24`, `Bridge24`, and the parallel `sweep` callback).

## Measured receipts and `#print axioms` audit

All builds, tests, suites, parity runs, extractions, and Lean checks ran on `BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with swap disabled, release builds only, `-j3` for Cargo, and `-j1 -M7000` for Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`). All measured receipts are stored in `docs/v2-128/pin12/` and `docs/v2-128/wrap2/receipts/`.

### `V2-PIN-5R6` builds, wallet suites, and parity (`docs/v2-128/pin12/runs.tsv`)

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Measured result |
|---|---:|---:|---:|---:|---|
| `pool-sbf` | 0 | 38.88 | 640,400 | 0 | `aspis_pool.so` 505,272 B, `48502802...` (identical to `V2-PIN-5`) |
| `verifier-sbf` | 0 | 28.54 | 637,336 | 0 | `aspis_r1_cost_probe_program.so` 1,761,064 B, `72256713...` (identical to `V2-PIN-5`) |
| `service` | 0 | 61.98 | 544,596 | 0 | All 4 binaries byte-identical to `V2-PIN-5R5` |
| `client-cli` / `client-wasm` / `client-bind` | 0 | 30.47 / 65.30 / 0.09 | 638,772 | 0 | `v2_browser_wallet.js` 50,799 B (`2717c071...`, identical to `R4`/`R5`) |
| `v2-browser-wallet` (Rust unit) | 0 | 1.94 | 305,368 | 0 | 18/18 PASS (including `derive_identity_key_with_digest_matches_sha2_and_rejects_p`) |
| `node` (JS unit) | 0 | 5.06 | 161,916 | 0 | 22/22 PASS |
| `cli` (signed LiteSVM) | 0 | 32.61 | 42,568 | 0 | PASS, peak 1,260,415 CU (≤ 1,299,999), 6/6 negative checks PASS |
| `single` (1-thread browser LiteSVM) | 0 | 121.22 | 97,852 | 0 | PASS, peak 1,265,542 CU, 40/40 receipts 0 leaks, 176/176 txs 0 pubkey leaks |
| `parallel` (8-thread browser LiteSVM) | 0 | 89.93 | 101,000 | 0 | PASS, peak 1,260,803 CU, 40/40 receipts 0 leaks, 176/176 txs 0 pubkey leaks |
| `parity` (CLI + Chromium 1/2/4/8 threads) | 0 | 29.38 | 90,348 | 0 | 65,372 B proof `0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1` (7,346.4 / 4,799.71 / 3,216.03 / 2,719.45 ms) |

### Extraction and Lean verification (`docs/v2-128/wrap2/receipts/runs.tsv`)

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 |
|---|---:|---:|---:|---:|---|
| `charon` (`v2-browser-wallet`, warm) | 0 | 2.40 | 380,888 | 0 | LLBC norm `68fccf58...` (240 functions, `has_errors = false`) |
| `aeneas` (`AspisV2Wrap2`) | 0 | 8.27 | 736,384 | 0 | `Funs.lean` `2465b055...`, `Types.lean` `8e76b20a...` |
| `AspisV2Wrap2/TypesExternal` | 0 | 0.73 | 1,485,656 | 0 | `d2ab53916dd4ddb360ef2f0680924cf97d257ffdf479f799362080d3f49a924c` |
| `AspisV2Wrap2/Types` | 0 | 1.09 | 1,546,536 | 0 | `8e76b20a5014a512bac262221d1d3b99f9e50674cac28bc60197339a4ab3dab8` |
| `AspisV2Wrap2/FunsExternal` | 0 | 0.79 | 1,523,112 | 0 | `874b8ad1633d3a7cfa101b8da94bd4f3baeff75a016876a32e03ec4b1e40b408` |
| `AspisV2Wrap2/Funs` | 0 | 3.33 | 1,716,888 | 0 | `2465b0554ff23eb50f61afebc79d865bb2dd4e1d1469eaddcd2370f91e0a3ff1` |
| `Wrap2Step3` | 0 | 3.78 | 4,745,624 | 0 | `dc6752d7a159e68d968aaa762dead1267fcc4275e1718aa8305bd9594d8a3671` |
| `Rel2RelBrowserV2` | 0 | 5.47 | 4,820,140 | 0 | `6f482ffcf0fc92aff79cf1a4f90d9f4f0b8d58f55b570f7b81edfe00ab5568cb` |
| `Wrap2Audit` (`#print axioms`) | 0 | 1.47 | 4,716,624 | 0 | `6fa178351c2ac772aaf006e1f20865212f03bdb0976ba37d37e7166bfc5935ef` |

### `#print axioms` audit (`docs/v2-128/wrap2/receipts/axioms.txt`)

`Wrap2Audit.lean` prints the axiom dependencies of all 32 exported theorems in `V2.Wrap2`:

- Zero `sorryAx` and zero of the eight prior `AspisV2Wrap` external axioms appear anywhere in `receipts/axioms.txt`.
- All seven discharged Poseidon2-24 specifications (`wrap2_pair_leaf_compress_24_spec`, `wrap2_derive_owner_key_24_spec`, `wrap2_derive_nullifier_24_spec`, `wrap2_derive_output_salts_24_spec`, `wrap2_is_valid_deposit_position_24_spec`, `wrap2_derive_deposit_salt_24_spec`, `wrap2_note_commitment_24_spec`), `identity_block_24_spec`, `assemble_withdrawal_public_24_spec`, `assemble_transfer_public_24_spec`, `assemble_and_hash_request_24_with_digest_ok_spec`, `check_carrier_digest_24_iff`, `push_slice_spec`, `wrap2_proof_bytes_eq`, `proof_of_expectedRelayBody`, `ofBytes_bytes`, and `privacy_browser_v2_rel2_bound_lt_2_neg_130` depend solely on `[propext, Classical.choice, Quot.sound]` (or `[propext, Quot.sound]`).
- `derive_identity_key_24_with_digest_canonical` depends on `[propext, Classical.choice, Quot.sound, Array.Insts.ZeroizeZeroize.zeroize, zeroize.Zeroize.Blanket.zeroize]`.
- `prove_payment_for_publication_24_{prover_err, bad_len, verify_err, ok_spec}`, `wrap2ReceiptPasses_satisfiable`, `observeWrap2Framed_eq_publicPublish24`, `observeWrap2_eq_observe`, `emittedWrap2Drive_eq_clientDrive`, and `emittedWrap2FramedDrive_eq_clientDrive` depend on `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]` (from pinned `AspisV2` `verify_unobserved`).
- `V2.Wrap2.privacy_browser_v2_rel2_framed`, `V2.Wrap2.privacy_browser_v2_rel2`, and `V2.Wrap2.privacy_browser_v2_rel2_ro` depend on `[propext, Classical.choice, Quot.sound]` plus only the already-pinned `V2-PIN-5` (`AspisV2` / `AspisV2Prover`) and `V2-PIN-5R5` (`AspisV2Client`) Rust standard library external declarations inherited from `SubmittedBound15`, with zero new axioms from `AspisV2Wrap2`.

## Where this comes from

All sources, extraction scripts, Lean proofs, and receipts live on branch `v2-128-wrap2` under `v2-browser-wallet/src/`, `docs/v2-128/pin12/`, `docs/v2-128/pin_check12.sh`, and `docs/v2-128/wrap2/`. Run `bash docs/v2-128/pin_check12.sh .` to verify all 10 `V2-PIN-5R6` integrity checks (including `pin_check5.sh` 38/38 and the unchanged portions of `pin_check11.sh`). Run `bash docs/v2-128/wrap2/emit_v2_wrap2.sh` to regenerate `raw/AspisV2Wrap2/`, and `bash docs/v2-128/wrap2/check.sh` against read-only `V2-PIN-5` and `clientproof4` libraries in a fresh object directory to replay all seven Lean modules and the `#print axioms` audit. All scratch build directories created on `BUILD_HOST` were deleted after collecting the receipts.
