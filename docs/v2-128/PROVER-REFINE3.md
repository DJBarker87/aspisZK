# V2 prover refinement, third pass

This pass continues prover refinement after [PROVER-REFINE2.md](PROVER-REFINE2.md) and its referee report ([REFEREE-PROVER-REFINE2.md](REFEREE-PROVER-REFINE2.md), verdict ACCEPT-WITH-SCOPE). All new Lean modules, scripts and receipts live in [prover-refine3/](prover-refine3/); the files in `prover-refine/` and `prover-refine2/` are unchanged. Every proof targets V2-PIN-1 ([V2-PIN.md](V2-PIN.md)) directly against the pinned prover translation `AspisV2Prover/Funs.lean` (`4dced9af`), importing the compiled `prover-refine2` and Lean 4.36 privacy libraries rather than restating any prover function. Running `bash docs/v2-128/pin_check.sh .` passed all 28 checks with zero failures before and after the proof work.

Target not yet established for the overall V2 objective of more than 128 bits of classical security without grinding within 1,300,000 CU for verification plus settlement in one Solana transaction. This pass closes the five prover-side refinement goals prioritised after Pass 2: the full 133-link copy-helper loop (`build_copy_helper_f5w24`), the full 8,250-cell `TRACE-NOISE` loop and exact running-counter random-oracle transport, the error-variant classification and unreachability results, the lazy-versus-eager private-coin derivation equivalence and `SharedLoPoints` setup proofs, and the per-attempt nonce-store and `prove_f5w24_attempt` prefix through `commit_c1_f5` and the `commit_helpers` copy-helper wiring. Whole-body refinement of the remainder of `prove_f5w24_attempt` (inside `commit_c1_f5`, the rest of `commit_helpers`, `commit_c2_f5`, `prove_sumcheck_f5`, `prove_opening`, circle LDE, folding, rank guards and certificate wire assembly) remains open in A5d, and soundness, verifier refinement, concrete circle geometry and single-transaction settlement lie outside this pass.

## 1. Full 133-link copy helper (`build_copy_helper_f5w24` computes `rustActOf`)

Pass 2 removed the LogUp denominator-pole charge on the mathematical model by replacing `honestActOf` with `rustActOf` (`LogUpPole.lean`), leaving unproved that the Rust prover computes `rustActOf`. In Pass 3, [QuinticArith.lean](prover-refine3/QuinticArith.lean) first refines the quintic extension field `Quintic` (`F = M31[u]/(u^5 - 2)`) directly against `AspisV2Prover/Funs.lean`: `f_from_m31`, `f_add`, `f_sub`, `f_mul_m31`, `f_mul`, `f_zero_test`, `f_zero_iff`, `f_ne_zero` and `f_try_inv` (using the exact norm-inverse formula in `Quintic.try_inv`) depend only on standard axioms `[propext, Classical.choice, Quot.sound]`.

[CopyHelperRefine.lean](prover-refine3/CopyHelperRefine.lean) then refines the full body of `build_copy_helper_f5w24` directly against `AspisV2Prover/Funs.lean`:

1. `powers_loop_refines` proves that `build_copy_helper_f5w24_loop0` fills `powers[k] = lambda^(k+1)` for `k = 0..23`.
2. `endpoint_closure_refines` proves that `build_copy_helper_f5w24.closure` evaluates all thirteen copy-endpoint patterns (`pat_at` and `slice_sum`) equal to `Payment.pattern`.
3. `copy_links_24_all_match_edges` and `link_weight_24_refines` prove that all 133 static entries of `COPY_LINKS_24` match `Payment.edges` and that `link_weight_24` matches `Payment.enabled` for both `PrivateTransfer` and `Withdrawal`.
4. `build_copy_helper_f5w24_refines` and `build_copy_helper_f5w24_computes_rustActOf` prove over the full 133-link loop (`build_copy_helper_f5w24_loop1`) that for any canonical trace state refining `Payment.base (realTrace t x 0)` and every canonical challenge pair `(lam1, chi1), (lam2, chi2)` (including denominator poles where `chi = p_ep` or `chi = c_ep`), the two Rust helper columns agree identically with `rustActOf` on all 414 active entries, assuming only `ArrayIntoIterSpec CopyLink24 133#usize` for the opaque `[CopyLink24; 133]::into_iter` iterator.
5. `add_padding_refines` refines `f5w24_prover.add_padding` over all 1,024 rows to pointwise quintic addition.

Together with `validPayment_of_valid_rustSkipOnPole` and `ownerPrivacy130_rustSkipOnPole`, this connects the model's `rustActOf` directly to `build_copy_helper_f5w24` in the translated Rust prover, closing the code gap identified in F1 of [REFEREE-PROVER-REFINE2.md](REFEREE-PROVER-REFINE2.md).

## 2. Full 8,250-cell `TRACE-NOISE` loop and exact running-counter RO transport

[TraceNoiseFull.lean](prover-refine3/TraceNoiseFull.lean) refines the full outer loop of `apply_hiding_noise_24` and removes the Pass 2 loose `2^(-248)` counter-shift term by proving exact `TV = 0` random-oracle transport:

1. `active_row_masks_24_eq_active` and `freeCount_total_8250` prove that `ACTIVE_ROW_MASKS_24` matches `Payment.active` across all 1,024 rows and that the 27-column by 1,023-row free-cell count totals exactly 8,250.
2. `draw_matches_rustRunningStep` refines `apply_hiding_noise_24.draw` (both its 8-word digest scan and its counter increment) to a single step of `rustRunningSeq`, which consumes either one or two sequential counter blocks per accepted `M31` draw.
3. `apply_hiding_noise_24_full_refines` and `apply_hiding_noise_24_eq_freeMap` prove that the full 27-column by 1,023-row loop plus row-1023 balancing in `apply_hiding_noise_24` equals `t + Concrete.freeMap x` (`P6/Noise.lean`) on every cell `(c, r)` of the 27-by-1,024 trace, with inactive-row sum zero in every column.
4. `rustRunning2Block_pmf_eq_modelPairs` proves that under a uniform random oracle over 16,500 blocks, the output distribution of the 2-block-capped running-counter tape `rustRunningTape 8250 16500` is **identically equal** (`TV = 0`) to the model's fixed disjoint-pair tape `modelPairsTape 8250 16500` (each cell `j` reading blocks `{2j, 2j+1}`). The proof inductively couples the stream using an explicit block-index permutation (`rustRunning2Block_perm_eq_modelPairs`), because every distinct counter block is fresh and independent under the random oracle.
5. `rustRunning_keys_in_expanders` proves that every counter value `c < 16500` hashes a key in `P9.Expanders.blockKey`, and `rustRunning2Block_none_le` proves that the probability that any of the 8,250 cells fails to find an `M31` element within two blocks is at most `8250 / 2^496`.
6. `a2_campaign_bound_with_exact_transport` and `SummaryAndNonVacuity.a2_exact_transport_below_enclosure` prove (with standard axioms `[propext, Classical.choice, Quot.sound]` only) that adding the `2^(-496)` two-block coupling tail across `2^20` payments and 8 attempts keeps the campaign bound strictly below the `P14/Owner.lean` upper enclosure `620901 / 10^45 < dy 130`.

All ten `#print axioms` declarations in `TraceNoiseFull.lean` depend only on `[propext, Classical.choice, Quot.sound]`, with zero opaque extern axioms.

## 3. Error-variant classification and unreachability (A1)

[ErrorSurface.lean](prover-refine3/ErrorSurface.lean) classifies all eleven constructors of `verifier.Error` into `Wire.Result` (`error_surface_total_on_model_outcomes`) and proves the reachable and unreachable subsets directly against `AspisV2Prover/Funs.lean`:

1. `retryScheduleSpec_never_rejected` and `retryScheduleSpec_err_from_attempt_or_exhausted` prove that `prove_f5w24_with_master_seed` never returns `Err Error.Rejected` and returns an error only if an attempt returns `Transcript`, `Semantic`, `Allocation`, `Merkle` or `Query`, or all 8 attempts fail with a retryable error (`AttemptsExhausted`).
2. `prove_f5w24_with_ranks_never_rejected_or_entropy` proves that under `HostOracle O`, `U32ReverseBitsSpec` and `GetRandomOkSpec`, `prove_f5w24_with_ranks` never returns `Err Error.Rejected` or `Err Error.Entropy` (assuming individual attempts do not return `Entropy`).
3. `derive_f5_column_semantic_iff_failedSeed` proves that `derive_f5_column` returns `Err Error.Semantic` if and only if some row `j < 1024` double-rejects (`colRowDraw = none`), mapping faithfully to `Wire.Result.failedSeed`.
4. `encode_record_f5_ok` proves that `encode_record_f5` never returns `Err Error.Semantic` on any valid transcript row `0..27` with matching payload length; in `AttemptRefine.lean`, `absorb_sample_refines` and `empty_rows_ok` extend this to `commit_helpers.absorb_sample` and `commit_helpers.empty_rows` (discharging the structural `Semantic` return at line 39032 of `Funs.lean`).
5. `slot_nodes_values` (`[347, 347, 307]`) and `append_slot_ok` prove that `append_slot` never returns `Err Error.Merkle` whenever the encoded proof buffer fits within `32 * cap` bytes.
6. `fibre_count_eq` (`2^21 = 2,097,152`) and `fibre_index_new_ok` prove that `FibreIndex::new` never returns `Err Error.Query` for any query index below `2^21`.

The remaining structural error sites (`Allocation` from `Vec::try_reserve_exact`, and `Semantic` / `Merkle` / `Query` checks inside the unrefined tail of `prove_f5w24_attempt`) remain part of A5d.

## 4. Lazy-versus-eager private-coin derivation and `SharedLoPoints` setup (A3)

[LazyCoinsAndSetup.lean](prover-refine3/LazyCoinsAndSetup.lean) discharges both remaining A3 obligations outside A5d:

1. `shared_lo_points_new_ok`, `shared1024_ok` and `shared256_ok` refine `SharedLoPoints.new` directly against `AspisV2Prover/Funs.lean`, proving that both `SharedLoPoints.new STREAM_BLOCK` (`n = 1024`) and `SharedLoPoints.new SUBTREE_LEAVES` (`n = 256`) always return `Ok` with `.len = 1024` and `.len = 256` respectively, assuming only `U32ReverseBitsSpec` for the opaque `u32::reverse_bits` extern. `A3_retry_schedule_setup_discharged` eliminates the Pass 2 setup hypotheses `hs1024` and `hs256` from the retry-schedule theorem.
2. `lazy_eq_eager_private_coins` proves exact `TV = 0` `PMF` equality between lazy private-coin derivation (sampling a `P11.Draw` tape on demand for each payment attempt rather than pre-evaluating all `n` attempts upfront) and the eager `Priv.P12.Wire.real` distribution (`Secret.real`), depending only on `[propext, Classical.choice, Quot.sound]`.

## 5. Per-attempt nonce store, `prove_f5w24_attempt` prefix and `commit_helpers` wiring (A4, A5d part 2)

[AttemptRefine.lean](prover-refine3/AttemptRefine.lean) refines the full prefix of `prove_f5w24_attempt` (lines 39665–39932 of `AspisV2Prover/Funs.lean`) through `commit_c1_f5` and into `commit_helpers`:

1. `deterministic_spend_fixture_ok`, `reserve_and_build_fresh_store_ok` and `derive_pool_v1_leaf_salt_refines` prove directly inside `prove_f5w24_attempt` that every attempt creates a fresh `InMemoryStateOnlyMaskNonceStore::default()`, reserves `(statement_digest, mask_nonce)` once (succeeding unconditionally under `FreshBTreeSetInsertSpec` and `ZeroizingSpec`), immediately discards both the updated nonce store and the unused `StateOnlyMaskMaterial`, and derives the three domain-separated leaf salts (`tree_tag = 126` for `TRACE-NOISE`, `127` for helper and `D` padding, `125` for Merkle leaf-salt roots) matching `Priv.P7.Seeds` (`Forest.domain`) and `Priv.P8.Derivation` byte for byte. This closes the A4 in-body obligation from Pass 2.
2. `inactive_sum_f_refines`, `derive_balanced_d_loop_finds_inactive`, `derive_balanced_d_refines` and `derive_balanced_h_padding_refines` prove that `derive_balanced_d` finds spare inactive row `13` (mapped from `j = 832`) and balances `D` to inactive sum zero, while `derive_balanced_h_padding` zeroes every active row (`isActiveMask24 r = true → absF pad[r] = 0`) and balances its inactive sum to zero, returning `Err Error.Semantic` if and only if `derive_f5_column` double-rejects.
3. `variant_row_s2_refines` (`= Payment.swapDigits`), `variant_coefficients_s2_refines`, `trace24_clone_refines`, `trace24_base_column_array_refines` and `prove_f5w24_attempt_loop_refines` refine the 5-iteration base-4 digit permutation loop and the 27-column loop extracting `base_rows1` and `base_coeffs1` from the noised trace.
4. `prove_f5w24_attempt_refines_to_commit_helpers` chains all of these steps directly on `f5w24_prover.prove_f5w24_attempt` through `derive_salt_seed` (`C1_TAG`, `C2_TAG`, `114#u8`), `commit_c1_f5` and delegation to `commit_helpers`.
5. `commit_helpers_padded_helpers_eq_rustActOf` composes `CopyHelperRefine.build_copy_helper_f5w24_computes_rustActOf`, `add_padding_refines` and the active-zero property of `h1_pad_rows` and `h2_pad_rows` to prove that the padded helper columns passed into `commit_c2_f5` equal `rustActOf` on all 414 active entries for every challenge, including denominator poles.

## 6. Campaign privacy at 2^20 payments and non-vacuity on a real payment

With exact `TV = 0` running-counter transport proved in `TraceNoiseFull.lean`, the Pass 2 loose `2^(-248)` counter-shift term is no longer needed. Only the `2^(-496)` two-block coupling tail remains outside `campaignBound`:

| Term (`n = k = p = 2^20`, `q = 2^96`) | Computed/proved value | Treatment |
|---|---:|---|
| Proved campaign bound, `Strict.loss` included | `[6.20900384e-40, 6.20900413e-40]` (`130.242762` bits, computed/proved) | Proved in `P14/Owner.lean` |
| LogUp pole difference | `0` | Removed (`rustActOf` proved equal to `build_copy_helper_f5w24` in `CopyHelperRefine.lean`) |
| `TRACE-NOISE` running-counter shift | `0` | Removed (`TV = 0` transport proved in `rustRunning2Block_pmf_eq_modelPairs`) |
| `TRACE-NOISE` 2-block coupling tail, `2^20 * 8 * 8250 / 2^496` | `3.3827e-139` (`459.99` bits, computed) | Charged simultaneously; `a2_exact_transport_below_enclosure` proves sum `< 620901 / 10^45 < dy 130` |
| Total | `< 620901 / 10^45` (`130.242762` bits, computed/proved) | Model bound with `rustActOf`; full transfer still awaits the remainder of A5d |

Had the pole difference been charged instead, the bound would fall to `127.68` bits (`127.677675` bits, computed) at one helper and one attempt and to `123.93` bits (`123.926498` bits, computed) at two helpers and eight attempts.

To close finding F3 of [REFEREE-PROVER-REFINE2.md](REFEREE-PROVER-REFINE2.md), [SummaryAndNonVacuity.lean](prover-refine3/SummaryAndNonVacuity.lean) instantiates the privacy theorems on the real P15 withdrawal payment `wRustWitness` (`amount = 100`, `fee = 37`, `asset = 1`) using two non-constant `Wire.Result`-outputting clients rather than a constant-output client:

- `nonvacuous_onePayment_rustSkipOnPole` runs `onePaymentClient` (which queries the random oracle and returns the serialised `Wire.Result`) under `campaignPrivacy_rustSkipOnPole`, depending only on `[propext, Classical.choice, Quot.sound]`.
- `nonvacuous_ownerPrivacy130_realOutput` runs `ownerRealOutputClient` (which performs `2^20` payments and outputs the actual `Wire.Result` of the final payment) under `ownerPrivacy130_rustSkipOnPole`, depending only on `[propext, Classical.choice, Quot.sound]`.
- `prover_refine3_integrated_soundness_bridge` bundles `build_copy_helper_f5w24_computes_rustActOf`, `rustRunning2Block_pmf_eq_modelPairs`, `rustRunning2Block_none_le`, `a2_exact_transport_below_enclosure`, `nonvacuous_onePayment_rustSkipOnPole` and `nonvacuous_ownerPrivacy130_realOutput` in one theorem.

## 7. Updated per-assumption table and exact Lean text of remaining premises

Every remaining premise below is either a specification of an external Rust standard-library or third-party function left opaque by Aeneas (`AspisV2Prover/FunsExternal.lean`), an operational property of the OS or caller, or the browser WASM SIMD128 kernel equivalence. None implies its conclusion, and all are jointly satisfiable on the real system.

| Assumption | Pass-3 headline theorems | Proved in Pass 2 + Pass 3 | Remaining premises (exact Lean text or operational statement) | Open Lean obligations | Status |
|---|---|---|---|---|---|
| **A1** Result surface & CSPRNG entropy | `ErrorSurface.prove_f5w24_with_ranks_never_rejected_or_entropy`, `derive_f5_column_semantic_iff_failedSeed`, `encode_record_f5_ok`, `append_slot_ok`, `fibre_index_new_ok`, `error_surface_total_on_model_outcomes`; `AttemptRefine.absorb_sample_refines`, `empty_rows_ok` | All 11 `verifier.Error` constructors classified into `Wire.Result`; `Rejected` unreachable from retry schedule; `Entropy` unreachable under `GetRandomOkSpec`; `derive_f5_column` returns `Semantic` iff a row double-rejects (`failedSeed`); `encode_record_f5`, `absorb_sample`, `empty_rows` never return `Semantic` on valid rows; `append_slot` never returns `Merkle` within slot capacity; `FibreIndex::new` never returns `Query` below `2^21`. | `HostOracle O`, `ArrayLtU64Spec`, `U32ReverseBitsSpec`, `GetRandomOkSpec s_out` (exact text below); operational: OS `getrandom` supplies 32 uniform bytes per payment, caller strips `(ranks, attempt)` and keeps error variants and timing private. | `Allocation` (`try_reserve_exact`) and structural `Semantic` / `Merkle` / `Query` checks inside the unrefined tail of `prove_f5w24_attempt` (part of A5d). | **Classified & prefix proved; attempt tail in A5d** |
| **A2** `TRACE-NOISE` window & counter schedule | `TraceNoiseFull.apply_hiding_noise_24_full_refines`, `apply_hiding_noise_24_eq_freeMap`, `rustRunning2Block_pmf_eq_modelPairs`, `rustRunning2Block_none_le`, `a2_campaign_bound_with_exact_transport`; `SummaryAndNonVacuity.a2_exact_transport_below_enclosure` | Full 27-col × 1,023-row loop + row-1023 balancing equals `t + Concrete.freeMap x`; exact `TV = 0` RO transport from Rust's running counter to fixed disjoint pairs `{2j, 2j+1}`; 2-block failure probability `≤ 8250 / 2^496`; combined bound strictly `< 620901 / 10^45 < dy 130` (`130.242762` bits). | `DigestSpec inst hash O` (exact text below; derived for `Host` from `HostOracle O`); operational: local timing of rejected `M31` draws is not observable. | None (A2 closed; wired directly into `prove_f5w24_attempt_refines_to_commit_helpers`). | **Closed in Lean; operational timing premise** |
| **A3** Eager vs lazy 8-attempt derivation & setup | `LazyCoinsAndSetup.shared_lo_points_new_ok`, `shared1024_ok`, `shared256_ok`, `A3_retry_schedule_setup_discharged`, `lazy_eq_eager_private_coins` | `SharedLoPoints.new` discharged for `1024` and `256` (`hs1024`/`hs256` eliminated); exact `TV = 0` `PMF` equivalence of lazy vs eager private-coin derivation directly against `Priv.P11` / `Priv.P12.Wire` / `Secret.real`. | `HostOracle O`, `U32ReverseBitsSpec` (exact text below); operational: proving time (which grows with attempt index) is not observable. | Discharging `hattempt` with the full per-attempt refinement of `prove_f5w24_attempt` (this is A5d). | **Setup & lazy-coin equivalence closed; `hattempt` is A5d** |
| **A4** Per-attempt nonce store | `AttemptRefine.deterministic_spend_fixture_ok`, `reserve_and_build_fresh_store_ok`, `derive_pool_v1_leaf_salt_refines`, `prove_f5w24_attempt_refines_to_commit_helpers` | Proved directly inside `prove_f5w24_attempt` that each attempt builds `InMemoryStateOnlyMaskNonceStore::default()`, reserves `(stmt_digest, mask_nonce)` once, immediately drops the store and unused `StateOnlyMaskMaterial`, and derives leaf salts (`126`, `127`, `125`) matching `Forest.domain` and `P8.Derivation`. | `FreshBTreeSetInsertSpec`, `ZeroizingSpec`, `HostOracle O` (exact text below); operational: fresh per-payment `master_seed`, no cross-payment replay. | None inside the prover (in-body construction and discard closed in `AttemptRefine.lean`). | **In-body store closed; operational freshness premise** |
| **A5a** LogUp denominator poles | `CopyHelperRefine.copy_links_24_all_match_edges`, `link_weight_24_refines`, `build_copy_helper_f5w24_refines`, `build_copy_helper_f5w24_computes_rustActOf`, `add_padding_refines`; `AttemptRefine.commit_helpers_padded_helpers_eq_rustActOf` | Full 24-power loop, all 13 endpoint patterns, all 133 links of `COPY_LINKS_24`, skip-on-pole rule and `add_padding` proved directly against `AspisV2Prover/Funs.lean` to equal `rustActOf` on all 414 active entries for every challenge including poles. | `ArrayIntoIterSpec CopyLink24 133#usize` (exact text below); plus `IsRealMasked` from `campaignPrivacy`. | None for `build_copy_helper_f5w24` and `add_padding` (connecting downstream `commit_c2_f5` belongs to A5d). | **Closed in Lean (code link to `rustActOf` proved)** |
| **A5b** Host SHA-256 | `Assumptions.A5_logup_discharged_and_host_sha256_link` (Pass 2, unchanged) | Under `SingleOracle O`, `O = sha256Real`, constant-zero oracle rejected, host `salt_at`/`salt_into`, subtree reduction, leaf hashing and `TranscriptF5.new` evaluate `sha256Real`. | `SingleOracle O` (`HostOracle O`, `FastOracle O`, `O = sha256Real`; exact text below). | None inside the prover (`sha2` crate outside Charon translation). | **Named library premise** |
| **A5c** Browser WASM SIMD128 SHA-256 | Pass 2 `simd-diff/` differential tests (1,481,746 digests) + referee reproduction (60,170 digests) | Differential byte-identity across all 8 `pub` functions and precomputed midstates; Charon/Aeneas probe shows raw-pointer SIMD casts are untranslatable by pinned tools. | `BrowserSha256Equiv`: for every input satisfying call-site preconditions (`n % 4 == 0`, leaf buffer of `n` leaves, `start + n < 2^32`, and `buf.len() ≥ arity * next_len` for `reduce_binary_level_inplace` and `reduce_4ary_level_inplace`), every `pub` function of `speed_kernels.rs:522-1096` returns the same bytes as `speed_kernels.rs:1098-1252`. | Out of reach of pinned Charon/Aeneas tools. | **Explicit premise with test evidence** |
| **A5d** Whole-body attempt refinement | `AttemptRefine.prove_f5w24_attempt_refines_to_commit_helpers`, `commit_helpers_padded_helpers_eq_rustActOf` | Full prefix of `prove_f5w24_attempt` through `encode_public_bytes`, fixture secrets, fresh nonce store, leaf salts, `apply_hiding_noise_24`, `derive_balanced_d`, `derive_balanced_h_padding`, `Variant.coefficients S2`, `prove_f5w24_attempt_loop`, `derive_salt_seed`, `commit_c1_f5` call, `commit_helpers` delegation, `absorb_sample`/`empty_rows`, and padded `H1`/`H2` equal to `rustActOf`. | `BoxArray27InitSpec`, `RangeContainsUsizeSpec`, `ZeroizingSpec`, `FreshBTreeSetInsertSpec`, `ArrayIntoIterSpec CopyLink24 133#usize`, `ArrayLtU64Spec`, `DigestSpec` (exact text below). | **Open:** refining `commit_c1_f5`, the remainder of `commit_helpers`, `commit_c2_f5`, `prove_sumcheck_f5`, `prove_opening`, circle LDE, folding, query sampling, rank guards and final wire encoding to `Wire.real` and `Wire.encode`. | **Prefix proved; tail open** |

### Exact Lean text of every remaining external-library premise

Every opaque-extern premise assumed by Pass 2 or Pass 3 theorems is listed verbatim below:

```lean
-- ProverBase.lean (Pass 2)
def DigestSpec {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop :=
  (∀ parts, inst.digest hash parts = Result.ok (O (keyBytes parts))) ∧
  (∀ parts out, inst.digest_into hash parts out = Result.ok (O (keyBytes parts)))

def HostOracle (O : Bytes → Block) : Prop :=
  ∀ parts, aspis_prover.host_hashv parts = Result.ok (O (keyBytes parts))

def FastOracle (O : Bytes → Block) : Prop :=
  ∀ input : Slice U8, speed_kernels.sha256_fast.sha256 input = Result.ok (O (bytes input.val))

structure SingleOracle (O : Bytes → Block) : Prop where
  host : HostOracle O
  fast : FastOracle O
  isSha256 : O = sha256Real

-- MaskSampler.lean (Pass 2)
def ArrayLtU64Spec : Prop :=
  ∀ a b : Array U64 4#usize,
    Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64 a b =
      Result.ok (lex4U64 a b)

-- SeedDerivation.lean (Pass 2)
def FreshBTreeSetInsertSpec : Prop :=
  ∃ s0 : alloc.collections.btree.set.BTreeSet (Block × Block),
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default = Result.ok s0 ∧
    ∀ k : Block × Block, ∃ s1,
      alloc.collections.btree.set.BTreeSet.insert
        (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
          (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)) s0 k = Result.ok (true, s1)

-- CopyHelperRefine.lean (Pass 3)
def ArrayIntoIterSpec (T : Type) (N : Usize) : Prop :=
  ∃ rem : core.array.iter.IntoIter T N → List T,
    (∀ a : Array T N, ∃ it,
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = Result.ok it ∧
      rem it = a.val) ∧
    (∀ it : core.array.iter.IntoIter T N, rem it = [] → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (none, it') ∧ rem it' = []) ∧
    (∀ (it : core.array.iter.IntoIter T N) (x : T) (xs : List T), rem it = x :: xs → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (some x, it') ∧ rem it' = xs)

-- LazyCoinsAndSetup.lean (Pass 3)
def U32ReverseBitsSpec : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = Result.ok y

-- ErrorSurface.lean (Pass 3)
def GetRandomOkSpec (s_out : Slice U8) : Prop :=
  getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
    Result.ok (core.result.Result.Ok (), s_out)

-- AttemptRefine.lean (Pass 3)
def ZeroizingSpec : Prop :=
  ∃ wrap : Block → zeroize.Zeroizing Block,
    (∀ x : Block,
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = Result.ok (wrap x)) ∧
    (∀ x : Block,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) = Result.ok x) ∧
    (∀ x : Block,
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) =
        Result.ok (Array.to_slice x)) ∧
    (∀ x : Block,
      ∃ z', zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) = Result.ok z')

def RangeContainsUsizeSpec : Prop :=
  ∀ (r : core.ops.range.Range Usize) (x : Usize),
    core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize r x = Result.ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))

def BoxArray27InitSpec : Prop :=
  ∀ (v : alloc.vec.Vec (Array M31 1024#usize)),
    v.val.length = 27 →
    ∃ (s : Slice (Array M31 1024#usize)) (a : Array (Array M31 1024#usize) 27#usize),
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = Result.ok s ∧
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize s =
        Result.ok (core.result.Result.Ok a) ∧
      a.val = v.val
```

## 8. Clean single-file replay and axiom audit

All seven modules in [prover-refine3/](prover-refine3/) were compiled sequentially from an empty object directory (`0` pre-existing `.olean` files in `lib/`) on `BUILD_HOST` under `BUILD_USER` in capped scopes (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`, Lean `4.36.0-rc2` `b35cb10c`, `AspisV2Prover/Funs.lean` `4dced9af`). Every module exited `0` with `0` swaps, `0` warnings, `0` errors, `0` `sorryAx` and `0` `Lean.ofReduceBool`. Full receipts are in [runs.tsv](prover-refine3/runs.tsv) and [axioms.tsv](prover-refine3/axioms.tsv) (62 `#print axioms` declarations).

| Module | Exit | Measured wall (s) | Measured peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Warnings / `sorryAx` |
|---|---:|---:|---:|---:|---|---|
| `QuinticArith.lean` | `0` | `5.79` | `4,214,248` | `0` | `9a1f877af22e` | `0` / `0` |
| `CopyHelperRefine.lean` | `0` | `8.16` | `4,470,760` | `0` | `356afc7d1512` | `0` / `0` |
| `LazyCoinsAndSetup.lean` | `0` | `7.51` | `4,284,608` | `0` | `ae7717a62b8d` | `0` / `0` |
| `TraceNoiseFull.lean` | `0` | `58.57` | `5,143,916` | `0` | `90edae4e53f0` | `0` / `0` |
| `ErrorSurface.lean` | `0` | `3.33` | `4,275,528` | `0` | `3787194a2594` | `0` / `0` |
| `AttemptRefine.lean` | `0` | `17.95` | `5,151,320` | `0` | `915f2fa8fa84` | `0` / `0` |
| `SummaryAndNonVacuity.lean` | `0` | `2.08` | `4,253,960` | `0` | `6d70f5aa2579` | `0` / `0` |

Key axiom audit results from [axioms.tsv](prover-refine3/axioms.tsv): all nine `QuinticArith` theorems, all ten `TraceNoiseFull` theorems, `LazyCoinsAndSetup.lazy_eq_eager_private_coins`, `CopyHelperRefine.copy_links_24_all_match_edges`, `link_weight_24_refines`, `add_padding_refines`, `AttemptRefine.inactive_sum_f_refines`, `variant_row_s2_refines`, `variant_coefficients_s2_refines`, `trace24_clone_refines`, `trace24_base_column_array_refines`, `prove_f5w24_attempt_loop_refines`, `absorb_sample_refines`, `empty_rows_ok`, `SummaryAndNonVacuity.a2_exact_transport_below_enclosure`, `nonvacuous_onePayment_rustSkipOnPole` and `nonvacuous_ownerPrivacy130_realOutput` depend only on `[propext, Classical.choice, Quot.sound]` (`0` opaque extern axioms). `build_copy_helper_f5w24_computes_rustActOf`, `commit_helpers_padded_helpers_eq_rustActOf` and `prover_refine3_integrated_soundness_bridge` depend only on standard axioms plus the three `core.array.iter.IntoIter` externs.

## Where this comes from

Branch `v2-128-prover3`, pinned to V2-PIN-1 (`43efee80665356da7e07ca4cbb9617f7f1f01cbc`, verifier ELF `86bd5702`, prover translation `AspisV2Prover/Funs.lean` `4dced9af`). Lean `4.36.0-rc2` (`b35cb10c`), Aeneas `0d21a9ec`, compiled one file at a time on `BUILD_USER@BUILD_HOST` with [check.sh](prover-refine3/check.sh) (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1`, `103.39 s` total wall time, `5,151,320 KiB` peak RSS, `0` swaps).
