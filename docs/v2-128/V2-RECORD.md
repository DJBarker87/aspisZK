# Aspis V2 design of record (`N = 2²¹`, `q = 21`)

This document freezes the Aspis V2 experimental Circle STARK payment verifier and prover design of record on Solana: binary SHA-256 Merkle trees over `2²¹` leaf fibres per tree, `21` distinct opening queries, the hybrid decic challenge field `G = F[Y]/(Y² + 1)` with independent affine column batching (`G-aff`), simultaneous three-point out-of-domain sampling in `C(F) \ C(M)`, width-24 Plonky3 Poseidon2 commitments, and single-transaction verification and pool settlement after proof staging. On the signed eight-payment LiteSVM matrix with signature verification enabled under the strict `1,299,999`-CU limit, the final `opt8` SBF v3 verifier peaks at **1,268,450 CU** on the fixture fee-37 SPL withdrawal (**31,549 CU** headroom below `1,299,999` CU, measured) after staging a **65,372-byte** proof (exact), and peaks at **1,277,025 CU** (**22,974 CU** headroom, measured) when a worst-case `[347, 347, 307]`-sibling, `1,061`-parent query set runs on the heaviest settlement path combining a fee-37 SPL withdrawal, a circular root-history page rollover from leaf `127` to leaf `128`, and a prefunded nullifier marker account. Single-threaded browser proving runs in **6.48 seconds** on Apple M3 Chrome (**2.28 seconds** at 8 threads, `78.63` to `88.25` MiB linear memory, measured) and **7.07 seconds** on `BUILD_HOST` Chrome (**2.53 seconds** at 8 threads, measured). All `8/8` strict signed payments, all `61/61` signed LiteSVM negative and root-history rollover tests (including every adapter, afterstate, and `CanonicalPublicSlices` check requested in [REVIEW-BINCU.md](REVIEW-BINCU.md) §5), `f5h_diff`, and all `672/672` native mutations on both withdrawal and transfer fixtures pass with `34` SBF v3 frame diagnostics (zero in all V2 and modified modules).

The owner's decision of 15 December 2026 was

> the V2 target reads as "128-bit class": every STARK/IOP soundness term above 128 bits, and hash binding at the SHA-256 generic-collision level (2^128 birthday), as for any SHA-256 system.

The upper bound on success reaches 1/2 at about 2^127.2 units when counting all reads and 2^116.8 when counting each submission once. The [campaign calculation](PROOF128.md#work-and-the-remaining-margin) gives the two conventions. Neither crossing estimates an attack cost. In the exact-field model every STARK/IOP term exceeds 128 bits and the sum for one submission gives 133.546341 bits without grinding. SHA-256 binding has a quadratic random-oracle bound at the generic birthday scale. A claim for compiled verification and settlement in one transaction still requires correspondence with the model and an account of every shared hash call.

## 1. Frozen protocol parameters

The design operates over the Mersenne prime field `M = F_p` with `p = 2³¹ − 1`, the quintic extension `F = M[X]/(X⁵ − X − 6)` of order `p⁵ ≈ 2¹⁵⁵`, and the decic challenge extension `G = F[Y]/(Y² + 1)` of order `p¹⁰ ≈ 2³¹⁰`. Because `p ≡ 3 (mod 4)` and `[F : M] = 5` is odd, `(p⁵ − 1)/2` is odd, so `−1` is a non-square in `F` and `Y² + 1` is irreducible over `F`. All 30 committed trace columns (27 base `M31` columns for width-24 Plonky3 Poseidon2 state and quad-partial auxiliary witnesses, dual independent LogUp copy helpers `H1` and `H2` in `F`, and the masking column `D` in `F`) are encoded over `2²¹` four-point fibres (`n₀ = 4N = 2²³` circle points) at message dimension `k₀ = 1,024` and rate `ρ = 1,024 / 2²³ = 2⁻¹³`.

| Parameter | Frozen value | Notes |
|---|---|---|
| Base field `M` | `F_p`, `p = 2³¹ − 1` | Exact |
| Semantic and commitment field `F` | `M[X]/(X⁵ − X − 6)`, `|F| = p⁵ ≈ 2¹⁵⁵` | Irreducible over `M` (proved) |
| Opening challenge field `G` | `F[Y]/(Y² + 1)`, `|G| = p¹⁰ ≈ 2³¹⁰` | Irreducible over `F` (proved) |
| Circle domain & leaf count `N` | `N = 2²¹ = 2,097,152` fibres (`n₀ = 2²³` points) | Rate `ρ = 2⁻¹³`, blowup `2¹³` |
| Opening queries `q` | `21` distinct fibre indices in `[0, 2²¹)` | Drawn from `64`-draw scan; no grinding |
| Committed columns (`COLS`) | `30` (`27` base `M31`, `H1`, `H2`, `D` in `F`) | All 30 columns inactive-balanced to zero |
| Semantic hash & note digests | Width-24 Plonky3 0.6.1 Poseidon2 (`d=10, c=10, r=14, R_F=8, R_P=22`) | 10-limb (40-byte) canonical digests |
| Merkle commitment trees | Binary SHA-256 (`TREE_ARITY = 2`, `TREE_LEVELS = 21`) | 32-byte digests, 32-byte leaf salts, `[0x52, 2]` parent tag |
| Worst-case sibling slots `SLOT_NODES` | `[347, 347, 307]` (`1,001` slots, `32,032` bytes) | Attained with `1,061` parents (`367 + 367 + 327`, exact) |
| Out-of-domain sampling | Simultaneous 3-point in `C(F) \ C(M)` (`sample_ood_f_simul`) | Atomic draw after `r27`, pairwise distinct, `16` max attempts |
| Column batching & folds | `G-aff` (`g[0] = 1`, `29` independent `g[j] ∈ G`), two `G` folds | Trimmed semantic (`27` coeffs) and fold (`6` coeffs) rounds |
| Rank guards (prover) | `round_ranks = [271, 1, 271]`, `joint_ranks = [509, 510, 510]`, `trace_guard = 27 × 119` | `600 × 3,072` F-linear matrix over `(H1, H2, D)` |
| Wire magic & domain tag | `MAGIC = "ASPIS5BG"`, `DOMAIN_TAG = "v2-f5h-a2t-gaff-b21-q21"` | 23-byte domain tag, variant `Variant::S2` |
| Proof size (`PROOF_BYTES`) | **65,372 bytes** (exact) | Fixed layout, zero variable-length fields |
| Return data (`ASR24V01`) | `888` bytes (`8` magic + `32` binding hash + `848` afterstate) | Within Solana 1,024-byte `MAX_RETURN_DATA` limit |
| On-chain execution model | Single transaction (verification + pool settlement after staging) | Strict compute budget `1,299,999` CU |

### Exact proof byte breakdown (`65,372` bytes)

Every proof has fixed length `65,372` bytes with canonical `< p` enforcement on every field limb before arithmetic runs. The fixed prefix totals `13,432` bytes, comprising the 16-byte header (`OFF_HEADER = 0`), the 8,024-byte semantic transcript (`OFF_SEMANTIC = 16`, containing `c1_root`, 28 record headers, `c2_root`, `mask_sum`, 10 trimmed 27-coefficient rounds, and 120 row-27 claims), 1,800 bytes of simultaneous OOD endpoints (`OFF_OOD = 8,040`, 90 `F` elements), the 40-byte `G` inactive claim (`OFF_INACTIVE = 9,840`), two 240-byte trimmed `G` fold rounds (`OFF_ROUND0 = 9,880` and `OFF_ROUND1 = 10,152`) flanking the 32-byte `folded_root` (`OFF_FOLDED_ROOT = 10,120`), 2,560 bytes for the 64-element `G` final message (`OFF_FINAL = 10,392`), and 480 bytes for the six final `G` quadratic sumcheck rounds (`OFF_CERTIFICATE = 64,472`). The `21` query openings occupy `21 × 928 = 19,488` bytes (`OFF_OPENINGS = 12,952`, each carrying a 512-byte `C1` leaf, a 160-byte `C2` leaf, two 32-byte salts, a 160-byte `G` folded leaf, and a 32-byte folded salt), the `21` geometry inverse hints occupy `21 × 20 = 420` bytes (`OFF_GEOMETRY = 64,952`), and the three binary multiproof sibling slots occupy `(347 + 347 + 307) × 32 = 32,032` bytes (`OFF_NODES = 32,440`).

## 2. Security accounting (proved terms and open obligations)

The earlier estimates in the table below are computed in exact rational arithmetic (`fractions.Fraction`) by [domain2_bound.py](domain2_bound.py) (output recorded in [domain2-evidence/domain2-bounds.json](domain2-evidence/domain2-bounds.json)) using Johnson multiplicity `m = 5`, `COLS = 30`, `k₀ = 1,024`, `n₀ = 2²³`, `ρ = 2⁻¹³`, thresholds `T₀ = 101,951`, `T₁ = 25,488`, `T₂ = 6,372`, list caps `L₀ = 469`, `L₁ = 460`, `L₂ = 436`, and bad support `max(⌈T₀/4⌉, T₁) − 1 = 25,487`. Because `√(1/ρ) = √8,192` is irrational at odd `b = 21`, the script uses a strict rational upper bound on `√(1/ρ)` to 60 fractional bits so every correlated-agreement exponent is a strict lower bound.

| Security term (`b = 21, q = 21, m = 5, COLS = 30`) | `−log₂` (bits) | Status |
|---|---:|---|
| Two-support query error `2 · C(25487, 21) / C(2²¹, 21)` | 132.624793 | Proved (fixed bad support, uniform distinct draws) |
| Correlated agreement `G-aff` (`gamma`, BCIKS20 Thm 1.6 `n²`) | 228.868941 | Proved (single-step affine CA over `G`) |
| Correlated agreement `G-aff` (`alpha0`, BCIKS20 Thm 1.5 `n²`) | 231.283979 | Proved (single-step curve CA over `G`) |
| Correlated agreement `G-aff` (`alpha1`, BCIKS20 Thm 1.5 `n²`) | 235.283979 | Proved (single-step curve CA over `G`) |
| Correlated agreement `G-aff` total (BCIKS20 `n²` / BCH+25 / Haböck `L·n²`) | 228.606846 / 254.833608 / 219.738009 | Proved (three-step sum) |
| Simultaneous 3-point OOD (joint pair / 30-col pair / any linear) | 418.256191 / 413.349301 / 403.472777 | Proved (atomic draw in `C(F) \ C(M)`) |
| OOD 3-draw counter exhaustion (`16` attempts each) | 1,982.415037 | Proved (exact sampler atom) |
| `JointFunctionalBinding` `gamma` (in `G`) | 298.319201 | Proved (conditional on `L₀`) |
| `JointFunctionalBinding` `kappa` (in `F`) | 143.319201 | Proved (conditional on `L₀`) |
| `JointFunctionalBinding` `round0`, `round1` (in `G`, each) | 298.541593 | Proved (conditional on `L₀`) |
| Semantic sumcheck (`10` rounds, degree `27`, in `F`) | 146.923184 | Proved (Schwartz–Zippel over `F`) |
| Payment `theta` (deg 32) / `z_eq` / `mu` (deg 4) / `eta` (in `F`) | 150.000 / 151.678 / 153.000 / 155.000 | Proved (fixed-input draws over `F`) |
| Dual independent LogUp copy check (linear `L₀` / quadratic `L₀²`) | 277.401281 / 268.527837 | Proved (133 copy links, two independent draws) |
| Residual `rho` (two degree-20 checks in `F`) | 149.678072 | Proved (Schwartz–Zippel over `F`) |
| Final claim `lambda` / six quadratic rounds (in `F`) | 155.000000 / 151.415037 | Proved (Schwartz–Zippel over `F`) |
| Query-scan exhaustion (`64` draws for `21` distinct indices) | 679.712009 | Proved (exact union bound) |
| 160-trial decoder bank (conditional) | 136.160526 | Proved (conditional on list-decoding model) |
| **Composed per-query sum (any of the three proved CA bounds)** | **132.623824** | Proved (single-transcript union bound) |
| **Composed per-query sum + 160-trial decoder bank** | **132.504577** | Proved (conditional) |
| Composed sum at `q = 20` (for comparison) | 126.261136 | Proved (`q = 21` is minimal for `> 128` bits) |

For the current bounds I use [the argument for both folds](PROOF128.md). The 21 indices are common to both tests, so the probability of sampling their intersection costs H once. The list of at most 469 tuples for 30 columns depends on both roots. Only the projection onto 27 base columns and D is fixed by C1. The union over candidates applies to the early semantic challenges as well as to the opening checks. The largest charge for a fresh attacker query is 2^−133.624793, and the sum over verifier draws per submission is 2^−133.546341, rounded.

The [straight-line extractor](PROOF128.md#straight-line-extraction) tests both folds on leaves recovered from the SHA log. Interpolating on the first 256 distinct successes costs 47,798,272 base-field operations with no additional error. Including the scan and a transfer check costs at most 985,435,588 field operations per acceptance, plus log processing.

The adaptive calculation covers the shared random oracle of the mathematical verifier, including repeated reads, rejected prefixes and the two 35-byte squeeze formats. Applying the calculation to the compiled payment path requires accepted-run refinement of the parser, arithmetic, public slices, adapter and pool, and transport of the ordered hash log. For a historical deposit I assume an authenticated history with the original note openings. [The combined bound](PROOF128.md#combined-campaign-bound) adds explicit Poseidon2 collision and preimage terms for the cost of the entire reduction. I derived the terms for an ideal permutation with forward and inverse queries. For the fixed width-24 permutation they remain assumptions. The owner preimage bound requires independent uniform secret keys and disclosure through the owner digests alone.

The [release spend relation](PROOF128.md#zero-private-values) allows zero private amounts. Integer conservation then forces a zero input to fund a zero transfer with no fee. A public withdrawal must be positive. No verifier change is needed.

For honest-verifier zero knowledge in the exact-field random-oracle model, [ZK128.md](ZK128.md) proves a uniform rank-drop bound (`δ < 0.061292` across all witnesses) and constructs a complete transcript simulator covering the `600 × 3,072` guard over `F`, the `27 × 119` guards over `M`, and the eight-attempt retry loop. On the baseline fixture invocation that passed a fixed seed, an observer achieves a distinguishing gap above `0.9387`. With the two prover-only overlays [v2_zkfix_seed.py](v2_zkfix_seed.py) (fresh 32-byte master seed from `getrandom` or `crypto.getRandomValues`, exception-safe browser `Error::Entropy` handling in `hostGetRandom` with temporary wiping in `finally`, and deterministic seeding restricted to explicit native host `prover` builds with `deterministic-test-seed` and rejected at compile time on `wasm32`, `solana`, and non-`prover` builds) and [v2_zkfix_reject.py](v2_zkfix_reject.py) (two-try rejection sampling below `U − (U mod p⁵)` for private `F` mask columns), the proved single-proof statistical distance bound drops from `< 2^(-106.4962)` to `< 2^(-130.9998)` at `Q ≤ 2⁹⁶` external random-oracle reads and `< 2^(-143.9125)` at `Q = 0`. Correspondence of the compiled prover with the model, cross-call entropy freshness in production wallets, and accounting for all shared oracle calls remain open.

## 3. Worst-case CU analysis and `opt8` SBF v3 optimisation

Fixture measurements alone understate on-chain compute cost because a random 21-query set rarely attains the maximum binary multiproof sibling count `[347, 347, 307]` (`1,061` parent hashes) and standard fixture runs do not combine a circular root-history page rollover (`leaf 127 → 128`) with a prefunded nullifier marker account (`transfer + allocate + assign` anti-griefing path).

To measure true worst-case compute units on the unmodified protocol, we wrote a measurement-only host harness ([v2_worst_harness.py](v2_worst_harness.py) and [v2_worst_cu.rs](v2_worst_cu.rs), compiled only under `#[cfg(feature = "prover")]` and excluded from the frozen SBF verifier build). For each statement, the harness varies the private 32-byte salt of the single unopened inactive folded leaf `2²¹ − 1` (recomputing its genuine 21-level binary Merkle path to `folded_root`, deriving `alpha1`, `final_message`, and `queries`, and checking both rank guards) across `1,500,000` trials per case to collect genuine 65,372-byte proofs that attain the mathematical maximum `[347, 347, 307]` siblings and `1,061` parents (`367 + 367 + 327`) simultaneously across all three trees. Because a 21-query set attains `[347, 347, 307]` precisely when its 21 top 5-bit prefixes are distinct and cover all 16 top 4-bit prefixes (probability `≈ 1.1 × 10⁻⁵`), each 1.5-million-trial run produced 13 to 16 valid worst-case proofs, from which the harness evaluated both the lowest and highest odd-sibling copy counts.

On the pre-`opt8` `2²¹` ELF (`518de699...` from [DOMAIN2.md](DOMAIN2.md)), the worst-case `SPL-withdrawal-fee37` with rollover and a prefunded marker reached **1,294,929 CU** (`5,070` CU headroom below `1,299,999` CU, measured at `560` odd siblings and `129` insertion-sort swaps). Because an odd binary-tree node copies its 32-byte left sibling into `sib_buf` at a measured slope of `≤ 9.5` CU per odd sibling (`1,188` CU difference between `545` and `420` odd siblings on `adapter_spl5`), the remaining `999 − 560 = 439` unreachable odd-sibling slots plus worst-case insertion-sort swaps push the analytical pre-`opt8` ceiling to roughly `1,299,830` CU (estimated), leaving under `5,000` CU of worst-case headroom.

We therefore added a single protocol-preserving SBF v3 optimisation overlay ([v2_opt8_d21_cu.py](v2_opt8_d21_cu.py)) that preserves every proof byte, transcript preimage, Merkle tag, delayed-reduction bound, and verification or settlement check while removing `17,740` to `17,976` CU across all cases:

1. Transposed `ProjectedF5::circle` into `Box<[[F; QUERIES]; 4]>` and switched `lane_vals_f` to contiguous `chunks_exact(3)` and `openings.chunks_exact(OPENING_BYTES)` loops (`f5w24_one_tx.rs`).
2. Replaced the six intermediate `F::add`/`sub` calls in `line_sums_half_g` with a lazy-`u64` four-point butterfly terminating in `red1` (`f5w24_one_tx.rs`, max `red1` input `7p ≪ p · 2³¹`, min `p + 1 > 0`).
3. Replaced `O(q²)` insertion sort in `merged_keys_f5` with Shell sort using gaps `[9, 4, 1]` (`f5w24_one_tx.rs`).
4. Fused the Plonky3 8-addition MDS-4 kernel with the column-sum pass in `external_linear_lazy_24_f` using a single `red1` reduction (`f5w24_poseidon.rs`, max `red1` input `49(p − 1) ≪ p · 2³¹`).
5. Switched `scratch` (133 links, max `266(p − 1)`) and `pat_sel` (`mul_raw`, max `96p`) in `evaluate_pair_with_selectors_24` to lazy-`u64` accumulation with a single `red1` pass (`f5w24_copy.rs`).
6. Reused the 15 already-computed `v² − v` values (`z[3..10]` and `succ_z[2..10]`) between `range` and `partial` in `add_value_lanes_24` (`f5w24_terminal.rs`).
7. Cached the 27 decoded `F` round coefficients in a 540-byte stack array during the canonicality pass of `wide_round_f5` so the Horner loop does not re-decode unaligned bytes (`f5w24_verify.rs`).

### Worst-case signed LiteSVM CU (`v2_worst_cu`, strict `1,299,999` CU, sigverify on, measured)

| Case (`SPL-withdrawal-fee37`, `65,372`-byte proof) | Parents / odd / swaps | Pre-`opt8` CU (headroom) | Final `opt8` CU (headroom) | Delta, CU |
|---|---:|---:|---:|---:|
| `adapter_spl5_fixture` (direct verifier) | 1,025 / 440 / 79 | 1,221,039 (+78,960) | 1,203,299 (+96,700) | −17,740 |
| `adapter_spl5_wc_min_odd` (`[347,347,307]`) | 1,061 / 420 / 86 | 1,224,048 (+75,951) | 1,206,308 (+93,691) | −17,740 |
| `adapter_spl5_wc_max_odd` (`[347,347,307]`) | 1,061 / 545 / 98 | 1,225,220 (+74,779) | 1,207,496 (+92,503) | −17,724 |
| `pool_spl5_fixture_normal` | 1,025 / 440 / 79 | 1,286,190 (+13,809) | 1,268,450 (+31,549) | −17,740 |
| `pool_spl5_wc_min_odd_normal` (`[347,347,307]`) | 1,061 / 420 / 86 | 1,289,199 (+10,800) | 1,271,459 (+28,540) | −17,740 |
| `pool_spl5_wc_max_odd_normal` (`[347,347,307]`) | 1,061 / 545 / 98 | 1,290,371 (+9,628) | 1,272,647 (+27,352) | −17,724 |
| `pool_spl5_wc_max_odd_prefunded` (`[347,347,307]`) | 1,061 / 545 / 98 | 1,293,317 (+6,682) | 1,275,593 (+24,406) | −17,724 |
| `pool_gen0_wc_max_odd_normal` (`0 → 1` genesis) | 1,061 / 528 / 78 | 1,291,119 (+8,880) | 1,273,417 (+26,582) | −17,702 |
| `pool_gen0_wc_max_odd_prefunded` (`0 → 1` + prefund) | 1,061 / 528 / 78 | 1,294,065 (+5,934) | 1,276,363 (+23,636) | −17,702 |
| `pool_rol127_wc_max_odd_normal` (`127 → 128` rollover) | 1,061 / 560 / 129 | 1,291,983 (+8,016) | 1,274,079 (+25,920) | −17,904 |
| **`pool_rol127_wc_max_odd_prefunded` (heaviest path)** | **1,061 / 560 / 129** | **1,294,929 (+5,070)** | **1,277,025 (+22,974)** | **−17,904** |

Adding the conservative analytical upper bound for the remaining `439` unreachable odd siblings (`≤ 4,171` CU at `9.5` CU each), worst-case Shell-sort movement (`≤ 400` CU), and even the `5` extra SHA-256 blocks permitted by the `64`-draw query scan (`≤ 1,300` CU) yields an estimated absolute ceiling of **1,282,896 CU** on `pool_rol127_wc_max_odd_prefunded`, preserving more than **17,100 CU** of headroom below `1,299,999` CU.

### Strict eight-payment fixture matrix (`f5w24_matrix`, strict `1,299,999` CU, sigverify on, measured)

All eight signed payments passed with `replay_unchanged = true` and bit-for-bit identical proof SHA-256 digests, 888-byte return-data SHA-256 digests, and post-settlement balances against [DOMAIN2.md](DOMAIN2.md) ([v2-record-evidence/v2_record_matrix_strict.json](v2-record-evidence/v2_record_matrix_strict.json)).

| Payment case | Pre-`opt8` CU ([DOMAIN2.md](DOMAIN2.md)) | Final `opt8` CU (measured) | Delta, CU | Headroom below `1,299,999` | Tx bytes | Proof SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | 1,262,683 | 1,244,778 | −17,905 | +55,221 | 1,462 | `bb36385bebe4...` |
| `SPL-transfer-fee37` | 1,275,575 | 1,257,629 | −17,946 | +42,370 | 1,627 | `a7286657c267...` |
| `SPL-withdrawal-fee0` | 1,273,680 | 1,255,799 | −17,881 | +44,200 | 1,627 | `e8f41df02990...` |
| **`SPL-withdrawal-fee37`** | **1,286,190** | **1,268,450** | **−17,740** | **+31,549** | **1,660** | `9de68aead783...` |
| `SOL-transfer-fee0` | 1,262,152 | 1,244,176 | −17,976 | +55,823 | 1,462 | `225c0837ecbf...` |
| `SOL-transfer-fee37` | 1,265,156 | 1,247,246 | −17,910 | +52,753 | 1,528 | `48b6eb90e6db...` |
| `SOL-withdrawal-fee0` | 1,265,290 | 1,247,383 | −17,907 | +52,616 | 1,528 | `cd634626dba6...` |
| `SOL-withdrawal-fee37` | 1,263,709 | 1,245,772 | −17,937 | +54,227 | 1,561 | `4a7bba472e15...` |

## 4. Closure of all eight coverage items from [REVIEW-BINCU.md](REVIEW-BINCU.md) §5

Every changed check and code path identified in [REVIEW-BINCU.md](REVIEW-BINCU.md) §5 is now directly covered by signed LiteSVM negative tests ([v2_record_negative.rs](v2_record_negative.rs), **61/61** passed against the final `opt8` ELF with protected account state unchanged on all 55 rejections) and host-native tests ([v2_record_fixture.rs](v2_record_fixture.rs), **672/672** mutations rejected on both withdrawal and transfer, plus [f5h_diff.rs](f5h_diff.rs)):

| Review item ([REVIEW-BINCU.md](REVIEW-BINCU.md) §5) | Tests added and verified on the frozen `2²¹, q = 21` `opt8` build | Result |
|---|---|---|
| 1. `opt5` adapter capacity & sequence (`r1_pool_adapter_w24.rs:441`) | Signed LiteSVM: `adapter_live_seq_at_capacity` (`live_seq == PAIR_CAPACITY_24`), `adapter_afterstate_seq_mismatch_plus2`, `adapter_afterstate_seq_mismatch_same` | 3/3 reject, state unchanged |
| 2. `opt5` afterstate decode bijection (`r1_pool_adapter_w24.rs:411-425`) | Signed LiteSVM: `adapter_proof_data_short_len`, `adapter_proof_data_long_len`, `adapter_proof_wrong_variant_byte`, `adapter_afterstate_noncanonical_limb`, `adapter_afterstate_nonzero_unused_frontier` | 5/5 reject, state unchanged |
| 3. `opt5` `CanonicalPublicSlices` & padding (`r1_pool_adapter_w24.rs:572-591`) | Signed LiteSVM: `adapter_canonical_slices_delivery_digest_mismatch`, `adapter_canonical_slices_change_commitment_mismatch`, `pool_canonical_slices_change_commitment_mismatch`, `adapter_payment_nonzero_pad_200`, `adapter_payment_nonzero_pad_312`; native `verify_unobserved_with_slices(Some)` valid + 3 slice mutations | 5/5 signed + 3/3 native reject |
| 4. `parse_shape_f5` reserved bytes & `parse_record_f5` headers (`f5w24_format.rs:91-102, 124`) | Native mutations flipping all 7 reserved header bytes `9..16` and both tag and length bytes of all 28 semantic record headers `0..=27` (`63` mutations) | 63/63 reject on wd & tr |
| 5. `opt2` `scan_words_canonical` `0xFFFF_FFFF`/`chunks8` & uncovered sections (`f5w24_format.rs:132-165`) | Native injections of `P`, `0x8000_0000`, and `0xFFFF_FFFF` across `chunks32` lo/hi, all 4 limbs of `chunks8` remainder (`OFF_OPENINGS - 16..OFF_OPENINGS`), `C1` base columns, row-16 `mask_sum`, row-27 claims, `OFF_CERTIFICATE`, and `OFF_GEOMETRY` (`45` mutations) | 45/45 reject on wd & tr |
| 6. `sample_ood_f_simul` & `opt6` inlined `queries` error paths (`f5w24_verify.rs:130-182, 189-237`) | Deterministic mock-hash unit tests: `OOD_MAX_ATTEMPTS = 16` exhaustion, `M`-subfield redraw (`counters = [3, 1, 5]`), 3× pairwise equal-point rejection, duplicate query-candidate skipping across blocks + word-7 boundary, and `draws == 64` exhaustion | All branches passed |
| 7. `opt7` pair-Merkle structural errors & duplicate folded leaves (`f5w24_one_tx.rs:708-714, 724-854`) | Direct `verify_parents_pair_f5` (`#[cfg(feature = "prover")]` wrapper, 0 SBF ELF diff) testing worst-case pass, unsorted, duplicate, out-of-range, `n == 0`, mismatched lengths, truncation, wrong `root0`/`root1`, and trailing nonzero in `nodes0`/`nodes1`; direct `merged_tree_check_f5` verifying consistent duplicate `u/4` pass and rejecting inconsistent duplicate folded leaf payload and salt | All checks passed |
| 8. `opt3` + `opt8` terminal algebraic differential (`f5w24_copy.rs`, `f5w24_poseidon.rs`, `f5w24_terminal.rs`) | Re-ran `f5h_diff` against `opt8`: Plonky3 KAT24, 21-level `PAIR_EMPTY_ROOTS_24`, 16-row quad Poseidon2 AIR, 16 random-point dual-copy shared-selector vs literal checks, and full Transfer/Withdrawal traces with 6/6 perturbations caught | All checks passed |

All six positive controls in `v2_record_negative` also passed under the strict `1,299,999`-CU limit: `adapter_baseline_v2_ok` (`1,203,299` CU), `adapter_v1_flag_clear_valid_ok` (`1,199,933` CU), `pool_spl_baseline_ok` (`1,268,450` CU), `pool_marker_prefunded_succeeds` (`1,271,396` CU), `pool_root_page_genesis_ok` (`1,266,801` CU), and `pool_rollover_boundary_ok` (`1,264,768` CU).

## 5. Prover times and memory (`2²¹, q = 21`, measured)

Because [v2_opt8_d21_cu.py](v2_opt8_d21_cu.py) does not modify `f5w24_prover.rs` or `speed_kernels.rs`, the prover binary and proof bytes (`ff9f2200b2728b13...` for withdrawal and `9d6a39b17bbdfa00...` for transfer, verified bit-for-bit in `v2_record_fixture`) are unchanged from [DOMAIN2.md](DOMAIN2.md). All browser runs used COOP/COEP `SharedArrayBuffer` Web Workers with identical `wasm32` SIMD128 binaries.

| Platform & workload (`2²¹, q = 21`, `65,372`-byte proof) | 1 thread (withdrawal) | 8 threads (withdrawal / transfer) | Peak memory (1t / 8t) |
|---|---:|---:|---:|
| Apple M3 Headless Chrome 158 (baseline, measured) | **6.48 s** | **2.28 s** / **2.26 s** | 78.63 / 88.25 MiB linear |
| `BUILD_HOST` Headless Chrome 149 (baseline, measured) | **7.07 s** | **2.53 s** / **2.50 s** | 78.63 / 88.25 MiB linear |
| `BUILD_HOST` native x86_64 (baseline, measured) | **4.70 s** | **1.64 s** / **1.70 s** | 40.82 / 49.49 MiB RSS |
| `BUILD_HOST` native x86_64 (`zkfix` CSPRNG + rejection, measured) | **4.57 s** / **4.61 s** (tr **4.56 s**) | **1.63 s** / — | 40.45–40.77 / 42.15 MiB RSS |
| `BUILD_HOST` Headless Chrome 149 (`zkfix` CSPRNG + rejection, measured) | **6.98 s** / **7.00 s** (tr **6.99 s**) | **2.45 s** / — | 78.63 / 88.25 MiB linear |
| Apple M3 Headless Chrome 158 (`zkfix` CSPRNG + rejection, measured) | **7.39 s** / **7.24 s** | **2.52 s** / — | 78.63 / 88.25 MiB linear |

Applying [v2_zkfix_seed.py](v2_zkfix_seed.py) and [v2_zkfix_reject.py](v2_zkfix_reject.py) via [prepare_v2_zkfix.sh](prepare_v2_zkfix.sh) leaves all 27 verifier, statement, core, and pool source files unchanged, reproduces both SBF v3 ELFs below byte for byte, passes all `672/672` native mutations on fresh-seed withdrawal and transfer proofs, passes all `2,086` controlled block-pair sampler checks in [referee_zk128.py](referee_zk128.py), passes all rejection-sampling edge cases and distinct-proof verification checks in [v2_zkfix_tests.rs](v2_zkfix_tests.rs), rejects `deterministic-test-seed` at compile time on `wasm32`, `solana`, and non-`prover` builds (including native verifier-only `program-build` targets), returns `Error::Entropy` (`rc = -6`, `proof_bytes = 0`, `sha256 = null`, no `error` key, no exception text, temporary wiped in `finally`) in Node and COOP/COEP Headless Chrome when `crypto.getRandomValues` throws ([v2_zkfix_worker_test.py](v2_zkfix_worker_test.py)), and produces distinct verified proof hashes across repeated runs on both native and headless Chrome ([v2-zkfix-evidence/host-receipt.txt](v2-zkfix-evidence/host-receipt.txt)).

## 6. Frozen artifacts, ELF hashes, and reproduction

Reconstructing the frozen source tree from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` is reproducible locally via:

```sh
bash docs/v2-128/prepare_v2_record.sh /tmp/aspis-v2-record
bash docs/v2-128/prepare_v2_zkfix.sh <new_dir>
```

Pass `--with-test-exports` as the second argument to include the host-only `#[cfg(feature = "prover")]` wrappers required by `v2_record_fixture` (verified to produce a bit-for-bit identical SBF v3 verifier ELF). Rebuilding both SBF v3 ELFs after applying `prepare_v2_zkfix.sh` produces the exact same sizes and SHA-256 digests listed below.

| Artifact | Size (bytes) | SHA-256 | Notes |
|---|---:|---|---|
| Verifier SBF v3 ELF (`opt8`, `v1.57 --arch v3`) | 1,749,208 | `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5` | 34 frame diagnostics (0 in V2/modified modules) |
| Pool SBF v3 ELF (`aspis_pool.so`, unchanged) | 411,544 | `a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b` | 28 frame diagnostics; byte-identical to [HARDEN.md](HARDEN.md) |
| Frozen source manifest (30 files) | — | [v2-record-sources.sha256](v2-record-sources.sha256) | Verified 30/30 locally via `prepare_v2_record.sh` |
| Design-of-record artifact manifest | — | [v2-record.sha256](v2-record.sha256) | Verify from `docs/v2-128/` with `shasum -a 256 -c v2-record.sha256` |

### Where this comes from

All build-host builds and LiteSVM simulations executed on `BUILD_USER@BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, LiteSVM only, and no deployment or network transactions, on branch `v2-128-d21` from pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

- Reconstruction and overlays: [prepare_v2_record.sh](prepare_v2_record.sh), [prepare_v2_zkfix.sh](prepare_v2_zkfix.sh), [v2_opt8_d21_cu.py](v2_opt8_d21_cu.py), [v2_record_test_exports.py](v2_record_test_exports.py), [v2_zkfix_seed.py](v2_zkfix_seed.py), [v2_zkfix_reject.py](v2_zkfix_reject.py), [v2-record-sources.sha256](v2-record-sources.sha256), [v2-zkfix-sources.sha256](v2-zkfix-sources.sha256).
- Verification and measurement suites: [v2_record_fixture.rs](v2_record_fixture.rs), [v2_zkfix_tests.rs](v2_zkfix_tests.rs), [v2_zkfix_worker_test.py](v2_zkfix_worker_test.py), [v2_record_negative.rs](v2_record_negative.rs), [v2_worst_harness.py](v2_worst_harness.py), [v2_worst_cu.rs](v2_worst_cu.rs), [f5h_diff.rs](f5h_diff.rs).
- Redacted evidence records: [v2-record-evidence/host-receipt.txt](v2-record-evidence/host-receipt.txt), [v2-record-evidence/v2_record_matrix_strict.json](v2-record-evidence/v2_record_matrix_strict.json), [v2-record-evidence/v2_record_negative_61.json](v2-record-evidence/v2_record_negative_61.json), [v2-record-evidence/v2_worst_cu_base.json](v2-record-evidence/v2_worst_cu_base.json), [v2-record-evidence/v2_worst_cu_opt8.json](v2-record-evidence/v2_worst_cu_opt8.json), [domain2-evidence/domain2-bounds.json](domain2-evidence/domain2-bounds.json), [v2-zkfix-evidence/host-receipt.txt](v2-zkfix-evidence/host-receipt.txt), [v2-zkfix-evidence/chrome_entropy_throw.json](v2-zkfix-evidence/chrome_entropy_throw.json), and [v2-zkfix.sha256](v2-zkfix.sha256).
