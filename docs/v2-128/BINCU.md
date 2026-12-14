# Binary Merkle SBF v3 compute-unit reduction under hybrid G-aff and simultaneous out-of-domain sampling

We built the complete binary-tree (`F5H-A2T`), hybrid challenge-field (`G = F[Y]/(Y² + 1)` with independent affine column coefficients `G-aff`), and simultaneous three-point out-of-domain verifier and Stage-5 low-RAM prover end to end from the pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, then lowered its measured SBF v3 compute cost by **155,584 CU** through seven protocol-preserving overlays without altering proof bytes, transcript preimages, Merkle domain tags, or any verification or settlement check. On the signed eight-payment LiteSVM matrix under the strict **1,299,999 CU** limit with signature verification enabled, the unoptimised baseline peaked at **1,364,563 CU** (measured under a 1,400,000-CU diagnostic budget) and the final seven-overlay build (`opt7`) peaks at **1,208,979 CU** on the fee-37 SPL withdrawal, leaving **91,020 CU** of headroom below 1,299,999 CU (91,021 CU below 1,300,000 CU) and exceeding the 15,000-CU headroom requirement on all eight payments (headroom **91,020 to 114,395 CU**). Proof length is **60,972 bytes**, verification and settlement execute in one transaction, all 48 signed negative and root-history rollover LiteSVM tests pass at the strict 1,299,999-CU limit (rollover boundary at **1,212,194 CU**, leaving 87,805 CU of headroom), native verification and all 561 mutations per fixture pass on both withdrawal and transfer with identical proof digests before and after optimisation, and SBF v3 frame diagnostics remain at 34 (zero in all modified or added modules). Target not yet established for overall classical security above 128 bits without grinding: adopting `G-aff` and simultaneous out-of-domain draws closes the two-fold proximity-gap and affine-batching headroom analysed in [CA.md](CA.md) and removes the sequential out-of-domain draw chain analysed in [OOD.md](OOD.md) §7, while the remaining open proof obligations are the V2 joint candidate-list theorem for `C1`, an effective V2 extractor with explicit running time and abort budget, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive zero-knowledge simulation, and SHA-256 tree collision resistance above 2¹²⁸.

Throughout this note, p = 2³¹ − 1, M = F_p, F = M[X]/(X⁵ − X − 6) of order p⁵ ≈ 2¹⁵⁵, and G = F[Y]/(Y² + 1) of order p¹⁰ ≈ 2³¹⁰. Because p ≡ 3 (mod 4) and [F : M] = 5 is odd, (p⁵ − 1)/2 is odd, so −1 is a non-square in F and Y² + 1 is irreducible over F. Every quantity below is labelled as measured, estimated, or proved.

## 1. Fixed protocol and end-to-end baseline

The overlay [bincu_gaff.py](bincu_gaff.py) applies directly onto the binary Stage-5 low-RAM workspace produced by `prepare_ram.sh <dir> a2t 5` (five source hashes verified against [ram-a2t-sources.sha256](ram-a2t-sources.sha256)). It preserves every fixed protocol invariant: binary SHA-256 Merkle trees (`TREE_ARITY = 2`, 24 levels, `SLOT_NODES = [338, 338, 306]`, 32-byte digests, 32-byte private leaf salts, `[0x52, 2]` parent prefix), 17 distinct queries over 2²⁴ fibres (2²⁶ circle points), 30 committed columns (27 base M31 columns, dual copy helpers `H1`, `H2`, and mask column `D` in F), width-24 Plonky3 Poseidon2 with 10-limb digests, trimmed semantic (27 coefficients) and fold (6 coefficients) sumchecks, and every hardened adapter and pool settlement check in [HARDEN.md](HARDEN.md). No grinding, no two-transaction split, and no reduction in query count, column count, or challenge width are introduced.

Three protocol upgrades from [CA.md](CA.md) and [OOD.md](OOD.md) §7 are integrated into the prover, rank guard, wire format (`MAGIC = "ASPIS5BG"`, `DOMAIN_TAG = "v2-quintic-f5h-a2t-gaff"`), and verifier:

1. **Decic arithmetic (`crates/aspis-core/src/field/decic.rs`).** Elements of G = F[Y]/(Y² + 1) are stored canonically as `(lo, hi) ∈ F²` (40 bytes). Multiplication uses delayed-reduction Karatsuba over three `F::mul_raw` products with `Y² = −1`, mixed `G × F` uses two `F::mul` products, squaring uses `(a − b)(a + b) + 2abY` (two `F::mul_raw`), and inversion uses `(a − bY) / (a² + b²)` via Itoh–Tsujii inversion in F. Sampling draws two domain-separated 256-bit SHA-256 blocks per G element, giving an exact proved maximum atom of a₅² = 2⁻³¹⁰.
2. **Simultaneous three-point out-of-domain sampling (`sample_ood_f_simul`).** Row 27 (`4 × 30` semantic openings) is absorbed once, all three circle points `(z₀, z₁, z₂) ∈ C(F) \ C(M)` are drawn atomically via tags `[1, draw, counter]` with pairwise distinctness enforced, and the transcript advances once via `[2, c₀, c₁, c₂]`. All 90 F-valued endpoint evaluations `(endpoint0 || endpoint1 || y2)` are packed into 1,800 bytes at `OFF_OOD..OFF_INACTIVE`, removing the two 5-byte record headers for rows 28 and 29 (−10 bytes).
3. **Independent affine column batching `G-aff` and two G-valued folds.** From the absorbed `OFF_OOD` state, `sample_affine_g` draws 29 independent G coefficients `g[1..30]` (with `g[0] = 1`) from 58 domain-separated SHA-256 blocks. Both fold challenges `alpha0` and `alpha1`, the inactive claim (40 B), both trimmed fold rounds (2 × 240 B), the 64-element final message (2,560 B), the 17 folded query leaves (17 × 160 B), and the six final sumcheck rounds (480 B) are in G, increasing proof size by +3,130 bytes from 57,842 bytes (`F5H-A2T`) to **60,972 bytes** (exact). Claim batching commutes `κ ∈ F` inside `g[j] ∈ G` (`batch_parts_and_horner_g_commuted`), and `PointWeightsF5W24::at_table_g` accumulates pure-F weights before contracting against `alpha0` and `alpha1`. On the prover side, `ranks_joint_g` splits each G-valued batched observation row into its `lo` and `hi` F-linear rows (forming a 520 × 3,072 matrix over F) so the full `(H1, H2, D)` joint rank guard holds over F.

On the unoptimised baseline (`bincu_gaff.py` alone), native release [bincu_fixture.rs](bincu_fixture.rs) passed 2,000+ `Decic` differential and inversion tests, 8 `PointWeightsF5W24::at_table_g` differential trials, binary Merkle capacity checks, both withdrawal and transfer proofs on attempt 0 (`round_ranks = [271, 1, 271]`, `joint_ranks = [445, 446, 446]`, `base_trace_guard = 27x103`, `ood_non_m = [30, 30, 30]/30`), and all 561 mutations per fixture. Under SBF v3 with a 1,400,000-CU diagnostic limit ([bincu-evidence/matrix-base-diag.json](bincu-evidence/matrix-base-diag.json)), the baseline signed eight-payment matrix consumed between **1,341,158 CU** (`SOL-transfer-fee0`) and **1,364,563 CU** (`SPL-withdrawal-fee37`), sitting 64,564 CU above the 1,299,999-CU strict limit and 3,274 CU below the 1,367,837-CU estimate in [CA.md](CA.md).

## 2. SBF v3 optimisation progression

Every candidate change was compiled in SBF v3 (`--tools-version v1.57 --arch v3 -j 3 -- --locked`), checked for frame diagnostics (required to stay at 34 with zero in modified or added modules), and measured in LiteSVM on the signed fee-37 SPL withdrawal against the cached baseline proof, verifying identical 888-byte return-data SHA-256 (`4cfba4628f36f9e8ec363db313e62810c004a4312ab86e31e1264e128a431316`) and identical post-settlement balances (`vault = 713,000`, `payout = 54,000`, `destination = 273,000`). Only changes that reduced measured SBF v3 CU were retained; two rejected experiments that increased CU through SBF register pressure or per-iteration setup overhead are recorded alongside the seven retained overlays in [bincu-steps.csv](bincu-steps.csv).

| Step | Overlay and mechanism (all protocol-preserving) | Signed SPL-withdrawal-fee37 CU (measured) | Step delta, CU | Cumulative delta, CU | Headroom below 1,299,999 | Frames | Status |
|---|---|---:|---:|---:|---:|---:|---|
| base | [bincu_gaff.py](bincu_gaff.py): binary `F5H-A2T` + `G-aff` + simultaneous OOD baseline (`508d35f6...`) | 1,364,563 | 0 | 0 | −64,564 | 34 | Retained |
| opt1 | [bincu_opt1_joint_base.py](bincu_opt1_joint_base.py): lane-outer `joint_base_g` (`lane_vals_f` + `ext_col_vals_f`), removing the 6,720-byte heap `acc`, 4,200 periodic heap folds, and `lane < 32` branch; 5-limb accumulators held in SBF registers with 3-unrolled in-register `fold_m31` | 1,308,372 | −56,191 | −56,191 | −8,373 | 34 | Retained |
| opt2 | [bincu_opt2_field_wide.py](bincu_opt2_field_wide.py): precomputed modular matrix in `Quintic::Prepared` (used in `wide_round_f5`, `batch_parts_and_horner_g_commuted`, `equality_tables_f5`, `terminal_f5w24`), high-limb-first `mul_raw`/`square`, compact 40-byte `DenseDot`, zero-copy `wide_round_f5` (removing 1,120-byte stack array), 4×-unrolled `scan_words_canonical` | 1,293,827 | −14,545 | −70,736 | +6,172 | 34 | Retained |
| opt3 | [bincu_opt3_terminal.py](bincu_opt3_terminal.py): copy pattern recurrence `w2 → w1 → w0_6 → w0` (−36 `F::mul`), collapsing 43 GPL selector entries into 28 distinct `(group, pat)` buckets (−30 `F::mul`), `0x4400_0000` tag-base factoring, `DenseDot` in copy/`active`, pack-before-multiply in `add_schedule_lanes_24` (−32 `F::mul`), `red1` in `internal_linear_lazy_24_f` (max shift 22 ≪ 31), unrolled 3-term M31 dot in `eval_full_24_f` | 1,267,618 | −26,209 | −96,945 | +32,381 | 34 | Retained |
| *rej-4a* | *Multi-accumulator `DenseDot` arrays in `accum_inactive_and_mask_f` (10 live), `ood_dots` (12 live), and `line_sums_half_g` (5 live)* | *1,271,501* | *+3,883* | *−93,062* | *+28,498* | *34* | *Rejected (SBF register spills)* |
| *rej-4b* | *`Prepared::new` inside the 10-iteration `accum_inactive_and_mask_f` loop alongside `scale_g`* | *1,267,869* | *+251* | *−96,694* | *+32,130* | *34* | *Rejected (`Prepared::new` setup exceeded 3–4 uses)* |
| opt4 | [bincu_opt4_merkle.py](bincu_opt4_merkle.py): 8-byte-aligned 40-byte ping-pong `PrefixedNode` buffers (`[6..8] = [0x52, 2]`, `[8..40]` digest) cutting parent syscalls from 3 slices to 2 slices with zero `tmp` copy, direct `digest_into` leaves, 2-slice contiguous folded leaf, redundant parity-check removal | 1,248,514 | −19,104 | −116,049 | +51,485 | 34 | Retained |
| opt5 | [bincu_opt5_adapter.py](bincu_opt5_adapter.py): zero-copy canonical statement hashing (`CanonicalPublicSlices` matching `encode_public_bytes()` bit-for-bit without 2,037-byte heap re-encoding), dropping redundant `afterstate.encode()` and duplicate `stmt.validate()` (keeping explicit `live_seq < PAIR_CAPACITY_24`), reusing canonical `pay_bytes` and `afterstate_bytes` in `encode_result_w24` | 1,231,553 | −16,961 | −133,010 | +68,446 | 34 | Retained |
| opt6 | [bincu_opt6_transcript_slices.py](bincu_opt6_transcript_slices.py): contiguous stack-buffer 1-slice/2-slice packing and `digest_into` across all 190 transcript SHA-256 calls (`TranscriptF5`, `sample_ood_f_simul`, `read_state_f5_with_slices`, inlined `queries`) | 1,224,133 | −7,420 | −140,430 | +75,866 | 34 | Retained |
| opt7 | [bincu_opt7_weights_merkle_pair.py](bincu_opt7_weights_merkle_pair.py): lockstep `C1`/`C2` Merkle parent walk (`verify_parents_pair_prefixed_f5`, walking the shared 17-query index array once over 24 levels), plus direct-G semantic contraction (`scale_g`, 17 vs 22 `F::mul_raw` per `k`), `s32`/`s33` CSE, and single-live-accumulator `DenseDot`/`DenseDotGF` in `at_table_g` | **1,208,979** | **−15,154** | **−155,584** | **+91,020** | **34** | **Retained** |

### Solana `sol_sha256` billing and 64-byte versus 66-byte Merkle parent encoding

Inspecting the pinned runtime (`solana-syscalls-4.2.1/src/lib.rs:2551–2597` and `solana-program-runtime-4.2.1/src/execution_budget.rs:205–206`) establishes the exact `sol_sha256` compute-unit formula:

$$\text{CU}_{\text{sha256}}(s_1, \dots, s_m) = 85 + \sum_{i=1}^{m} \max\!\left(10,\; \lfloor |s_i| / 2 \rfloor\right).$$

Two consequences follow directly from this formula and from Merkle–Damgård padding:

1. **No compression-block step at 64 bytes.** In Solana SBF v3, `sol_sha256` bills per slice with a 10-CU floor (`mem_op_base_cost = 10`), not per 64-byte SHA-256 compression block. Furthermore, in standard SHA-256 on the host prover, a 64-byte input still requires two compression blocks because Merkle–Damgård padding appends `0x80` and an 8-byte bit length (64 + 9 = 73 > 64 bytes).
2. **Protocol-preserving elimination of the slice floor.** Passing three slices `[&[0x52, 2], left32, right32]` paid `85 + max(10, 1) + 16 + 16 = 127 CU` per parent (wasting 9 CU on the 2-byte prefix slice on every one of the 1,003 parents) plus a 32-byte `val[w] = tmp` copy. Storing each node in an 8-byte-aligned 40-byte `PrefixedNode` with `[6..8] = [0x52, 2]` and `[8..40]` holding the 32-byte digest (`opt4`) passes two slices `[34 B, 32 B]` costing `85 + 17 + 16 = 118 CU` with zero `tmp` copy, while keeping the exact `[0x52, 2] || left32 || right32` preimage unchanged. Combining `opt4` with the shared `C1`/`C2` lockstep index walk (`opt7`) cut total binary Merkle cost from **214,314 CU** to **184,095 CU** (−30,219 CU).

A 64-byte parent encoding `SHA256(left32 || right32)` would be length-disjoint from every other SHA-256 call in the protocol (leaves have lengths 546 B and 194 B; transcript initial, absorb, squeeze, and advance inputs have lengths 33–36, 38–39, 59, 66, 71, 78, 118, 278, 310, 579, 1,838, 2,037+, 2,439, and 2,598 B; the `ASR24` binding hash has length 489 B; none has length 64). Its remaining incremental saving over `opt4` + `opt7` is estimated at roughly 4,500 CU (1 CU/parent in byte billing plus avoiding the 32-byte sibling copy on right-child nodes). Because the protocol-preserving build already leaves **91,020 CU** of headroom below 1,299,999 CU, we kept explicit `[0x52, 2]` parent domain separation unchanged.

## 3. Section-by-section CU profile (before and after optimisation)

We instrumented disposable copies of both the unoptimised baseline (`base`) and the final seven-overlay build (`opt7`) with [bincu_profile.py](bincu_profile.py) using the static `sol_log_64_` / `sol_log_compute_units_` marker pair from [REMAINDER.md](REMAINDER.md) (magic `0x42494e43`). Adjacent markers 1 and 2 at program entry measured an empty-bracket overhead of exactly **210 CU** on both builds. Subtracting 210 CU per bracket yields a profiled net sum of **1,364,787 CU** for baseline (vs uninstrumented 1,364,563 CU, diff +224 CU or 0.016%) and **1,209,179 CU** for `opt7` (vs uninstrumented 1,208,979 CU, diff +200 CU or 0.017%), matching the −155,584-CU uninstrumented reduction to within 24 CU across all 35 sections ([bincu-profile.csv](bincu-profile.csv)).

| Section on signed `SPL-withdrawal-fee37` (measured, net of 210-CU bracket) | Baseline CU | Final `opt7` CU | Delta, CU |
|---|---:|---:|---:|
| Pool pre-CPI and CPI invocation | 49,708 | 49,708 | 0 |
| ASQ24 decode and account checks | 1,085 | 1,086 | +1 |
| Master, registry, and checkpoint PDAs | 11,522 | 11,522 | 0 |
| Lane/afterstate decode and statement build | 17,541 | 9,890 | −7,651 |
| Canonical word scan (`canonical_scan_f5`) | 21,666 | 14,620 | −7,046 |
| Public statement serialisation and initial SHA-256 | 5,902 | 1,263 | −4,639 |
| Semantic transcript rows 0..16 | 12,363 | 9,208 | −3,155 |
| Semantic rows 17..26 (10 Horner rounds + 30 SHA-256) | 84,508 | 74,419 | −10,089 |
| Row 27 terminal claims decode (120 F elements) | 6,356 | 6,355 | −1 |
| Terminal setup and `Selectors24` | 2,722 | 2,723 | +1 |
| Poseidon2 width-24 AIR (`evaluate_poseidon24_quad_f`) | 119,343 | 114,432 | −4,911 |
| Semantic constraint packing (`semantic_packed_24`) | 72,801 | 65,552 | −7,249 |
| Dual LogUp copy check (`evaluate_pair_with_selectors_24`) | 122,902 | 113,641 | −9,261 |
| Theta Horner, equality product, μ weighting, mask check | 12,894 | 12,583 | −311 |
| Simultaneous 3-point OOD sampler (`sample_ood_f_simul`) | 8,502 | 8,369 | −133 |
| G-aff column coefficients (`sample_affine_g`, 58 SHA-256) | 18,804 | 16,925 | −1,879 |
| Opening transcript (`kappa`, `alpha0`, `alpha1`, `queries`, `rho`) | 7,773 | 5,839 | −1,934 |
| Commuted G claim batching (`batch_parts_and_horner_g_commuted`) | 48,259 | 47,494 | −765 |
| Query geometry and 5 inverse hint checks | 5,883 | 5,883 | 0 |
| Query batch weights and fold projections (`projected_f5`) | 8,744 | 8,740 | −4 |
| First-fold aggregation (`joint_base_g`) | 240,881 | 182,528 | −58,353 |
| Second-fold line sums and cubic (`line_sums_and_cubic_g`) | 56,898 | 56,864 | −34 |
| Two G relation fold rounds (`finish_relation_round_g`) | 10,098 | 10,098 | 0 |
| Final sumcheck 6 rounds (`final_rounds_g`) | 12,199 | 11,576 | −623 |
| Final equality tables (`equality_tables_f5`) | 16,123 | 15,989 | −134 |
| Final message evaluation (`final_message_at_g`) | 25,280 | 25,279 | −1 |
| Final opening weights (`PointWeightsF5W24::at_table_g`) | 106,188 | 102,302 | −3,886 |
| Query weight MLE (`query_weight_mle_pairs_f5`) | 21,005 | 21,005 | 0 |
| Final residual check (`f_at * combined == current`) | 946 | 946 | 0 |
| Binary Merkle trees C1 and C2 (34 leaves + 658 parents) | 148,145 | 123,976 | −24,169 |
| Binary Merkle folded tree (17 leaves + 297 parents) | 66,169 | 60,119 | −6,050 |
| Return data encoding (`encode_result_w24`) | 3,849 | 498 | −3,351 |
| Solana `set_return_data_v1` syscall | 112 | 112 | 0 |
| Call-boundary glue and shape/key checks | 611 | 630 | +19 |
| Pool post-CPI settlement and SPL transfers | 17,005 | 17,005 | 0 |
| **Total profiled net CU** | **1,364,787** | **1,209,179** | **−155,608** |
| **Uninstrumented transaction CU (measured)** | **1,364,563** | **1,208,979** | **−155,584** |

## 4. Strict signed matrix, negative tests, and native validation

### Strict signed eight-payment LiteSVM matrix (`1,299,999` CU limit, sigverify on)

We rebuilt `f5w24_matrix` against the final `opt7` source tree and executed all eight signed payments with fresh proofs and no diagnostic override (`signed_cu_limit = 1,299,999`, `replay_unchanged = true`, `proof_bytes = 60,972`, `return_data_bytes = 888`, wall time `5:59.92`, peak RSS `62,764 KiB`, 0 swaps; [bincu-evidence/matrix-final-strict.json](bincu-evidence/matrix-final-strict.json)). Every proof SHA-256, return-data SHA-256, and post-settlement balance matched the unoptimised baseline bit-for-bit.

| Payment case | Baseline CU (1.4M diag) | Final `opt7` CU (strict 1,299,999) | Delta, CU | Headroom below 1,299,999 | Proof bytes | Tx bytes | Proof SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | 1,346,192 | 1,188,552 | −157,640 | +111,447 | 60,972 | 1,462 | `2ed9adb3d749...` |
| `SPL-transfer-fee37` | 1,354,971 | 1,198,352 | −156,619 | +101,647 | 60,972 | 1,627 | `aeb3b532863c...` |
| `SPL-withdrawal-fee0` | 1,355,570 | 1,198,784 | −156,786 | +101,215 | 60,972 | 1,627 | `6625d5359ab7...` |
| `SPL-withdrawal-fee37` | 1,364,563 | **1,208,979** | −155,584 | **+91,020** | 60,972 | 1,660 | `df439886bc22...` |
| `SOL-transfer-fee0` | 1,341,158 | 1,185,604 | −155,554 | +114,395 | 60,972 | 1,462 | `9e89edbaad72...` |
| `SOL-transfer-fee37` | 1,345,114 | 1,188,991 | −156,123 | +111,008 | 60,972 | 1,528 | `6ee3044d43de...` |
| `SOL-withdrawal-fee0` | 1,346,223 | 1,188,670 | −157,553 | +111,329 | 60,972 | 1,528 | `a4095519f62d...` |
| `SOL-withdrawal-fee37` | 1,352,645 | 1,194,707 | −157,938 | +105,292 | 60,972 | 1,561 | `ac86e31c349d...` |

### Signed negative and root-history rollover suite (`f5h_negative`)

All **48 / 48** signed LiteSVM negative and root-history rollover tests passed against the final `opt7` verifier ELF (`267780b7...`) and unchanged `F5H` pool ELF (`a0f5175f...`) at the strict 1,299,999-CU limit (wall time `2:57.89`, peak RSS `65,564 KiB`, 0 swaps; [bincu-evidence/negative-48.json](bincu-evidence/negative-48.json)). All 42 negative tests (22 adapter identity, PDA, metadata, and V1/V2 registry checks plus 20 pool account, marker, rent, mint, delta, and root-page checks) rejected with account state unchanged. All six positive checks succeeded with at least 87,805 CU of headroom below 1,299,999 CU: `adapter_baseline_v2_ok` (1,143,845 CU), `adapter_v1_flag_clear_valid_ok` (1,140,479 CU), `pool_spl_baseline_ok` (1,208,979 CU), `pool_root_page_genesis_ok` (1,210,802 CU), `pool_marker_prefunded_succeeds` (1,211,925 CU), and `pool_rollover_boundary_ok` (**1,212,194 CU**, headroom +87,805 CU).

### Native verification, rank guard, and mutation suite (`bincu_fixture`)

Running the final release `bincu_fixture` on both withdrawal and transfer completed in `1:31.72` with peak RSS **38,964 KiB** and 0 swaps:

- **Algebraic differentials:** 2,000+ random and extremal `Decic` arithmetic and inversion tests passed; 8 `PointWeightsF5W24::at_table_g` trials matched naive `dual_raw_g` exactly; binary Merkle worst-case sibling capacities (`[338, 338, 306]`) verified.
- **Withdrawal fixture:** `proof_bytes = 60,972`, `attempt = 0`, `round_ranks = [271, 1, 271]`, `joint_ranks = [445, 446, 446]`, `base_trace_guard = 27x103`, `ood_non_m = [30, 30, 30]/30`, `used_sibs = [329, 329, 297]/[338, 338, 306]`, `sha_calls = 1,244` (`transcript = 190`, `leaves = 51`, `parents = 1,003`), `sha_bytes = 104,171`, `mutations = 561/561` rejected, `sha256 = b6690a6d983f476c332cede264732818f0b05cb90920470ddd4dd3ae94cc27b8` (identical to baseline).
- **Transfer fixture:** `proof_bytes = 60,972`, `attempt = 0`, `round_ranks = [271, 1, 271]`, `joint_ranks = [445, 446, 446]`, `base_trace_guard = 27x103`, `ood_non_m = [30, 30, 30]/30`, `used_sibs = [316, 316, 284]/[338, 338, 306]`, `sha_calls = 1,205` (`transcript = 190`, `leaves = 51`, `parents = 964`), `sha_bytes = 101,597`, `mutations = 561/561` rejected, `sha256 = 16ceb8f3b916ec41dc9e05f3213eda547f531a97554ecd8f8508a4fe8467f2b3` (identical to baseline).

## 5. Reproduction and evidence

All build-host runs executed on `BUILD_USER@BUILD_HOST` in a dedicated sibling workspace inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j 3`, release builds only, zero swap, LiteSVM only, and no deployment or network transactions. Reconstructing the full `opt7` source tree from pinned commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via `bash docs/v2-128/prepare_bincu.sh <new_dir> opt7` matched all 14 hashes in [bincu-sources.sha256](bincu-sources.sha256) bit-for-bit against the build-host tree.

- Reconstruction and overlays: [prepare_bincu.sh](prepare_bincu.sh), [bincu_gaff.py](bincu_gaff.py), [bincu_opt1_joint_base.py](bincu_opt1_joint_base.py), [bincu_opt2_field_wide.py](bincu_opt2_field_wide.py), [bincu_opt3_terminal.py](bincu_opt3_terminal.py), [bincu_opt4_merkle.py](bincu_opt4_merkle.py), [bincu_opt5_adapter.py](bincu_opt5_adapter.py), [bincu_opt6_transcript_slices.py](bincu_opt6_transcript_slices.py), [bincu_opt7_weights_merkle_pair.py](bincu_opt7_weights_merkle_pair.py), [bincu_profile.py](bincu_profile.py), [bincu_fixture.rs](bincu_fixture.rs).
- Tables and redacted evidence: [bincu-steps.csv](bincu-steps.csv), [bincu-profile.csv](bincu-profile.csv), [bincu-sources.sha256](bincu-sources.sha256), [bincu-evidence/matrix-base-diag.json](bincu-evidence/matrix-base-diag.json), [bincu-evidence/matrix-final-strict.json](bincu-evidence/matrix-final-strict.json), [bincu-evidence/negative-48.json](bincu-evidence/negative-48.json), [bincu-evidence/prof-base.log](bincu-evidence/prof-base.log), [bincu-evidence/prof-final.log](bincu-evidence/prof-final.log), [bincu-evidence/host-receipt.txt](bincu-evidence/host-receipt.txt).
- Artifact manifest: [bincu.sha256](bincu.sha256) (verify from `docs/v2-128/` with `shasum -a 256 -c bincu.sha256`).
