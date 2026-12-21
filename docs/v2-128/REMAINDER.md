# Remainder profile, protocol-preserving savings and quintic widening measurements

When every top-level section of the fee-37 SPL withdrawal is bracketed and measured in SBF v3, a single-transaction native quintic verifier over F = M31[X]/(X⁵ − X − 6) with width-24 Poseidon2 (`d = 10` digest limbs), full F-valued out-of-domain sampling and single-column F masking projects to **1,137,193 CU** at 36 columns (**132,807 CU** below the 1,270,000-CU headroom objective and **162,806 CU** below the 1,299,999-CU strict limit), or **1,167,902 to 1,169,902 CU** at 40 columns when adding four auxiliary partial-round witness columns so that 30 Poseidon2 rounds remain inside 16-row blocks and a 1,024-row trace. Earlier component totals in [QUINTIC.md](QUINTIC.md) held 847,624 CU fixed at eight-limb E cost and therefore missed roughly 220,000 CU of extension-field arithmetic inside the unmeasured remainder and opening folds. On the complete eight-limb E build, five protocol-preserving Python overlays lower the signed diagnostic SPL withdrawal from **1,712,102 CU** to **1,676,450 CU** (saving **35,652 CU**, of which **19,222 CU** are field-independent and transfer directly to F) while keeping proof bytes unchanged at 102,763, keeping native verification and all 247 mutations per proof green on both fixtures, and keeping SBF frame diagnostics at 34. Verification and settlement remain in one transaction. Target not yet established: the quintic totals combine the full-transaction E profile with standalone SBF v3 component prototypes rather than an integrated native-F verifier ELF, and proving more than 128 bits of classical security without grinding still requires closing adaptive list binding, V2 copy candidate charges, an effective extractor and abort budget, shared-oracle adaptive transport, accepted-run source refinement, joint adaptive privacy simulation, and an assessment of SHA-256 tree collision resistance above 2¹²⁸.

Throughout this note, p = 2³¹ − 1, M = F_p, K = F_(p⁴), E = F_(p⁸) and F = M[X]/(X⁵ − X − 6). Every quantity is labelled as measured, estimated or proved.

## 1. Full-transaction profile of the OPENING2 withdrawal

We added 81 `sol_log_64` and `sol_log_compute_units` markers across `programs/r1-cost-probe/src/lib.rs`, `r1_pool_adapter_owned.rs`, `crates/aspis-r1-cost-probe/src/one_tx.rs`, `point_verify.rs`, `verifier.rs` and `crates/aspis-statement/src/pool_v1/point_terminal.rs` using [rest_profile.py](rest_profile.py) on a disposable copy of the pinned [OPENING2](OPENING2.md) source tree. On the signed fee-37 SPL withdrawal under the 2,000,000-CU diagnostic budget, the instrumented ELF (`rest_prof.so`, 34 frame diagnostics) consumed **1,728,982 CU** with an identical 792-byte ASR8 return hash (`3fb5eb3253af1dba7eec9ec148c95cd110be36ee714af054bcab50d4a1359b07`) and balances (`713,000`, `54,000`, `273,000`). Adjacent markers `M1` and `M2` at program entry measured an empty-bracket overhead of exactly **210 CU**. Subtracting `81 × 210 = 17,010 CU` yields a profiled net sum of **1,711,972 CU** across all 52 rows of [rest-profile.csv](rest-profile.csv), agreeing with the uninstrumented OPENING2 total (1,712,102 CU) to within **−130 CU** (0.008%).

The four top-level groups match OPENING2 closely: the seven previously bracketed terminal and Horner sections sum to 864,494 CU (OPENING2: 864,478 CU), opening batching and query folds sum to 275,158 CU (OPENING2: 275,171 CU), Merkle authentication sums to 123,912 CU (OPENING2: 123,930 CU), and the previously unbracketed remainder sums to **448,408 CU** (OPENING2: 448,523 CU). Partitioning those 448,408 CU by field dependence shows that **271,853 CU (60.6%)** is pure eight-limb E arithmetic, **32,227 CU (7.2%)** is partially field-dependent (byte-length-dependent canonical scanning and round-record hashing), and only **144,328 CU (32.2%)** is field-independent.

| Section (all values measured in SBF v3, net of 210-CU bracket) | Net CU | OPENING2 group | Field dependence |
|---|---:|---|---|
| Pool pre-CPI and CPI invocation | 51,445 | Remainder | Field-independent |
| Proof account snapshot copy (103 KB) | 490 | Remainder | Field-independent |
| Other six account snapshots and `Clock::get` | 949 | Remainder | Field-independent |
| ASQ8 request decode and output lane | 862 | Remainder | Field-independent |
| ASQ8 account authentication and PDA derivations | 15,573 | Remainder | Field-independent |
| Proof buffer header and afterstate scan (`scan_proof_buffer`) | 3,131 | Remainder | Field-independent |
| Statement reconstruction and first validation | 2,274 | Remainder | Field-independent |
| Redundant second statement validation | 2,036 | Remainder | Field-independent |
| Packed proof header check (`parse_packed_shape`) | 19 | Remainder | Field-independent |
| Canonical limb word scan (`canonical_scan_words`) | 12,062 | Remainder | Partially field-dependent |
| Compact semantic and `y1` heap expansion (`prepare_packed`) | 2,537 | Remainder | Field-independent |
| Public statement re-encoding (`public.public_bytes()`) | 6,927 | Remainder | Field-independent |
| Initial statement and root SHA-256 | 1,005 | Remainder | Field-independent |
| Semantic transcript rows 0..14 (45 SHA-256, parse, 15 samples) | 11,862 | Remainder | Field-independent |
| Semantic transcript rows 15..24 excl. Horner (30 SHA-256, parse, 10 samples) | 20,165 | Remainder | Partially field-dependent |
| Ten Horner rounds and decoding | 96,170 | Measured-7 | Field-dependent |
| Row 25 terminal claims decode (116 E elements) | 8,742 | Remainder | Field-dependent |
| Terminal entry setup (before `Selectors`) | 2,351 | Remainder | Field-dependent |
| Five terminal sections (`Selectors`..`Constraint combination`) | 623,651 | Measured-7 | Field-dependent |
| Terminal equality product and μ weighting (`105->48`) | 13,707 | Remainder | Field-dependent |
| Mask combine and terminal equality check (`48->49`) | 728 | Remainder | Field-dependent |
| OOD transcript and K `circle_sample` (2 draws) | 6,681 | Remainder | Field-dependent |
| Opening transcript (`gamma`..`rho`, 8-block `queries`) | 9,928 | Remainder | Field-independent |
| Column batch powers `gamma^0..28` (`powers::<29>`) | 12,992 | Remainder | Field-dependent |
| Terminal claim batching `parts[1..4]` (116 naive E muls) | 60,079 | Remainder | Field-dependent |
| OOD endpoint batching `parts[5..6]` and `horner_claim` | 23,760 | Remainder | Field-dependent |
| Query geometry and five inverse hint checks (`checked_geometry`) | 5,883 | Remainder | Field-independent |
| Opening batching weights (`wide_batch`) | 3,729 | Opening | Field-independent |
| Query fold projections (`projected`) | 7,711 | Opening | Partially field-dependent |
| First-fold aggregation (`joint_base`) | 206,640 | Opening | Field-dependent |
| Second-fold line sums and cubic (`line_sums`, `cubic`) | 57,078 | Opening | Field-dependent |
| Two opening fold relation rounds (`finish_relation_round`) | 8,604 | Remainder | Field-dependent |
| Final sumcheck claim batch challenge λ | 764 | Remainder | Field-independent |
| Final six quadratic sumcheck rounds (`final_rounds`) | 12,972 | Remainder | Field-dependent |
| Final equality tables `eq[0..64]` and `digits` | 36,229 | Remainder | Field-dependent |
| Final message evaluation (`final_message_at`, 64 `EbyEDot`) | 40,539 | Remainder | Field-dependent |
| Final opening weights (`PointWeights`) | 144,673 | Measured-7 | Field-dependent |
| Query weight MLE (`query_weight_mle_pairs`, 17 queries) | 43,310 | Remainder | Field-dependent |
| Final sumcheck residual check | 1,159 | Remainder | Field-dependent |
| Merkle key sorting and three 8-ary trees (`C1` 43,855, `C2` 40,894, folded 38,684, keys 479) | 123,912 | Merkle | Partially field-dependent |
| Return result validation and encoding (`emit_result`) | 6,607 | Remainder | Field-independent |
| Solana `set_return_data_v1` syscall | 112 | Remainder | Field-independent |
| Pool post-CPI settlement and SPL transfers | 21,472 | Remainder | Field-independent |
| Call-boundary glue (adapter and verifier internal returns) | 767 | Remainder | Field-independent |
| **Total profiled net CU (uninstrumented: 1,712,102; diff −130)** | **1,711,972** | — | **233,285 indep. / 78,622 part. / 1,400,065 dep.** |

Two direct findings stand out in the profile. First, copying the 103-KB proof buffer in `OwnedAccount::snapshot` cost only **490 CU** because SBF `sol_memcpy` charges `max(10, len / 250)` CU, whereas redundant adapter validation, re-encoding and statement serialisation (`scan_proof_buffer` re-encoding all 688 already-canonical afterstate bytes, duplicate `validate_pool_v1_pair_forest_terminal_statement_v1`, duplicate `validate_pool_v1_pair_forest_terminal_result_against_statement_v1`, and `public_bytes` growing a `Vec` from zero capacity across ~400 four-byte pushes) cost over 13,000 CU combined. Second, `Prepared::from_point` (96,831 CU for `powers::<29>` and `parts[1..6]`) and `final_sumcheck_checks` outside `PointWeights` (134,209 CU across `final_rounds`, `equality_tables`, `final_message_at` using four-`Q::Dot` `EbyEDot` at 633 CU per term, and `query_weight_mle_pairs` multiplying 5-limb `wide_batch` weights through full 8×8 `EbyEDot`) accounted for 231,040 CU of eight-limb E arithmetic inside the unmeasured remainder.

## 2. Protocol-preserving reductions on the complete E build

We implemented five reproducible Python overlays on the OPENING2 E source tree, keeping proof bytes, transcript messages and every acceptance or rejection condition unchanged. Every step compiled with 34 SBF frame diagnostics and returned the identical ASR8 digest and balances on the signed fee-37 SPL withdrawal. Two intermediate `DenseDot` experiments caused SBF register spills and were rejected; [rest-opt-steps.csv](rest-opt-steps.csv) retains all nine measured builds.

| Step | Overlay and mechanism | Signed diag SPL CU | Step delta, CU | Cumulative delta, CU | Field dependence | Status |
|---|---|---:|---:|---:|---|---|
| Base | OPENING2 baseline (`4aa6d6b4...`) | 1,712,102 | 0 | 0 | Baseline | Retained |
| opt1 | [rest_opt1_adapter.py](rest_opt1_adapter.py): zero-copy proof borrow, skip unused checkpoint copy, drop duplicate statement validation, drop redundant afterstate re-encode and result re-validation, zero-copy rows 0..25 in `prepare_packed`, pre-allocated `public_bytes` | 1,698,955 | −13,147 | −13,147 | Field-independent | Retained |
| opt2 | [rest_opt2_transcript.py](rest_opt2_transcript.py): lazy early-exit `Transcript::queries` (3 blocks instead of 8, saving 10 SHA-256 calls: −1,390 CU alone), u64 word-level `decode_row25`, single-load canonical check in `wide_round` (−1,112 CU) | 1,696,453 | −2,502 | −15,649 | Mostly field-independent | Retained |
| opt3 | [rest_opt3_merkle.py](rest_opt3_merkle.py): zero-copy multi-slice `sol_sha256` in 8-ary `oct_parents` (removing the 258-byte stack copy buffer per parent) and reference salt slices in `batch_leaf` | 1,691,768 | −4,685 | −20,334 | Field-independent | Retained |
| *rej-4* | *Inline / out-of-line `DenseDot` + `EbyKDot` in `Prepared::from_point`* | *1,699,774* | *+808* | *−12,328* | *Field-dependent* | *Rejected* |
| opt4 | [rest_opt4_batch.py](rest_opt4_batch.py): skip `j = 0` multiplication (`g[0] = 1`) in `parts[1..6]` | 1,687,528 | −4,240 | −24,574 | Field-dependent | Retained |
| *rej-5* | *Inline `DenseDot` in `final_message_at` + 5-limb `query_weight_mle_pairs`* | *1,680,366* | *−7,162* | *−31,736* | *Field-dependent* | *Superseded* |
| opt5 | [rest_opt5_final.py](rest_opt5_final.py): out-of-line direct `E::mul`+`add` in `final_message_at` (beating `DenseDot` by 3,916 CU on SBF v3) and 5-limb `EbyKDot` + scalar accumulator in `query_weight_mle_pairs` | **1,676,450** | **−11,078** | **−35,652** | Field-dependent | Retained |

On the final retained five-overlay tree (`rest_final.so`, `b8ca65185ecea43d2368400e5c04f0a9ef5cf6475a75503c05aa834419b98839`), native release `opening_fixture` verified both complete 102,763-byte proofs with unchanged digests (`1408a86c...` for withdrawal and `29a07518...` for transfer) and rejected all 247 mutations per proof. Removing `opt4` and `opt5` leaves **19,222 CU** of strictly field-independent savings (`opt1` −13,147, `opt2` lazy queries −1,390, `opt3` multi-slice Merkle −4,685) that apply unchanged to a native quintic verifier, without relying on `opt2`'s E-specific `decode_row25` / `wide_round` saving (−1,112 CU).

### Protocol-changing candidates (not implemented)

Several further reductions would change the wire format, transcript schedule or tree structure, so we did not implement them.

1. **Transcript absorb-squeeze consolidation (estimated −7,000 to −9,000 CU):** every single-challenge row currently issues three SHA-256 syscalls (`absorbed = H(state || [0, tag] || payload)`, `block = H(absorbed || [1])`, `state = H(absorbed || [2])`), and the 13 empty-payload rows (`0, 1, 3..=13`) issue 39 SHA-256 calls. Consolidating single-challenge draws to one domain-separated hash per row or drawing the 13 empty-payload challenges from one absorbed seed removes roughly 60 to 66 SHA-256 syscalls. Under the random-oracle model, preserving distinct domain tags keeps classical soundness unchanged, but the transcript specification and extractor schedule change.
2. **Direct statement hashing without `public_bytes` re-encoding (estimated −4,000 to −5,000 CU):** hashing the already-authenticated ASQ8 request and account slices directly instead of re-serialising `public_bytes()` avoids the remaining serialisation loop. Binding requires a proved bijection between the hashed slices and the payment statement.
3. **16-ary Merkle trees instead of 8-ary (estimated +47,000 CU net worse, rejected analytically).** Reducing 8 levels to 6 cuts roughly 95 SHA-256 base syscall charges (~8,000 CU saved), but each 16-ary parent hashes 15 siblings (480 bytes) instead of 7 siblings (224 bytes), adding 1,088 bytes per path (~+55,000 CU in SHA byte cost and ~+55 KB in proof size). Eight-ary trees remain near the SBF CU minimum.
4. **Merging trees `C1` and `C2` into one Merkle tree (unsound, rejected).** Although `C1` (43,855 CU) and `C2` (40,894 CU) open the same 17 query positions, `C2` commits the copy helper column `H` that depends on `(λ, χ)` drawn after `C1` is committed. Merging the two trees would allow the prover to choose `C1` after seeing `(λ, χ)`, breaking copy-check soundness.
5. **Widening Merkle digests beyond 256 bits (estimated +95,000 CU if doubled).** SHA-256 has a generic birthday collision scale of 2¹²⁸. If an eventual security contract requires tree authentication collision resistance strictly above 2¹²⁸ (for instance 384-bit truncated SHA-512 or two domain-separated SHA-256 calls per parent), adding one extra 256-byte hash per internal node would cost roughly +95,000 CU, which fits within the ~100,000 to 133,000 CU native quintic headroom reported below.

## 3. Quintic prototypes for F OOD inversions, remaining F sections and width-24 widening

To replace the remaining estimates in [QUINTIC.md](QUINTIC.md) (`+2,000..+6,000 CU` for F OOD inversions and `+58,000..+95,000 CU` for non-Poseidon width-24 widening) and measure every newly exposed F-dependent section, we built [rest_quint_bench.py](rest_quint_bench.py) in a new sibling workspace `rest-quint-20261213`. Native release differential tests (`rest_quint_diff`, 22.23 s, peak RSS 579,788 KiB, 0 swaps) passed 10,000 Itoh–Tsujii inversions `inv_f`, 1,000 F-valued circle points `x² + y² = 1` with subfield rejection, 100 cases of `equality_tables_f` and `query_weight_mle_pairs_f`, 20 cases each of `joint_base_f<26>`, `joint_base_f<34>` and `joint_base_f<38>` against direct naive F folding, 50 cases of `line_sums_and_cubic_f`, and `batch_parts_and_horner_f`. All 18 SBF v3 LiteSVM runs (6 modes × 3 seeds 17, 23, 31) passed with zero stack frame overflows in all quintic and diagnostic functions ([rest-quint-sections.csv](rest-quint-sections.csv)).

### Itoh–Tsujii inversion and F OOD sampling (Mode 0)

In F = M[X]/(X⁵ − X − 6), the Frobenius maps `φ₁(x) = x^p` and `φ₂(x) = x^(p²)` are fixed 5 × 5 linear maps over M31. Computing `a = φ₁(x) · φ₂(x) = x^(p + p²)`, `b = φ₂(a) = x^(p³ + p⁴)` and `adj = a · b = x^(p + p² + p³ + p⁴)` requires only two `F::mul` calls and three Frobenius linear maps; the norm `N(x) = x · adj ∈ M` is a five-product constant term, inverted by a 35-multiplication addition chain in M31 and multiplied back by `adj.mul_m31`. In SBF v3 across 128 dependent iterations, `inv_f` measured **1,257.52 CU per inversion**. The complete two-draw counter-redraw F OOD sampler (including six `sol_sha256` calls, `ordinary_sample_f`, subfield rejection, two `inv_f` calls, rational circle coordinates and `z₀ ≠ z₁`) measured **6,707 CU** at width-16 record sizes (2,245 B + 565 B) and **7,109 CU** at width-24 sizes (2,885 B + 725 B), only **+428 CU** above E's old K-valued OOD sampler (6,681 CU).

### Newly exposed F remainder and opening folds (Modes 1 and 2)

| Section (median across seeds 17, 23, 31 in SBF v3) | E in full-tx profile, CU | Native F width-16 (28 cols), CU | Native F width-24 (36 cols), CU | Native F w24+4aux (40 cols), CU |
|---|---:|---:|---:|---:|
| Row 25 terminal claims decode (`116 E` vs `112 / 144 / 160 F`) | 8,742 | 5,922 | 7,585 | 8,417 *(scaled +832)* |
| Column batch powers `gamma^0..(C−1)` | 12,992 | 5,105 | 6,581 | 7,319 *(scaled +738)* |
| Claim batching `parts[1..6]` + `horner_claim` (incl. full F OOD endpoints) | 83,839 | 34,447 | 44,036 | 48,831 *(scaled +4,795)* |
| Two opening fold relation rounds (`finish_relation_round`) | 8,604 | 2,737 | 2,737 | 2,737 |
| Final six quadratic sumcheck rounds (incl. 18 SHA-256) | 12,972 | 7,192 | 7,192 | 7,192 |
| Final equality tables `eq[0..64]` and `digits` | 36,229 | 15,415 | 15,415 | 15,415 |
| Final message evaluation (`final_message_at`, 64 terms) | 40,539 | 11,857 | 11,857 | 11,857 |
| Query weight MLE (`query_weight_mle_pairs`, 17 queries, full F `rho^i`) | 43,310 | 20,237 | 20,237 | 20,237 |
| Final residual combination and check | 1,159 | 556 | 556 | 556 |
| Opening batching weights (`wide_batch_f`, row 65 SHA + `rho^0..16`) | 3,729 | 3,824 | 3,824 | 3,824 |
| Query fold projections (`projected_f`) | 7,711 | 5,912 | 5,912 | 5,912 |
| First-fold aggregation (`joint_base_f`: 26 / 34 / 38 base + 2 F) | 206,640 | 183,526 | 225,505 | 246,287 |
| Second-fold line sums and cubic (`line_sums_and_cubic_f`) | 57,078 | 31,067 | 31,067 | 31,067 |

Three structural effects explain the large F savings here. First, `Prepared::from_point` drops from 105,573 CU (including row 25 decode) to 45,474 CU at 28 columns and **58,202 CU** at 36 columns, even after moving `parts[5..6]` onto full F-valued OOD endpoints. Second, the two relation rounds and final sumcheck outside `PointWeights` drop from 142,813 CU in E to **57,994 CU** in F (−84,819 CU). Third, inside opening folds, `line_sums` drops from 57,078 CU to **31,067 CU** because folded openings store 5-limb F elements rather than 8-limb E elements, and `joint_base_f<26>` drops from 206,640 CU (38 M31 lanes in E) to **183,526 CU** (36 M31 lanes in F width-16), so even after widening by +8 base columns to `joint_base_f<34>` (**225,505 CU**, delta **+41,979 CU**), total width-24 F opening folds (**266,308 CU**) remain 8,850 CU cheaper than E's width-16 opening folds (275,158 CU).

### Non-Poseidon width-24 widening deltas in F (Modes 3, 4 and 5)

Direct inspection of `point_copy.rs` showed that `pattern_values_windowed` compresses every digest copy link through four `d`-limb windows (`window_0`, `window_1`, `window_2`, `window_8`) into a single scalar per link before running the 136-link selector-tensor contraction. Widening digests from `d = 8` to `d = 10` (with 20-limb pair-compression inputs fitting inside width-24 Poseidon2) therefore adds zero copy links (in fact two-permutation note commitment needs slightly fewer links than three-permutation width-16) and widens only the four windows from 8 limbs to 10 limbs. In Mode 3, the unmodified width-16 control `bench_copy_one` reproduced 122,990 CU (QUINTIC.md: 122,970 CU), while `pattern_values_w24_f` measured 12,273 CU against 10,414 CU for `pattern_values_w16_f`, giving an exact measured copy-widening delta of **+1,859 CU**.

In Mode 4, the unmodified width-16 payment control reproduced 72,490 CU (QUINTIC.md: 72,633 CU). Widening `semantic_packed` from `(width=16, rate=8, d=8)` to `(width=24, rate=14, d=10)` adds eight initial lanes, eight absorption lanes, four base-4 packed lanes, four path limbs and a third base-4 packed public-digest group across all 45 public digests, measuring **+10,163 CU** (`payment_w24_extra_f`). Widening Horner constraint combination from 28 to 35 constraints measured **+1,393 CU** (`5,650 → 7,043 CU`).

In Mode 5, real `sol_sha256` leaf hashing across 17 queries and all three trees measured **24,801 CU** for E width-16 (`480 + 128 + 128` B), **24,121 CU** for F width-16 (`496 + 80 + 80` B, −680 CU because `C2` and folded leaves shrink from 128 B to 80 B), **25,209 CU** for F width-24 (`624 + 80 + 80` B, **+1,088 CU** vs F width-16 and only **+408 CU** vs E width-16), and **25,753 CU** for F width-24 plus four auxiliary partial-round columns (`688 + 80 + 80` B, +952 CU vs E width-16). Canonical word scanning over the opening/round regions measured **11,656 CU** for E width-16 (15,504 B), **8,976 CU** for F width-16 (11,920 B, −2,680 CU) and **10,704 CU** for F width-24 (14,224 B, **+1,728 CU** vs F width-16 and −952 CU vs E width-16).

Summing every non-Poseidon width-24 widening delta from native F width-16 (28 columns) to native F width-24 (36 columns, `d = 10`) gives **+71,340 CU** (`+41,979` `joint_base`, `+12,728` row-25/gamma/batching, `+10,163` payment constraints, `+1,859` copy windows, `+1,728` canonical scan, `+1,393` constraint combination, `+1,088` leaf hashing, `+402` OOD record hashing), tightening the earlier `+58,000..+95,000 CU` estimate to a single directly measured figure. Adding four auxiliary partial-round columns (40 columns total) so that 30 Poseidon2 rounds fit inside 16-row blocks without doubling the trace to 2,048 rows adds **+20,782 CU** (measured) in `joint_base_f<38>`, **+544 CU** (measured) in leaf hashing, **+7,383 CU** (scaled from the measured 28→36 column deltas for row-25 decode, gamma powers, claim batching, canonical scan and OOD hashing), and an estimated **+2,000 to +4,000 CU** for wiring four partial rounds per row over the same 22 S-boxes.

## 4. Updated single-transaction total and verdict

Combining the full-transaction E profile (after the 19,222 CU of field-independent savings from `rest_opt1`–`rest_opt3`) with the directly measured F terminal, remainder, fold, OOD and width-24 sections gives **1,038,805 CU** for native F width-16 (28 columns), **1,137,193 CU** for native F width-24 (36 columns, `d = 10`), and **1,167,902 to 1,169,902 CU** for native F width-24 with four auxiliary partial-round columns (40 columns, `d = 10`, retaining 1,024 trace rows). The complete component-by-component table is recorded in [QUINTIC.md](QUINTIC.md#4-single-transaction-totals-and-verdict).

On these component-summed SBF v3 measurements, one single transaction fits below 1,270,000 CU in native quintic F, leaving **132,807 CU** of headroom below 1,270,000 CU at 36 columns and roughly **100,000 CU** of headroom at 40 columns (roughly 130,000 to 163,000 CU below the strict 1,299,999-CU limit). Even without `rest_opt1`–`rest_opt3`, both width-24 quintic configurations remain 81,000 to 114,000 CU below 1,270,000 CU. Eight-limb E remains at 1,676,450 CU even at width 16 before E-OOD and width-24 widening, and does not fit in one transaction.

## 5. Reproduction and evidence

Work ran on branch `v2-128-rest` over pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in two new build-host siblings on `BUILD_USER@BUILD_HOST`: `/home/BUILD_USER/project-offloads/v2-smoke.Z4CgcQve/rest-20261213` (copied from `review-1797176133749`, patched to match all 55 hashes in [opening2-sources.sha256](opening2-sources.sha256)) and `/home/BUILD_USER/project-offloads/v2-smoke.Z4CgcQve/rest-quint-20261213` (copied from `quint-20261213`). Every Cargo, SBF v3 (`--tools-version v1.57 --arch v3 -j 3 -- --locked`) and LiteSVM run executed in release mode inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with zero swap. No Lean campaign, deployment, network transaction or key cleanup ran.

- Full profile scripts and data: [rest_profile.py](rest_profile.py), [rest_profile_results.py](rest_profile_results.py), [rest-profile.csv](rest-profile.csv), [rest-evidence/rest-profile.json](rest-evidence/rest-profile.json).
- Protocol-preserving E overlays and evidence: [rest_opt1_adapter.py](rest_opt1_adapter.py), [rest_opt2_transcript.py](rest_opt2_transcript.py), [rest_opt3_merkle.py](rest_opt3_merkle.py), [rest_opt4_batch.py](rest_opt4_batch.py), [rest_opt5_final.py](rest_opt5_final.py), [rest-opt-steps.csv](rest-opt-steps.csv), [rest-evidence/rest-final-spl-diag.json](rest-evidence/rest-final-spl-diag.json).
- Quintic Task 3 prototypes and evidence: [rest_quint_bench.py](rest_quint_bench.py), [rest_quint_results.py](rest_quint_results.py), [rest-quint-sections.csv](rest-quint-sections.csv), [rest-evidence/rest-quint-run.log](rest-evidence/rest-quint-run.log), [rest-evidence/host-receipt.txt](rest-evidence/host-receipt.txt).
- Artifact manifest: [rest.sha256](rest.sha256) (verify from `docs/v2-128/` with `shasum -a 256 -c rest.sha256`).
