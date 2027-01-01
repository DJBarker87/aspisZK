# VERCRATE: measuring the `solmath-fields` 0.1.0 crate in the FOLDPIN verifier

This Stage 1 study measures whether moving the V2-PIN-9 [FOLDPIN](../FOLDPIN.md) sBPF verifier's field arithmetic onto the frozen `solmath-fields` 0.1.0 crate (SolMath commit `edaf8ef`, with doc-comments-only commit `e911618` on `src/`) lowers the measured adversarial compute peak by at least 15,000 CU. Across all individual and combined swaps tested on the 28-case traced LiteSVM benchmark, the best measured combination ([overlay_vercrate.py](overlay_vercrate.py)) reduces the adversarial peak from 1,065,065 CU to 1,059,432 CU (a saving of 5,633 CU), reduces the unconditional analytical static ceiling from 1,098,951 CU to 1,092,841 CU under the poset sort bound (a saving of 6,110 CU), and shrinks the canonical sBPF v3 verifier ELF from 746,248 bytes to 729,576 bytes (-16,672 bytes) with zero stack-frame diagnostics. Because the measured peak reduction of 5,633 CU fell short of the Stage 1 threshold of 15,000 CU, Stage 1 stopped without re-translating the verifier or porting the Lean refinement chain. Following the subsequent 1 January 2027 decision to move the V2-PIN-10 verifier onto `solmath-fields` 0.1.0 so that one copy of the field code and one set of proofs serve both Pool and Verifier, the full swap and its proofs are documented in [VERCRATE-FULL.md](VERCRATE-FULL.md).

Labels used below distinguish how each quantity was obtained. **Measured** quantities come directly from a LiteSVM execution, ELF inspection or timed compiler run; **computed** quantities come from the static ELF ceiling calculation or arithmetic over measured traces. No Lean proof was changed or re-run in this study.

## Representation compatibility and frozen crate boundaries

Both `aspis-core` and `solmath-fields` implement the same finite-field tower over the Mersenne prime $p = 2^{31} - 1 = \texttt{0x7fff\_ffff}$. The base field `M31` stores a single canonical `u32` residue in $[0, p)$. The degree-5 extension `Quintic` implements $F = \mathbb{F}_p[X] / (X^5 - X - 6)$ in the power basis $\{1, X, X^2, X^3, X^4\}$ as five canonical `u32` limbs encoded into 20 little-endian bytes, and the degree-10 extension `Decic` implements $G = F[Y] / (Y^2 + 1)$ in the basis $\{1, Y\}$ as two `Quintic` coordinates (`lo` and `hi`) encoded into 40 little-endian bytes. Both crates use the same precomputed Frobenius matrices `FROB1` and `FROB2`, the same rational circle parameterisation $\phi(t) = ((1 - t^2)/(1 + t^2),\, 2t/(1 + t^2))$ over $F \setminus \mathbb{F}_p$, and the same base-$p$ samplers `ordinary_sample_f`, `gamma_sample_f`, `ordinary_sample_g` and `gamma_sample_g`.

The frozen `solmath-fields` 0.1.0 crate exposes `Quintic(pub [u32; 5])` and `Decic { pub lo, pub hi }` with public fields, allowing zero-cost conversion from `aspis-core`'s types. Seven internal helpers in `solmath_fields::quintic` (`Quintic::mul_raw`, `fold_m31`, `frob_apply`, `inv_f`, `m31_inv`, `red1` and `red_u64`) are private or `pub(crate)`, and `solmath_fields::M31` holds a `pub(crate)` inner `u32`. I left the frozen crate untouched, called `Quintic::try_inv` in place of `inv_f`, converted `aspis_core::field::M31` values through `solmath_fields::M31::reduce(x as u64)`, and kept `aspis-core`'s own `mul_raw`, `fold_m31`, `red1`, `red_u64`, `frob_apply` and `m31_inv` definitions for internal call sites.

To verify representation and value equivalence under checked arithmetic, [make_diff_vercrate.py](make_diff_vercrate.py) builds a standalone crate compiled in release mode with `overflow-checks = true` that compares the FOLDPIN and VERCRATE implementations side by side ([diff-tests.txt](receipts/diff-tests.txt)). All five tests passed in 1.37 s (peak RSS 139,020 KiB, zero swaps, zero panics): constant and extension-polynomial checks ($X^5 = X + 6$ and $Y^2 = -1$), 10,000 random canonical round-trip byte encodings and non-canonical limb rejections, 200,000 random plus exhaustive edge inputs for each swapped `M31` operation (`add`, `sub`, `neg`, `reduce_u64`), 200,000 biased-random plus edge inputs for each swapped `Quintic` and `Prepared` operation (`add_m31`, `Prepared::{new, mul, mul_add}`, `inv_f`, `circle_point_from_param_f`, plus non-swapped crate functions `Quintic::{add, sub, neg, mul, mul_add, square}`), 200,000 biased-random plus 25-by-25 edge-grid inputs for `Decic::{mul, mul_add, square, try_inv}`, and a deliberate one-unit mutation check.

## FOLDPIN instruction profile on the worst-case payment

On the peak payment `adv_241_wc_max_c2700_pref1_rol_d18_coll`, the FOLDPIN verifier (`112ab706`) accounts for 995,135 CU out of the 1,065,065 CU transaction total (811,182 executed sBPF instructions plus SHA-256 syscalls and heap charges; the Pool and CPI overhead contribute 69,930 CU). Attributing the 811,182 verifier instructions from the line-table trace (ABC-peak-lines.tsv) shows that 409,455 instructions (50.48%) execute inside the three field source files, with the remainder in loop control, Merkle parent verification, canonical scanning and statement plumbing.

| Source file | Executed instructions (measured) | Share of 811,182 | Primary functions inside file |
|---|---:|---:|---|
| `crates/aspis-core/src/field/quintic.rs` | 400,694 | 49.40% | `mul_raw` (109,518), `mul_lazy` (69,061), `Prepared::mul_add` (51,639), `Quintic::add` (34,271), `Quintic::square` (21,541), `fold_m31` (19,449), `red1` (16,583), `Quintic::sub` (15,852), `Prepared::mul` (14,732), `ordinary_sample_f` (13,197), `DenseDot::push` (11,263), `ScalarDot::push` (9,058), `red_u64` (6,508), `pack_base4` (3,080), `Quintic::mul_m31` (1,503), `inv_f` + `frob_apply` + `m31_mul_fast` (897) |
| `crates/aspis-core/src/field.rs` | 6,941 | 0.86% | `M31::sub` (2,528), `M31::mul` (1,386), `M31::add` (1,335), `reduce_u64` (546), `CM31::mul` (105) |
| `crates/aspis-core/src/field/decic.rs` | 1,820 | 0.22% | `Decic::mul_add` (1,145), `Decic::mul` (399), `Decic::mul_f_add` (192); each `Decic::mul` and `Decic::mul_add` also inlines three `Quintic::mul_raw` calls attributed above |

This profile explains why switching the verifier onto `solmath-fields` yields a modest saving over FOLDPIN. The largest cost centres in `quintic.rs` (`Quintic::mul_lazy`, `Prepared::mul_add`, `Prepared::mul`, `Quintic::square`, `DenseDot::push`, `ScalarDot::push`, `pack_base4`, `ordinary_sample_f`, `red1`, `red_u64` and `fold_m31`) already execute the same modular-reduction algorithms in FOLDPIN and in `solmath-fields`. The largest remaining algorithmic differences are in `Decic::{mul, mul_add}`, where `solmath-fields` replaces three `mul_raw` calls with one `Quintic::mul` and two `Quintic::mul_lazy` calls, and in branchless `mod64` addition and subtraction (`M31::{add, sub}` and `Quintic::{add, sub, add_m31}`). However, `Decic` multiplication executes only a few dozen times per payment (mostly inside `finish_relation_round_g` and `at_table_g`), and `M31` arithmetic in `field.rs` totals only 6,941 instructions across the entire transaction.

## Per-function and combined swap measurements

Starting from a clean PIN-9 source tree overlaid with [overlay_foldpin.py](../foldpin/overlay_foldpin.py), I measured each candidate swap individually and in combination using profile N (`lto = "fat"`, `codegen-units = 1`, `opt-level = 2`, sBPF v3, platform-tools v1.57) across all 28 cached CUCEIL cases ([per-function.tsv](receipts/per-function.tsv)). Every variant passed all 28 strict verification checks with zero stack-frame diagnostics.

| Variant | Swapped functions | Verifier ELF bytes (measured) | Peak CU (measured) | Delta vs FOLDPIN (measured) | Disposition |
|---|---|---:|---:|---:|---|
| `foldpin` | Baseline (`overlay_foldpin.py` on PIN-9) | 746,248 | 1,065,065 | 0 | Baseline |
| `d_mul_add` | `Decic::mul_add` | 736,504 | 1,063,503 | -1,562 | Keep |
| `d_mul` | `Decic::mul` | 740,472 | 1,064,126 | -939 | Keep |
| `d_square` | `Decic::square` | 746,248 | 1,065,065 | 0 | Keep (bundled with `Decic`) |
| `d_inv` | `Decic::try_inv` | 746,248 | 1,065,065 | 0 | Keep (bundled with `Decic`) |
| `d_all` | `Decic::{mul, mul_add, square, try_inv}` | 730,728 | 1,062,564 | -2,501 | Keep |
| `m31_add` | `M31::add` | 746,080 | 1,064,821 | -244 | Keep |
| `m31_sub` | `M31::sub` | 746,016 | 1,063,956 | -1,109 | Keep |
| `m31_neg` | `M31::neg` | 746,248 | 1,065,065 | 0 | Keep |
| `m31_add_sub_red` | `M31::{add, sub, neg}` via `M31::reduce` | 745,712 | 1,063,180 | -1,885 | Keep |
| `m31_add_sub_new` | `M31::{add, sub, neg}` via `M31::new` | 745,712 | 1,063,180 | -1,885 | Equivalent to `reduce` |
| `m31_reduce` | `reduce_u64` via `M31::reduce` | 746,248 | 1,065,065 | 0 | Keep (zero-cost tie) |
| `q_add` | `Quintic::add` | 727,512 | 1,063,944 | -1,121 | Reject in combo (+901 CU vs `combo_dmqp`) |
| `q_prep` | `Prepared::{new, mul, mul_add}` | 746,216 | 1,064,267 | -798 | Keep |
| `q_add_m31` | `Quintic::add_m31` | 746,088 | 1,064,735 | -330 | Keep |
| `q_sub` | `Quintic::sub` | 747,592 | 1,064,946 | -119 | Reject in combo (hurts register pressure) |
| `q_inv` | `inv_f` and `circle_point_from_param_f` | 745,824 | 1,064,946 | -119 | Keep |
| `q_scalardot` | `ScalarDot` | 746,256 | 1,065,058 | -7 | Reject in combo (+8 B, negligible) |
| `q_neg` | `Quintic::neg` | 746,248 | 1,065,065 | 0 | Keep FOLDPIN |
| `q_mul` | `Quintic::{mul, mul_add}` | 746,248 | 1,065,065 | 0 | Keep FOLDPIN |
| `q_square` | `Quintic::square` | 746,248 | 1,065,065 | 0 | Keep FOLDPIN |
| `q_pack` | `pack_base4` | 746,248 | 1,065,065 | 0 | Keep FOLDPIN |
| `q_mul_m31` | `Quintic::mul_m31` | 746,344 | 1,065,169 | +104 | Reject (conversion overhead) |
| `q_densedot` | `DenseDot` | 748,936 | 1,065,402 | +337 | Reject (larger and slower) |
| `lane_m31_dot` | `lane_vals_f` via `solmath_fields::quintic::m31_dot` | 749,224 | 1,083,041 | +17,976 | Reject (slice copy and dynamic loop) |
| `combo_dm` | `d_all` + `m31_add_sub_red` | 730,192 | 1,060,679 | -4,386 | Intermediate combo |
| **`combo_dmqp` (`vc1`)** | **`d_all` + `m31_add_sub_red` + `q_prep` + `q_add_m31` + `q_inv` (+ `m31_reduce`)** | **729,576** | **1,059,432** | **-5,633** | **Selected Stage 1 winner** |
| `combo_dmqpa` | `combo_dmqp` + `q_add` | 723,528 | 1,060,333 | -4,732 | Slower by 901 CU than `combo_dmqp` |
| `combo_allwin` | `combo_dmqpa` + `q_sub` + `q_scalardot` + `m31_reduce` | 732,336 | 1,061,745 | -3,320 | Slower by 2,313 CU than `combo_dmqp` |
| `all_qd` | All `Quintic` + `Decic` + `reduce_u64` | 732,824 | 1,063,577 | -1,488 | Slower by 4,145 CU than `combo_dmqp` |

Three interactions stand out in the measurements. First, replacing FOLDPIN's fixed-length `lane_vals_f` loop (`QUERIES == 21`) with `solmath_fields::quintic::m31_dot` added 17,976 CU because `m31_dot` iterates over dynamic slices and requires copying each 21-element `Quintic` lane into a crate-typed array, so FOLDPIN's lazy-reduction `lane_vals_f` stays strictly ahead. Second, combining `d_all` (-2,501 CU), `m31_add_sub_red` (-1,885 CU), `q_prep` (-798 CU), `q_add_m31` (-330 CU) and `q_inv` (-119 CU) in `combo_dmqp` achieved exact additive savings of -5,633 CU. Third, adding `q_add` (-1,121 CU alone) or `q_sub` (-119 CU alone) on top of `combo_dmqp` raised measured peak CU by 901 CU and 2,313 CU respectively because LLVM's register allocation inside the quintic-heavy loops spilled more when 64-bit `mod64` addition and subtraction ran alongside the rewritten `Decic` and `Prepared` code.

## Stage 1 gates on the winning overlay

[overlay_vercrate.py](overlay_vercrate.py) applies `combo_dmqp` plus `reduce_u64` delegation on top of FOLDPIN behind a default-off feature `sbpf-vercrate` enabled only by `programs/r1-cost-probe`'s `aspis` feature. All builds and runtime gates ran on `BUILD_HOST` in individual `systemd-run --user --scope` cgroups with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, in release mode, with zero swaps across all runs ([stage1-runs.tsv](receipts/stage1-runs.tsv)).

Two clean sBPF v3 verifier builds (`vc1` and `vc2`, profile N) produced byte-identical ELFs of 729,576 bytes (`44bb11c4`, -16,672 bytes vs FOLDPIN, zero stack-frame diagnostics). Rebuilding `aspis_pool.so` (`6e7e3627`, 313,712 bytes), `aspis_registry.so` (`0ff3ed91`, 179,312 bytes, profile N) and `aspis_upload.so` (`cd59a36c`, 19,512 bytes, profile N) from the overlaid tree reproduced the pinned V2-PIN-7/8/9 ELFs byte for byte ([elf-sha256.tsv](receipts/elf-sha256.tsv)).

| Metric | Kind | V2-PIN-9 | FOLDPIN | VERCRATE (`vc1`) | Delta vs FOLDPIN |
|---|---|---:|---:|---:|---:|
| Verifier ELF size (bytes) | Measured | 857,224 | 746,248 | 729,576 | -16,672 |
| Verifier `.text` instructions | Measured | 102,100 | 88,242 | 86,226 | -2,016 |
| Adversarial peak (`adv_241_wc_max_c2700_pref1_rol_d18_coll`) | Measured | 1,194,118 | 1,065,065 | 1,059,432 | -5,633 |
| Verifier CPI portion on peak (805,549 insns + SHA/heap) | Measured | 1,124,188 | 995,135 | 989,502 | -5,633 |
| Pool and CPI overhead on peak | Measured | 69,930 | 69,930 | 69,930 | 0 |
| Ceiling without rare events (poset sort) | Computed | 1,206,118 | 1,079,135 | 1,073,160 | -5,975 |
| Ceiling with 8 query blocks (poset sort) | Computed | 1,213,406 | 1,086,423 | 1,080,448 | -5,975 |
| Unconditional static ceiling (poset sort, 45 OOD retries) | Computed | 1,225,810 | 1,098,951 | 1,092,841 | -6,110 |
| Unconditional static ceiling (naive sort, 45 OOD retries) | Computed | 1,226,674 | 1,099,815 | 1,093,705 | -6,110 |

All 28 CUCEIL cases passed strict verification (`all_strict_pass = true`) and reconciled with zero instruction or CU discrepancy against the LiteSVM meter, saving between 5,600 CU and 5,660 CU across the 28 cases ([cuceil-cases.tsv](receipts/cuceil-cases.tsv), [summary.json](receipts/summary.json)). The static invariance check confirmed that all 7 fixed-allowance functions (`merged_tree_f5`, `merged_tree_pair_f5`, `merged_merkle_f5`, `verify_parents_prefixed_f5`, `verify_parents_pair_prefixed_f5`, `TranscriptF5::queries` and `require_distinct_accounts`) remain instruction-for-instruction identical to V2-PIN-9 ([invariant.tsv](receipts/invariant.tsv)), with `rare_p_twofold_sites = 0`. On the signed V2-PIN-6 negative and lifecycle suite, 199 of 199 tests passed (177 single-check rejections with protected state unchanged and 22 positive controls) with zero outcome mismatches against V2-PIN-9 ([negative-summary.tsv](receipts/negative-summary.tsv)).

## Decision and provenance

Under the Stage 1 decision rule, the verifier adopts `solmath-fields` in PIN-10 only if the measured adversarial peak drops by at least 15,000 CU below FOLDPIN. The best measured reduction is 5,633 CU (and even the unconstrained sum of all individual positive savings is 6,880 CU), so Stage 1 stopped without re-translating the verifier or porting the Lean refinement chain. Following a subsequent 1 January 2027 project decision to consolidate the verifier and pool onto a single copy of the field implementation and proofs for V2-PIN-10, the full verifier swap, dual-source builds, Charon/Aeneas re-translation and Lean refinement port were completed and are recorded in [VERCRATE-FULL.md](VERCRATE-FULL.md).

Branch `v2-128-vercrate`, directory [proofs/v2/vercrate/](.).

* Scripts: [overlay_vercrate.py](overlay_vercrate.py), [make_diff_vercrate.py](make_diff_vercrate.py).
* Receipts: [per-function.tsv](receipts/per-function.tsv), [elf-sha256.tsv](receipts/elf-sha256.tsv), [cuceil-cases.tsv](receipts/cuceil-cases.tsv), [summary.json](receipts/summary.json), [invariant.tsv](receipts/invariant.tsv), [negative-summary.tsv](receipts/negative-summary.tsv), [diff-tests.txt](receipts/diff-tests.txt), [stage1-runs.tsv](receipts/stage1-runs.tsv).
* Frozen crate input: `solmath-fields` 0.1.0, SolMath commit `edaf8ef` (head `e911618`, doc-comments-only difference in `src/`).
* Run totals (`stage1-runs.tsv`, 11 gated commands): all exit 0, combined wall time 392.44 s, maximum peak RSS 656,132 KiB, 0 swaps.
