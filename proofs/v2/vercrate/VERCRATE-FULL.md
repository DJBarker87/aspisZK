# VERCRATE-FULL: V2-PIN-10 verifier swap onto `solmath-fields` 0.1.0 with proofs

Following the 1 January 2027 project decision to consolidate both on-chain programs onto a single field implementation and proof set, this report documents the full swap of the V2-PIN-10 sBPF verifier onto the frozen `solmath-fields` 0.1.0 crate (SolMath source commit `dbd0753`, packaged `.crate` SHA-256 `ca51fdf2`). Applying [overlay_vercrate_full.py](overlay_vercrate_full.py) after [overlay_foldpin.py](../foldpin/overlay_foldpin.py) on the V2-PIN-9 source tree replaces every mapped `M31`, `Quintic`, `Decic` and `m31_batch_inverse` implementation in the verifier build with `solmath-fields` while gating out the duplicate `aspis-core` copies under feature `sbpf-vercrate`, so that a single implementation compiles into the verifier ELF.

Across all runtime and formal gates, the combined FOLDPIN plus VERCRATE-FULL verifier stays strictly below the FOLDPIN compute budget and preserves every public refinement theorem statement unchanged. On the 28-case traced LiteSVM benchmark, the measured adversarial peak drops from 1,065,065 CU (FOLDPIN) to **1,061,878 CU** (-3,187 CU vs FOLDPIN; +2,446 CU vs the Stage 1 partial swap of 1,059,432 CU, explained by function-level profile below), while the computed unconditional analytical static ceiling under the poset sort bound drops to **1,091,900 CU** (-7,051 CU vs FOLDPIN and -941 CU below the Stage 1 partial swap). Clean vendored sBPF v3 builds are byte-identical (732,504 bytes, zero stack-frame diagnostics, SHA-256 `e1c2c5a6`), sibling Pool, Registry and Upload ELFs remain byte-identical to V2-PIN-7/8/9, all 199 signed negative and lifecycle tests pass with zero mismatches against V2-PIN-9, and all 5 overflow-checked release differential test suites pass. Re-translating the verifier with `charon --include solmath_fields` and Aeneas emits all 94 `solmath_fields.*` functions once from the crate source (matching `SolmathFields/Funs.lean` verbatim), and every verifier refinement module from `CrateVerifierEq` through the unchanged PIN-9 [VerifierSourceNK.lean](../nkrefine/VerifierSourceNK.lean) and [VerifierNK.lean](../nkrefine/VerifierNK.lean) compiles cleanly in capped 8 GiB scopes with zero `sorry`, zero `native_decide` and zero new axioms beyond the 86-name V2-PIN-8/9 baseline.

Quantities below are labelled by provenance. **Measured** quantities come directly from LiteSVM execution, ELF inspection or timed build runs; **computed** quantities come from static ELF analysis or arithmetic over measured traces; **proved** statements are machine-checked in Lean 4 without `sorry`.

## Field API consolidation and frozen crate coverage

In the frozen `solmath-fields` 0.1.0 release (SolMath commit `dbd0753`, read-only input worktree `crates/solmath-fields`), the newly public hot-path items (`quintic::{P_U64, FROB1, FROB2, fold_m31, red1, red_u64, frob_apply, inv_f}`, `Quintic::{mul_raw, mul_lazy, mul_double}`, `M31::double`, each backed by a Lean theorem in `proofs/lean/{Field,Inv,Quintic,Decic}.lean`) close every visibility gap noted in [VERCRATE.md](VERCRATE.md). Against the 131 API rows of `verifier-api.md`:

* **Mapped onto `solmath-fields` (115 items across `M31`, `Quintic`, `Decic` and `m31_batch_inverse`):** [overlay_vercrate_full.py](overlay_vercrate_full.py) gates out `aspis-core`'s own bodies under `#[cfg(not(feature = "sbpf-vercrate"))]` and under `#[cfg(feature = "sbpf-vercrate")]` re-exports `solmath_fields::quintic::{P_U64, FROB1, FROB2, fold_m31, red1, red_u64, frob_apply, inv_f, pack_base4, ordinary_sample_f, gamma_sample_f, circle_point_from_param_f, Quintic, Prepared, DenseDot, ScalarDot}`, `solmath_fields::decic::{Decic, DenseDotG, DenseDotGF, ordinary_sample_g, gamma_sample_g}` and `solmath_fields::m31::batch_inverse`. For `aspis_core::field::M31` (which remains a `u32` wrapper so `CM31` and `QM31` field access stays intact without touching crates above the field layer), every mapped method (`P`, `ZERO`, `ONE`, `new`, `from_raw`, `reduce_u64`, `reduce_u62`, `add`, `sub`, `neg`, `double`, `mul`, `inv`, `to_le_bytes`, `from_le_bytes`, `from_le_bytes_canonical`, `value`) delegates directly to `solmath_fields::M31` and `solmath_fields::m31::*`, and `aspis_core::field::reduce_u64` delegates to `solmath_fields::M31::reduce`. One crate-free type, `QuinticCirclePoint` (`{ x, y }`), remains a thin struct in `aspis-core` whose `circle_point_from_param_f` calls `solmath_fields::quintic::circle_point_from_param_f`.
* **Retained in `aspis-core` (16 items marked "stays in Aspis"):** six legacy `M31` helpers unused by the V2 `f5w24` verifier (`M31_HALF`/`M31_QUARTER`, `M31::half`, `M31::mul_pow2`, `M31::pow`, `M31::is_zero`, `M31::reduce_u128`), nine legacy V1 or domain types (`CM31`, `QM31`, `PreparedQm31Multiplier`, `PreparedQm31Cm31Weights`, `qm31_*` helpers, `m31_batch_inverse_with`/`cm31_batch_inverse*`, `WideExact`), and the Aspis-local `r0::scalar::CodeField` trait implementations.
* **Verifier-specific layer preserved verbatim:** `lane_vals_f` (FOLDPIN's fixed-length 21-query 4-way grouped lazy accumulation), constraint folding, statement decoding and FOLDPIN Variant C call structure remain unchanged above the field layer.

Because `overlay_vercrate_full.py` keeps the feature `sbpf-vercrate` default-off on `aspis-core` and enables it exclusively from `programs/r1-cost-probe`'s `aspis` feature, building `aspis-pool`, `aspis-registry` and `aspis-upload` from the overlaid tree compiles zero changes into those three programs.

## Dual-source builds, reproducibility and runtime gates

All SBF builds, LiteSVM benchmarks, negative suites, differential tests and Charon/Aeneas translations ran on `BUILD_HOST` in individual `systemd-run --user --scope` cgroups with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, release profile, with zero swaps across every run ([full-runs.tsv](receipts/full-runs.tsv)).

To reuse the Pool dual-source publication mechanism from branch `v2-128-pin10rc` (`build_pool_dual.sh` and `verify_published_crate.sh`), [build_verifier_dual.sh](build_verifier_dual.sh), [switch_verifier_to_crates_io.py](switch_verifier_to_crates_io.py) and [verify_published_crate_verifier.sh](verify_published_crate_verifier.sh) support both `SOLMATH_FIELDS_SOURCE=vendored` (exact path dependency `=0.1.0` in `crates/solmath-fields`) and `SOLMATH_FIELDS_SOURCE=registry` (exact crates.io dependency `=0.1.0` pinned to `.crate` SHA-256 `ca51fdf2dc2feec5fda01e71e10abb7811904d056b61d438d9d3f6a0405fd5a7`) with `--remap-path-prefix` normalisation:

* **Two clean vendored verifier builds (`vf1`, `vf2`, Profile N, sBPF v3, platform-tools v1.57):** byte-identical ELFs of 732,504 bytes, 86,590 `.text` instructions, zero stack-frame diagnostics, SHA-256 `e1c2c5a6fcfca66ca7eb13980d884a6393dc671c9c949f5a0945b7b26de0a1db` (41.61 s / 645,900 KiB and 43.65 s / 645,516 KiB, measured; [full-elf-sha256.tsv](receipts/full-elf-sha256.tsv)).
* **Registry-mode verifier build (`dual_reg` against a local directory mirror containing the packaged `solmath-fields-0.1.0.crate`):** 732,504 bytes, zero stack-frame diagnostics, SHA-256 `cab013196e4ffb28c8cfe24eba69f727ecb08f71150ac677c436bcff9fea289d` (47.79 s / 645,428 KiB, measured). Comparing `dual_reg` against `vf1` confirms byte-identical `.text` opcodes and zero `solmath-fields` panic locations; the only difference is a 27-byte `.rodata` ordering permutation of two Aspis panic `Location` records caused by `aspis-core`'s crate metadata hash changing when `solmath-fields` switches from a path dependency to a registry dependency. [verify_published_crate_verifier.sh](verify_published_crate_verifier.sh) pins both the `.crate` checksum (`ca51fdf2...`) and the registry ELF checksum (`cab01319...`) for one-command post-publish verification.
* **Sibling programs:** `aspis_pool.so` (`6e7e3627`, 313,712 bytes), `aspis_registry.so` (`0ff3ed91`, 179,312 bytes) and `aspis_upload.so` (`cd59a36c`, 19,512 bytes) reproduce the pinned V2-PIN-7/8/9 ELFs byte for byte.
* **Overflow-checked differential tests ([make_diff_vercrate_full.py](make_diff_vercrate_full.py), [full-diff-tests.txt](receipts/full-diff-tests.txt)):** a standalone release harness compiled with `overflow-checks = true` compares every swapped `M31`, `Quintic`, `Prepared`, `DenseDot`, `ScalarDot`, `Decic`, `DenseDotG`, `DenseDotGF` and `m31_batch_inverse` operation old-versus-new across 200,000 biased-random inputs plus exhaustive edge cases and a deliberate one-unit mutation test. All 5 tests passed in 2.23 s (peak RSS 152,292 KiB, 0 swaps, measured).
* **Signed negative and lifecycle suite ([full-negative-summary.tsv](receipts/full-negative-summary.tsv)):** 199 of 199 tests passed (177 single-check rejections leaving protected state unchanged and 22 positive controls) with 0 verdict mismatches against V2-PIN-9 (54.73 s, peak RSS 33,668 KiB, 0 swaps, measured).
* **Fixed-allowance invariance ([full-invariant.tsv](receipts/full-invariant.tsv)):** all 7 fixed-allowance functions (`merged_tree_f5`, `merged_tree_pair_f5`, `merged_merkle_f5`, `verify_parents_prefixed_f5`, `verify_parents_pair_prefixed_f5`, `TranscriptF5::queries` and `require_distinct_accounts`) remain instruction-for-instruction identical to V2-PIN-9, with `rare_p_twofold_sites = 0`.

## Compute measurements and comparison against FOLDPIN and Stage 1

All 28 cached CUCEIL cases passed strict verification (`all_strict_pass = true`) and reconciled with zero instruction or CU discrepancy against the LiteSVM meter (14.90 s, peak RSS 118,764 KiB, 0 swaps, measured; [full-cuceil-cases.tsv](receipts/full-cuceil-cases.tsv), [full-summary.json](receipts/full-summary.json)). Every case runs between 3,076 CU and 3,258 CU faster than FOLDPIN.

| Metric | Kind | V2-PIN-9 | FOLDPIN | Stage 1 (`vc1`) | Full swap (`vf1`) | Delta vs FOLDPIN | Delta vs Stage 1 |
|---|---|---:|---:|---:|---:|---:|---:|
| Verifier ELF size (bytes) | Measured | 857,224 | 746,248 | 729,576 | 732,504 | -13,744 | +2,928 |
| Verifier `.text` instructions | Measured | 102,100 | 88,242 | 86,226 | 86,590 | -1,652 | +364 |
| Adversarial peak (`adv_241_wc_max_c2700_pref1_rol_d18_coll`) | Measured | 1,194,118 | 1,065,065 | 1,059,432 | 1,061,878 | -3,187 | +2,446 |
| Verifier CPI portion on peak (807,995 insns + SHA/heap) | Measured | 1,124,188 | 995,135 | 989,502 | 991,948 | -3,187 | +2,446 |
| Pool and CPI overhead on peak | Measured | 69,930 | 69,930 | 69,930 | 69,930 | 0 | 0 |
| `active_p_extra` (conditional-subtract sites) | Computed | — | 3,015 | 2,520 | 333 (24 sites) | -2,682 | -2,187 |
| Ceiling without rare events (poset sort) | Computed | 1,206,118 | 1,079,135 | 1,073,160 | 1,072,328 | -6,807 | -832 |
| Ceiling with 8 query blocks (poset sort) | Computed | 1,213,406 | 1,086,423 | 1,080,448 | 1,079,616 | -6,807 | -832 |
| Unconditional static ceiling (poset sort, 45 OOD retries) | Computed | 1,225,810 | 1,098,951 | 1,092,841 | 1,091,900 | -7,051 | -941 |
| Unconditional static ceiling (naive sort, 45 OOD retries) | Computed | 1,226,674 | 1,099,815 | 1,093,705 | 1,092,764 | -7,051 | -941 |

### Where and why the full swap is slower than Stage 1 on the measured peak

On the measured worst-case payment, the full swap executes 2,446 more instructions than the Stage 1 partial swap (`vc1`, which kept `aspis-core`'s 32-bit conditional-subtract `Quintic::{add, sub}` and `DenseDot`), while remaining 3,187 CU below FOLDPIN and reducing the unconditional static ceiling by 941 CU below Stage 1. Comparing the traced peak instruction profile ([full-peak-functions.tsv](receipts/full-peak-functions.tsv)) against FOLDPIN (ABC-peak-functions.tsv) isolates the exact call sites:

| Function | FOLDPIN insns | Full swap insns | Delta vs FOLDPIN | Cause |
|---|---:|---:|---:|---|
| `f5w24_weights::accum_inactive_and_mask_f` | 33,160 | 36,989 | +3,829 | Branchless 64-bit `mod64` in `Quintic::{add, sub}` increases register pressure and stack spills inside the quintic accumulation loop |
| `f5w24_copy::pattern_values_windowed_24` | 12,180 | 13,382 | +1,202 | Same `Quintic::{add, sub}` 64-bit widening in dense quintic linear combinations |
| `PointWeightsF5W24::at_table_g` | 30,295 | 31,020 | +725 | `Quintic::{add, sub}` spills outweigh the `Decic` savings inside `at_table_g` |
| `f5w24_copy::evaluate_pair_with_selectors_24` | 65,814 | 66,240 | +426 | `Quintic::{add, sub}` and `DenseDot` widening in pair-selector evaluation |
| `f5w24_copy::copy_residual_24` | 3,475 | 3,892 | +417 | `Quintic::{add, sub}` spills |
| `f5w24_terminal::add_public_digest_lanes_24` | 16,271 | 16,594 | +323 | `Quintic::{add, sub}` spills |
| `f5w24_one_tx::query_weight_mle_pairs_f5` | 15,462 | 14,027 | -1,435 | Crate `M31` + `Quintic` + `DenseDot` streamlining |
| `f5w24_terminal::terminal_f5w24` | 19,706 | 18,452 | -1,254 | Crate `Decic::{mul, mul_add}` and `Prepared` |
| `f5w24_one_tx::finish_relation_round_g` | 7,830 | 6,902 | -928 | Crate `Decic::{mul, mul_add}` (one `Quintic::mul` + two `mul_lazy`) |
| `f5w24_verify::wide_round_f5` | 49,441 | 48,643 | -798 | Crate `Prepared::{mul, mul_add}` |
| `PointWeightsF5W24::new` | 8,407 | 7,720 | -687 | Crate `Prepared::new` and `M31` |
| `f5w24_one_tx::line_sums_and_cubic_g` | 4,496 | 3,815 | -681 | Crate `Decic` arithmetic |
| `f5w24_one_tx::ext_col_vals_f` | 1,908 | 1,276 | -632 | Crate `Quintic` + `M31` arithmetic |
| `f5w24_poseidon::evaluate_poseidon24_quad_f` | 6,825 | 6,219 | -606 | Crate `Quintic::square` + `Prepared` |
| `f5w24_verify::batch_parts_and_horner_g_commuted` | 33,485 | 33,025 | -460 | Crate `Decic` + `Prepared` |

This matches the Stage 1 per-function study in [VERCRATE.md](VERCRATE.md) (`combo_allwin` added +2,313 CU over `combo_dmqp` when `q_add` and `q_sub` were turned on). Replacing the conditional-subtract branches in `Quintic::{add, sub}` with branchless `u64` `mod64` costs roughly 2,446 CU on the measured peak via extra LLVM register spills, but eliminates nearly all conditional-subtract branch sites (`active_p_extra` falls from 2,520 CU in Stage 1 to 333 CU across 24 remaining sites), so the worst-case analytical static ceiling improves by 941 CU below Stage 1 and 7,051 CU below FOLDPIN.

## Dual-source Charon and Aeneas re-translation

Running [build_verifier_dual.sh](build_verifier_dual.sh) with `--emit --no-sbf` executes `charon --include solmath_fields` followed by `aeneas -backend lean -split-files` on the overlaid verifier crate in both vendored and registry modes ([full-emit-sha256.tsv](receipts/full-emit-sha256.tsv)):

* **Vendored translation (`emit_dual_vend`):** Charon 70.53 s / 728,852 KiB; Aeneas 364.22 s / 4,602,660 KiB (0 swaps, measured). `Funs.lean` is 3,008,372 bytes (SHA-256 `5d3503d1319e32e23016243a7f483f15e25357e64f252a8c93b5b8412b9e1713`), `Types.lean` is 158,271 bytes (`711667cb627d6870594c5be2433a93486848dcd3ecd749afd087fb7fb5eccf6c`), and `FunsExternal_Template.lean` (`f0d175df`) and `TypesExternal_Template.lean` (`0319aaf1`) remain byte-identical to V2-PIN-9.
* **Registry translation (`emit_dual_reg`):** Charon 82.09 s / 726,660 KiB; Aeneas 353.27 s / 4,587,012 KiB (0 swaps, measured). Stripping source-location comments confirms **zero code differences** between the vendored and registry Lean outputs; the 12-byte difference in `Funs.lean` (`037a85b2`) and 24-byte difference in `Types.lean` (`847937a7`) consists solely of `solana-pubkey/` versus `solana-pubkey-2.4.0/` comment paths emitted by `cargo vendor`.
* **Single crate copy verified:** `AspisV2Pin8/Funs.lean` contains 94 `solmath_fields.*` definitions, every one translated directly from the frozen crate source and proved definitionally equal to the corresponding definition in `SolmathFields/Funs.lean` in [CrateVerifierEq.lean](lean/nkrefine/CrateVerifierEq.lean) (generated by [gen_crate_verifier_eq.py](gen_crate_verifier_eq.py)).

## Verifier Lean refinement chain port

All Lean modules were compiled individually with `lake`-equivalent single-file invocations (`lean -j1 -M7000 -DElab.async=false`) inside `systemd-run --user --scope` cgroups capped at `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, writing strictly to a fresh isolated object directory (`lean-vercrate/lib/`). No multi-module replay was run.

### Discharge against `solmath-fields` crate theorems

1. **Crate proof compilation:** all 11 Lean modules from the frozen `solmath-fields` 0.1.0 worktree (`SolmathFields.{Types, FunsExternal, Funs}`, `Poseidon`, `Field`, `Common`, `Qm31`, `Inv`, `Bytes`, `Quintic`, `Decic`) compile into `lean-vercrate/lib/`.
2. **Staged verifier translation ([stage_vercrate_lean.py](stage_vercrate_lean.py)):** aliases shared Aspis types to `AspisV2.Types` and `solmath_fields` struct types (`M31`, `Quintic`, `Prepared`, `DenseDot`, `ScalarDot`, `Decic`, `DenseDotG`, `DenseDotGF`) directly to `SolmathFields.*`, preserving `AspisV2Pin8.Types` and `AspisV2Pin8.Funs`.
3. **Crate-to-verifier equality and field bridge:** in [CrateVerifierEq.lean](lean/nkrefine/CrateVerifierEq.lean) we prove `AspisV2Pin8.solmath_fields.* = SolmathFields.*` for every translated crate function, and in [CrateFieldBridge.lean](lean/nkrefine/CrateFieldBridge.lean) we transport the crate's own correctness theorems (`SolmathFields.Correct.{add_correct, sub_correct, neg_correct, double_correct, mul_correct, reduce_correct, inv_correct, quintic_*, prepared_*, dense_dot_*, scalar_dot_*, decic_*, dense_dot_g_*, dense_dot_gf_*}`) directly into the `AspisV2Pin8` vs `AspisV2` refinement interface, eliminating all duplicate arithmetic proofs from the verifier chain.
4. **Leaf equalities and refinement chain:** [gen_verifier_leaf_vercrate.py](gen_verifier_leaf_vercrate.py) regenerates [VerifierLeafNK.lean](lean/nkrefine/VerifierLeafNK.lean) (285 unconditional leaf equalities, down from 399 in FOLDPIN because field, `Prepared` and dot-product functions are now discharged conditionally via `CrateFieldBridge`). Every downstream verifier refinement module (`Pin9VerifierArith`, `FoldpinArithExtra`, `FoldpinLaneVals`, `Pin9VerifierLoops`, `Pin9VerifierScan`, `SelectorsActiveNK`, `FoldpinWeights`, `FoldpinStatement`, `FoldpinVerifyCanon`, `VerifierBlocksNK`, `FoldpinVerifyRows`, `FoldpinVerifyBase`, `VerifierCopyNK`, `FoldpinVerifyHelpers`, `ExplicitVerifierNK`) is ported in [lean/nkrefine/](lean/nkrefine/), and the unchanged PIN-9 [VerifierSourceNK.lean](../nkrefine/VerifierSourceNK.lean) (`659c8ada`) and [VerifierNK.lean](../nkrefine/VerifierNK.lean) (`aede48e5`) compile directly on top.

### Public headlines and changed internal lemmas

Every public headline statement across the verifier refinement chain is **100% unchanged** from FOLDPIN and V2-PIN-9:

* `SelectorsActiveNK`: `selectors_active_nk_refines` (1/1 identical).
* `VerifierBlocksNK`: `pin8_domain_tag_bytes`, `cross_crate_binding_24_pin8_eq`, `s2_inactive_groups_nk_exact`, `accum_inactive_and_mask_f_nk_refines`, `at_table_g_nk_refines`, `semantic_packed_24_nk_refines` and all 15 supporting public theorems (21/21 identical).
* `VerifierCopyNK`: `evaluate_pair_with_selectors_24_nk_refines` and `terminal_f5w24_nk_refines` (2/2 identical).
* `ExplicitVerifierNK`: `back_read_state_f5_with_slices_nk`, `back_PreparedF5W24_from_proof_with_slices_nk`, `back_final_sumcheck_checks_f5_nk`, `back_verify_unobserved_with_slices_nk`, `returns_verify_nk` and all 23 supporting public theorems (28/28 identical to FOLDPIN; all top-level statements identical to PIN-9).
* `VerifierSourceNK` (12/12, verbatim PIN-9 source `659c8ada`) and `VerifierNK` (6/6, verbatim PIN-9 source `aede48e5`, including `verifier_pin8_accepts_implies_acceptsNK` and `verifier_pin8_extracts_nk`).
* `FoldpinLaneVals` (7/7), `Pin9VerifierLoops` (6/6), `Pin9VerifierScan` (10/10), `FoldpinVerifyCanon` (20/20) and `FoldpinVerifyBase` (8/8) also keep every public theorem statement identical.

Internal helper lemmas whose statements changed (none called outside `nkrefine`):

| Module | Lemma(s) | Old statement (FOLDPIN) | New statement (VERCRATE-FULL) |
|---|---|---|---|
| `Pin9VerifierArith` | `p_u64_eq`, `fold_m31_*`, `red1_*`, `red_u64_*`, `eq_pin9_red_u64`, `rem_p_u64_ok` | LHS referenced `AspisV2Pin8.aspis_core.field.quintic.*` | LHS references `AspisV2Pin8.solmath_fields.quintic.*` (added `p_u32_eq`, `canonF_iff_canon5`, `canonG_iff_refine_canonG`) |
| `Pin9VerifierArith` | `Quintic_{mul,mul_add,square}_eq_of_canon` | Equality `Pin8.op = V2.op` (with separate `*_eq_of_le_p` for limbs `≤ P`) | Combined existential `∃ z, Pin8.op = ok z ∧ V2.op = ok z ∧ CanonF z` on `CanonF` inputs; removed redundant `*_le_p`, `mul_lazy_*`, `mul_raw_*`, `u64_mul_cast_le_p`, `quintic_add_eq`, `eq_foldpin_CM31_mul`, `eq_foldpin_field_reduce_u64` (superseded by `CrateFieldBridge` + crate proofs) |
| `Pin9VerifierArith` | `Prepared_*` | `eq_pin9_Prepared_new`, `Prepared_new_canon`, `Prepared_{mul,mul_add}_eq_of_canon` on shared `AspisV2.Prepared` | `Prepared_new_rel_canon`, `Prepared_{mul,mul_add}_eq_of_rel_canon` using `CrateFieldBridge.PreparedRel p9 p5` separating `SolmathFields.quintic.Prepared` from `AspisV2.Prepared` |
| `FoldpinArithExtra` | `Decic_{mul,mul_add,mul_f,mul_f_add}_eq_of_canon`, `Quintic_pow5_eq_of_canon`, `Quintic_{add,pow5}_canon` | Direct `Pin8 = V2` or single-side canon | Combined existential / `CrateFieldBridge` discharge; added `{Quintic,Decic}_{add,sub}_*`, `Quintic_{add_m31,from_m31}_eq_of_canon`; removed `eq_pin9_{frob_apply,inv_f,pack_base4}`, `frob_apply_canon`, `m31_{inv,mul_fast,sqn}_*` (now in `CrateFieldBridge`) |
| `FoldpinArithExtra` | `{Quintic,Decic}_mul_m31_eq_of_lt` | Did not constrain `rhs.val < P` on `Decic` (had separate `Decic_mul_m31_eq_of_rhs_lt`) | Unified with explicit canonicality premise `rhs.val < 2147483647` |
| `FoldpinArithExtra` | `{DenseDot,ScalarDot}_{new,push,finish}_*` | Single `AspisV2.{DenseDot,ScalarDot}` type on both sides | Left accumulator typed as `AspisV2Pin8.aspis_core.field.quintic.{DenseDot,ScalarDot}` (`:= SolmathFields.*`); `*_new_rel` returns `∃ d9 d5`; `ScalarDot_push_rel` also tracks `d9'.count.val = d9.count.val + 1` |
| `FoldpinWeights` | `loop_wf_rel_ok` | Homogeneous `{S R : Type}` | Heterogeneous `{S1 S2 R1 R2 : Type}` for cross-type `DenseDot`/`Prepared` loop states |
| `FoldpinWeights` | `Prepared_{mul,mul_add}_eq_canon_rel`, `DenseDotGF_*` | Shared `Prepared` / `DDGF` types; unused `Quintic_double_eq_canon` | Separated `Prep9` vs `Prep` (`PreparedRel`) and `DDGF9` vs `DDGF` (`DenseDotGFRel`); `xor12_point_f_eq_canon` added; unused `Quintic_double_eq_canon` removed |
| `FoldpinStatement` | `red1_pin9_canon`, `red_u64_pin9_canon` | Referenced `aspis_core.field.quintic.{red1,red_u64}` | Reference `solmath_fields.quintic.{red1,red_u64}` |
| `FoldpinStatement` | `pack_base4`, `Quintic_add_m31`, `lift_m31`, `sum_high`, `add_preweighted`, `reconstruct_10_24` | Canon-only `*_canon` helpers (equality came from `VerifierLeafNK`) | Upgraded to combined canonical-input equality plus canon `*_eq_canon` |
| `FoldpinStatement` | `add_preweighted_shared_eq_canon`, `add_path_lanes_24_eq_canon`, `add_public_digest_lanes_24_eq_canon`, `terminal_f5w24_loop{1,2}_eq_canon` | Did not require `vals`/`succ_z`/`z` canon; took shared `p_theta : Prep` | Require `hvals : AllP CanonF vals.val`, `hsz : CanonArrF openings.succ_z`, `hz : CanonArrF z`; `terminal_f5w24_loop{1,2}_eq_canon` take `p_theta9 p_theta5` with `PreparedRel` |
| `FoldpinVerifyRows` | `inv_f_ok_canon` | Helper for local `inv_f` | Removed (unused; `circle_point_from_param_f_eq_canon` discharged directly via `CrateFieldBridge`) |
| `FoldpinVerifyHelpers` | `eq_PaymentPublic24_encode`, `eq_PairForestTerminalStatement24_encode_public_bytes`, `eq_checked_geometry_f5` | Previously generated in `VerifierLeafNK` | Added as public theorems in `FoldpinVerifyHelpers` (discharging `CM31.mul`, `fast_domain.line_node` and `checked_geometry_f5` through `CrateFieldBridge`) |

### Compilation and `#print axioms` audit results

Across all 41 focused single-file Lean compiles (11 frozen `solmath-fields` crate modules, 2 staged `AspisV2Pin8` modules, 7 `nkmodel` modules, all 20 `nkrefine` modules from `CrateVerifierEq` through the verbatim PIN-9 `VerifierSourceNK` and `VerifierNK`, plus `nkrefine.AuditVerCrate`), every module exited `0` with `0` swaps ([lean-vercrate-runs.tsv](receipts/lean-vercrate-runs.tsv)). Combined single-file compilation wall time was 841.85 s (measured), with maximum peak RSS 6,149,892 KiB (5.86 GiB, on `nkrefine.VerifierCopyNK`; `nkrefine.ExplicitVerifierNK` peaked at 6,089,908 KiB in 132.70 s, `nkrefine.VerifierSourceNK` at 5,742,276 KiB in 31.85 s, and `nkrefine.VerifierNK` at 5,387,188 KiB in 33.34 s).

Running `#print axioms` across 171 declarations (`nkrefine.AuditVerCrate`, 2.60 s, 5,055,368 KiB, 0 swaps; [lean-vercrate-axioms.tsv](receipts/lean-vercrate-axioms.tsv)) records dependencies strictly within eight names from the 86-name V2-PIN-8/9 baseline (`Classical.choice`, `Quot.sound`, `propext`, `alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`, `solana_hash.Hash`, `solana_hash.Hash.to_bytes`, `solana_sha256_hasher.hashv`). Zero axioms were added or removed, and zero `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` dependencies appear.

## V2-PIN-10 stacking note

The V2-PIN-10 release candidate combines four source overlays applied in strict order onto the pinned V2-PIN-9 base tree (`43efee80665356da7e07ca4cbb9617f7f1f01cbc` + PIN-9 source):

| Order | Overlay script | Branch / directory | Files modified | Scope |
|---:|---|---|---|---|
| 1 | `overlay_poolswap.py` | `v2-128-pin10rc` (`docs/v2-128/poolswap/`) | `programs/aspis-pool/Cargo.toml`, `programs/aspis-pool/src/pair_forest_w24.rs`, `crates/solmath-fields/` (`=0.1.0`) | Pool Poseidon2 width-24 swap onto `solmath-fields` |
| 2 | `overlay_poolcap.py` | `v2-128-poolcap` (`docs/v2-128/poolcap/`) | `programs/aspis-pool/src/{lib.rs, pair_forest_w24.rs, processor.rs, deposit_limits.rs}` | Pool per-deposit and TVL caps |
| 3 | `overlay_foldpin.py` | `v2-128-foldpin` (`docs/v2-128/foldpin/`) | `crates/aspis-core/{Cargo.toml, src/field.rs, src/field/quintic.rs}`, `crates/aspis-r1-cost-probe/{Cargo.toml, src/f5w24_one_tx.rs}`, `programs/r1-cost-probe/Cargo.toml` | Verifier FOLDPIN (A + B + C) |
| 4 | `overlay_vercrate_full.py` | `v2-128-vercrate` (`docs/v2-128/vercrate/`) | `crates/aspis-core/{Cargo.toml, src/field.rs, src/field/quintic.rs, src/field/decic.rs}`, `programs/r1-cost-probe/Cargo.toml` (reuses `crates/solmath-fields/` placed by step 1) | Verifier full swap onto `solmath-fields` 0.1.0 behind default-off `sbpf-vercrate` |

Overlays 1–2 touch only `programs/aspis-pool/` (plus `crates/solmath-fields/`), while overlays 3–4 touch only `crates/aspis-core/`, `crates/aspis-r1-cost-probe/` and `programs/r1-cost-probe/`. Because `sbpf-vercrate` is default-off on `aspis-core` and enabled solely by `programs/r1-cost-probe`, overlays 3–4 leave the Pool, Registry and Upload ELFs and the Pool translation (`AspisV2Pool`) completely unaffected, while overlays 1–2 leave the Verifier ELF and translation (`AspisV2Pin8`) completely unaffected.

### Pinned translation hashes for V2-PIN-10

* **Verifier (`AspisV2Pin8`, vendored mode):** `Types.lean` `711667cb627d6870594c5be2433a93486848dcd3ecd749afd087fb7fb5eccf6c`, `Funs.lean` `5d3503d1319e32e23016243a7f483f15e25357e64f252a8c93b5b8412b9e1713`, `FunsExternal_Template.lean` `f0d175df` (unchanged), `TypesExternal_Template.lean` `0319aaf1` (unchanged). Registry mode produces zero code diffs (`Types.lean` `847937a7`, `Funs.lean` `037a85b2`).
* **Pool (`AspisV2Pool`, from `v2-128-pin10pool`):** `Types.lean` `6c308b5a`, `Funs.lean` `51111414` (unchanged by `foldpin` and `vercrate_full`).
* **Crate (`SolmathFields`, from `solmath-fields` 0.1.0 commit `dbd0753`):** `solmath-fields-0.1.0.crate` `ca51fdf2dc2feec5fda01e71e10abb7811904d056b61d438d9d3f6a0405fd5a7`.

### Cone modules a release replay must recompile for the verifier swap

Because `AspisV2Pin8.{Types, Funs}` changed, the full PIN-10 release replay (once the crate is published to crates.io and checked with `verify_published_crate_verifier.sh`) must recompile:

1. **Crate modules (11):** `SolmathFields.{Types, FunsExternal, Funs}`, `Poseidon`, `Field`, `Common`, `Qm31`, `Inv`, `Bytes`, `Quintic`, `Decic` (shared with the Pool cone).
2. **Staged verifier translation (2):** `AspisV2Pin8.{Types, Funs}` (staged via [stage_vercrate_lean.py](stage_vercrate_lean.py)).
3. **Verifier refinement chain (20):** `nkrefine.{CrateVerifierEq, CrateFieldBridge, Pin9VerifierArith, FoldpinArithExtra, FoldpinLaneVals, Pin9VerifierLoops, Pin9VerifierScan, VerifierLeafNK, SelectorsActiveNK, FoldpinWeights, FoldpinStatement, FoldpinVerifyCanon, VerifierBlocksNK, FoldpinVerifyRows, FoldpinVerifyBase, VerifierCopyNK, FoldpinVerifyHelpers, ExplicitVerifierNK, VerifierSourceNK, VerifierNK}` (all 20 already focused-compiled and audited here; `nkmodel.*` is unchanged and does not import `AspisV2Pin8`, though compiled cleanly in our isolated cache).
4. **Downstream `nkrefine` and `complete9` modules above `VerifierCopyNK` / `ExplicitVerifierNK` / `VerifierNK` (29, unchanged in source):** `nkrefine.{ProverNK, WalletCodeNK, PoolCodeNK, Single8Code}`, the 24 `complete9.*` modules transitively importing `ExplicitVerifierNK` (`RevSemanticNK9`, `RevPrepNK9`, `RevFinalNK9`, `OracleRevNK9`, `TopReverseNK9`, `PhaseClaims0NK9`, `PhaseClaims1NK9`, `PhaseSemNK9`, `PhaseFinalNK9`, `StepBoundNK9`, `Honest{Trace,Leaves,Bodies,Merkle,MerkleGen,Roots,Parse1,Parse2,Coins,Recorded,Stops,AcceptA,Accept,ProverVerify}NK9`, `Complete9`), and the PIN-10 headline audit module (replacing `AuditPin9.lean`).

## Provenance

Branch `v2-128-vercrate`, directory [proofs/v2/vercrate/](.).

* Scripts: [overlay_vercrate_full.py](overlay_vercrate_full.py), [make_diff_vercrate_full.py](make_diff_vercrate_full.py), [switch_verifier_to_crates_io.py](switch_verifier_to_crates_io.py), [build_verifier_dual.sh](build_verifier_dual.sh), [verify_published_crate_verifier.sh](verify_published_crate_verifier.sh), [stage_vercrate_lean.py](stage_vercrate_lean.py), [gen_crate_verifier_eq.py](gen_crate_verifier_eq.py), [gen_verifier_leaf_vercrate.py](gen_verifier_leaf_vercrate.py).
* Lean ports (18 files): [lean/nkrefine/](lean/nkrefine/) (`CrateVerifierEq.lean`, `CrateFieldBridge.lean`, `Pin9VerifierArith.lean`, `FoldpinArithExtra.lean`, `FoldpinLaneVals.lean`, `Pin9VerifierLoops.lean`, `Pin9VerifierScan.lean`, `VerifierLeafNK.lean`, `SelectorsActiveNK.lean`, `FoldpinWeights.lean`, `FoldpinStatement.lean`, `FoldpinVerifyCanon.lean`, `VerifierBlocksNK.lean`, `FoldpinVerifyRows.lean`, `FoldpinVerifyBase.lean`, `VerifierCopyNK.lean`, `FoldpinVerifyHelpers.lean`, `ExplicitVerifierNK.lean`); [VerifierSourceNK.lean](../nkrefine/VerifierSourceNK.lean) and [VerifierNK.lean](../nkrefine/VerifierNK.lean) compile verbatim from V2-PIN-9.
* Receipts: [full-elf-sha256.tsv](receipts/full-elf-sha256.tsv), [full-cuceil-cases.tsv](receipts/full-cuceil-cases.tsv), [full-summary.json](receipts/full-summary.json), [full-peak-functions.tsv](receipts/full-peak-functions.tsv), [full-invariant.tsv](receipts/full-invariant.tsv), [full-negative-summary.tsv](receipts/full-negative-summary.tsv), [full-diff-tests.txt](receipts/full-diff-tests.txt), [full-emit-sha256.tsv](receipts/full-emit-sha256.tsv), [full-runs.tsv](receipts/full-runs.tsv), [lean-vercrate-runs.tsv](receipts/lean-vercrate-runs.tsv), [lean-vercrate-axioms.tsv](receipts/lean-vercrate-axioms.tsv).
* Frozen crate input: `solmath-fields` 0.1.0, SolMath commit `dbd0753`, packaged `.crate` SHA-256 `ca51fdf2dc2feec5fda01e71e10abb7811904d056b61d438d9d3f6a0405fd5a7`.
