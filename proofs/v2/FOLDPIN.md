# FOLDPIN: verifier-only modular reduction and lazy quintic arithmetic on V2-PIN-9

FOLDPIN applies the three arithmetic optimisations evaluated in FOLDSAVE.md to the V2-PIN-9 sBPF verifier while leaving the Pool, Registry, Upload, prover, CLI wallet and browser WebAssembly targets byte-identical to V2-PIN-9. The overlay ([overlay_foldpin.py](foldpin/overlay_foldpin.py)) gates all three changes behind a default-off Cargo feature `sbpf-mod64-fold` enabled only by the verifier program's `aspis` feature. On sBPF v3, the built verifier drops from 857,224 bytes to 746,248 bytes with zero stack-frame diagnostics, the measured adversarial peak across the 28-case traced LiteSVM benchmark drops from 1,194,118 CU to 1,065,065 CU, and the analytical unconditional static ceiling drops from 1,225,810 CU to 1,098,951 CU under the poset sort bound. Every transaction still verifies and settles a staged proof in one transaction with no grinding.

Labels used below distinguish how each quantity was obtained. **Measured** quantities come directly from a LiteSVM execution, ELF inspection or timed compiler run; **computed** quantities come from the static ELF ceiling calculation or arithmetic over measured traces; **proved** quantities are established by machine-checked Lean 4 theorems against the re-emitted verifier translation.

## Source overlay and verifier-only scoping

The overlay patches six files of the V2-PIN-9 source tree (built from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the PIN-9 overlay stack) and verifies every pre-patch SHA-256 digest before editing.

1. **Component A (`fold_m31`).** In `crates/aspis-core/src/field/quintic.rs`, `fold_m31(x)` computes `x % P_U64` instead of `(x & P_U64) + (x >> 31)` when `sbpf-mod64-fold` is enabled, compiling to a single sBPF v3 `mod64` instruction.
2. **Component B (lazy reduction).** In `crates/aspis-core/src/field/quintic.rs`, a new helper `Quintic::mul_lazy` reduces the four high-degree convolution terms `c5..c8` once each via `fold_m31` and leaves the low accumulators `r0..r3` unreduced; `Quintic::mul`, `Quintic::mul_add` and `Quintic::square` perform one final reduction per limb after adding any canonical addend. In `Prepared::mul` and `Prepared::mul_add`, each limb reduces its first three products once and adds the final two products and any addend before the single final reduction. In `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs`, `lane_vals_f` accumulates each query lane in five groups of four products plus the twenty-first product, applying one remainder per group instead of folding after every product.
3. **Component C (verifier-only `reduce_u64`).** In `crates/aspis-core/src/field.rs`, `reduce_u64(x)` computes `(x % (P as u64)) as u32` when `sbpf-mod64-fold` is enabled, removing the two shift-and-mask folds and conditional subtraction from standalone `M31::mul` calls inside the verifier.

The Cargo manifests `crates/aspis-core/Cargo.toml` and `crates/aspis-r1-cost-probe/Cargo.toml` declare `sbpf-mod64-fold` as an opt-in feature that defaults to off, and only `programs/r1-cost-probe/Cargo.toml` enables it inside its `aspis` feature. Every existing PIN-9 definition stays at its original line and column by placing `#[cfg(not(feature = "sbpf-mod64-fold"))]` on its existing attribute line and appending the `#[cfg(feature = "sbpf-mod64-fold")]` definitions at the end of each source file. Off-chain targets (prover, CLI wallet and browser WASM) and the other on-chain programs (Pool, Registry and Upload) therefore compile the untouched PIN-9 code, avoiding the x86 and WASM slowdown of constant-divisor 64-bit remainder instructions and keeping their Charon/Aeneas translations unchanged.

## Built artefacts and Charon/Aeneas translations

Two clean sBPF v3 verifier builds (`v1` and `v2`, profile N: fat LTO, one codegen unit, `opt-level=2`) produced byte-identical ELFs with zero stack-frame diagnostics. Rebuilding the Pool, Registry and Upload programs from the overlaid source tree reproduced the V2-PIN-7, V2-PIN-8 and V2-PIN-9 ELFs byte for byte, and all 28 cached CUCEIL proof files kept identical SHA-256 digests ([elf-sha256.tsv](foldpin/receipts/elf-sha256.tsv), [proof-cache.sha256](foldpin/receipts/proof-cache.sha256)).

| Artefact | Bytes | Delta vs PIN-9 | SHA-256 prefix | Frame diags | Status vs PIN-9 |
|---|---:|---:|---|---:|---|
| `aspis_r1_cost_probe_program.so` (`v1`) | 746,248 | -110,976 | `112ab706` | 0 | Verifier only (reproducible) |
| `aspis_r1_cost_probe_program.so` (`v2`) | 746,248 | -110,976 | `112ab706` | 0 | Byte-identical to `v1` |
| `aspis_pool.so` | 313,712 | 0 | `6e7e3627` | 28 | Byte-identical to PIN-7/8/9 |
| `aspis_registry.so` | 179,312 | 0 | `0ff3ed91` | 0 | Byte-identical to PIN-7/8/9 |
| `aspis_upload.so` | 19,512 | 0 | `cd59a36c` | 0 | Byte-identical to PIN-7/8/9 |

I re-emitted all four Rust crates using the pinned toolchain (Charon 0.1.315, Aeneas `0d21a9ec`, Rust nightly 2026-09-17, Lean 4.36.0-rc2), passing `--features sbpf-mod64-fold` only for `AspisV2` to match the sBPF verifier build configuration ([emit-sha256.tsv](foldpin/receipts/emit-sha256.tsv)).

| Namespace | File | FOLDPIN SHA-256 prefix | Status vs PIN-9 |
|---|---|---|---|
| `AspisV2` (verifier) | `Funs.lean` | `c9818e56` | Changed (0 removed, 3 added, 9 changed) |
| `AspisV2` (verifier) | `Types.lean` | `dbb9bdea` | Byte-identical to PIN-9 |
| `AspisV2` (verifier) | `FunsExternal_Template.lean` / `TypesExternal_Template.lean` | `f0d175df` / `0319aaf1` | Byte-identical to PIN-9 |
| `AspisV2Prover` | `Funs.lean` / `Types.lean` | `1e91640d` / `bb42c54b` | Byte-identical to PIN-9 |
| `AspisV2Client` | `Funs.lean` / `Types.lean` | `86239948` / `e5f8709f` | Byte-identical to PIN-9 |
| `AspisV2Pool` | `Funs.lean` / `Types.lean` | `a7c06663` / `02421c92` | Byte-identical to unpatched PIN-9 emission (`base9n`); zero code diffs vs PIN-7 (`25c09b9f`) |

Across the entire `AspisV2/Funs.lean` translation, the diff relative to V2-PIN-9 is confined to the arithmetic helpers and the single caller body whose loop structure changed. Zero declarations were removed, three were added (`Quintic.mul_lazy`, `lane_vals_f_loop1_loop0_loop0` and `lane_vals_f_loop1_loop0_loop0.body`), and nine changed (`field.reduce_u64`, `quintic.fold_m31`, `Quintic.mul`, `Quintic.mul_add`, `Quintic.square`, `Prepared.mul`, `Prepared.mul_add`, `lane_vals_f_loop1.body` and `lane_vals_f_loop1_loop0.body`). Staging `AspisV2` under the `AspisV2Pin8` namespace produces `Types.lean` (`d87e2bd6`) and `Funs.lean` (`1e4d559d`), both compiling cleanly with zero external template changes.

## Compute units and runtime gates

All four runtime gates ran on the built verifier (`112ab706`) and pinned Pool (`6e7e3627`) in capped release scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, zero swaps).

| Metric | Kind | V2-PIN-9 | FOLDSAVE A+B | FOLDPIN A+B+C | Saving vs PIN-9 |
|---|---|---:|---:|---:|---:|
| Verifier ELF size (bytes) | Measured | 857,224 | 748,072 | 746,248 | 110,976 |
| Adversarial peak (`adv_241_wc_max_c2700_pref1_rol_d18_coll`) | Measured | 1,194,118 | 1,071,153 | 1,065,065 | 129,053 |
| Verifier CPI portion on peak (811,182 insns + SHA syscalls) | Measured | 1,124,188 | 1,001,223 | 995,135 | 129,053 |
| Pool and CPI overhead on peak | Measured | 69,930 | 69,930 | 69,930 | 0 |
| Ceiling without rare events (poset sort) | Computed | 1,206,118 | 1,085,389 | 1,079,135 | 126,983 |
| Ceiling with 8 query blocks (poset sort) | Computed | 1,213,406 | 1,092,677 | 1,086,423 | 126,983 |
| Unconditional static ceiling (poset sort, 45 OOD retries) | Computed | 1,225,810 | 1,105,333 | 1,098,951 | 126,859 |
| Unconditional static ceiling (naive sort, 45 OOD retries) | Computed | 1,226,674 | 1,106,197 | 1,099,815 | 126,859 |

Every one of the 28 CUCEIL cases passed strict verification (`all_strict_pass = true`) and reconciled with zero instruction or CU error against the LiteSVM meter ([cuceil-cases.tsv](foldpin/receipts/cuceil-cases.tsv), [summary.json](foldpin/receipts/summary.json)). Static analysis reports 88,242 `.text` instructions (down from 102,100 in PIN-9), 4,541 static `mod64` instructions, 42,199 executed `mod64` instructions on the peak case, and `rare_p_twofold_sites = 0`. Comparing the seven fixed-allowance functions (`merged_tree_f5`, `merged_tree_pair_f5`, `merged_merkle_f5`, `verify_parents_prefixed_f5`, `verify_parents_pair_prefixed_f5`, `TranscriptF5::queries` and `require_distinct_accounts`) confirmed 7 of 7 are instruction-for-instruction identical to PIN-9 ([invariant.tsv](foldpin/receipts/invariant.tsv)), so all carried-over static allowances remain valid.

On the signed negative suite, 199 of 199 tests passed (177 single-check rejections with protected state unchanged and 22 positive controls) with zero outcome mismatches against PIN-9 ([negative-summary.tsv](foldpin/receipts/negative-summary.tsv)). In a standalone overflow-checked release differential crate ([make_diff_foldpin.py](foldpin/make_diff_foldpin.py)), all 6 tests passed in 76.26 s with zero panics or output differences ([diff-tests.txt](foldpin/receipts/diff-tests.txt)): `u64` edge values including the tight `r3 + add = 2^64 - 12` margin, 4,000,000 random `u64` inputs to `reduce_u64`, 2,000,000 random biased triples, dot products and inverses, `lane_vals_f` on worst-case `(P - 1)` and random openings, and all 282,475,249 pairs of the 7^5 edge grid.

## Formal proofs and axiom audit

All Lean proofs were checked by focused single-file compiles (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1`) in a fresh object directory against the re-emitted `AspisV2Pin8` translation (`1e4d559d`) and the unchanged `nkmodel` modules. No full or cone replay was run.

### Arithmetic helper equalities and no-overflow bounds (proved)

In [Pin9VerifierArith.lean](foldpin/lean/nkrefine/Pin9VerifierArith.lean), [FoldpinArithExtra.lean](foldpin/lean/nkrefine/FoldpinArithExtra.lean) and [FoldpinLaneVals.lean](foldpin/lean/nkrefine/FoldpinLaneVals.lean), we proved the helper equalities and every checked `u64` no-overflow bound required by Aeneas's semantics:

* **Component C (unconditional).** `eq_foldpin_field_reduce_u64`, `eq_foldpin_M31_mul`, `eq_foldpin_M31_reduce_u64` and `eq_foldpin_CM31_mul` prove function-level equality with V2-PIN-7/8/9 for all `u64` inputs (or all `M31` / `CM31` inputs).
* **Component A.** `fold_m31_foldpin_ok` proves `fold_m31 x = ok (x % P)` with result strictly below `P` for every `u64`, `fold_m31_foldpin_le_old` proves the new fold output is never larger than the old fold output, and `fold_m31_eq_of_lt` proves direct equality whenever `x < P * 2^31` (matching `red1_eq_of_lt` and unconditional `eq_pin9_red_u64`).
* **Component B no-overflow and value specifications.** `mul_lazy_add_tight_margin` explicitly proves the tightest arithmetic margin `4 * P^2 + 8 * P - 8 = 2^64 - 12 < 2^64` (valid even for limbs up to `P`), and `mul_lazy_spec_of_le_p` proves every intermediate checked addition in `Quintic.mul_lazy` succeeds without overflow and yields limbs congruent modulo `P` to the exact quintic product with bounds `r0 <= P^2 + 6P`, `r1 <= 2P^2 + 7P`, `r2 <= 3P^2 + 7P`, `r3 <= 4P^2 + 7P` and `r4 <= P^2 + 2P`. From these bounds, `Quintic_mul_eq_of_le_p`, `Quintic_mul_add_eq_of_le_p` and `Quintic_square_eq_of_le_p` establish exact equality with PIN-9 for all inputs with limbs `<= P`; `Prepared_mul_eq_of_canon` and `Prepared_mul_add_eq_of_canon` establish equality for canonical inputs (with intermediate sum bounded by `2(P - 1)^2 + 2(P - 1) < 2^63`); and `mul_raw_rel_of_le_p` plus `DenseDot_push_rel` / `DenseDot_finish_eq` / `ScalarDot_push_rel` / `ScalarDot_finish_eq` transport the dot-product accumulators across the tighter `fold_m31` bound. For `lane_vals_f`, `lane_vals_f_group4_no_overflow` explicitly proves the group-of-four accumulator bound `4 * (P - 1)^2 + (P - 1) = 18,446,744,041,497,296,910 < 2^64`, and `lane_vals_f_eq_of_canon` proves exact equality of the refactored `5 x 4 + 1` loop with PIN-9's 21-step loop on canonical inputs.

### Verifier refinement chain

We regenerated [VerifierLeafNK.lean](foldpin/lean/nkrefine/VerifierLeafNK.lean) (399 leaf equalities against V2-PIN-7) and proved canonical-input equality and canonical-output preservation across every affected verifier helper in [Pin9VerifierLoops.lean](foldpin/lean/nkrefine/Pin9VerifierLoops.lean), [Pin9VerifierScan.lean](foldpin/lean/nkrefine/Pin9VerifierScan.lean), [FoldpinWeights.lean](foldpin/lean/nkrefine/FoldpinWeights.lean), [FoldpinStatement.lean](foldpin/lean/nkrefine/FoldpinStatement.lean), [FoldpinVerifyCanon.lean](foldpin/lean/nkrefine/FoldpinVerifyCanon.lean), [FoldpinVerifyRows.lean](foldpin/lean/nkrefine/FoldpinVerifyRows.lean), [FoldpinVerifyBase.lean](foldpin/lean/nkrefine/FoldpinVerifyBase.lean) and [FoldpinVerifyHelpers.lean](foldpin/lean/nkrefine/FoldpinVerifyHelpers.lean). Using those helpers, we re-ported [SelectorsActiveNK.lean](foldpin/lean/nkrefine/SelectorsActiveNK.lean), [VerifierBlocksNK.lean](foldpin/lean/nkrefine/VerifierBlocksNK.lean), [VerifierCopyNK.lean](foldpin/lean/nkrefine/VerifierCopyNK.lean) and [ExplicitVerifierNK.lean](foldpin/lean/nkrefine/ExplicitVerifierNK.lean), and compiled the unchanged PIN-9 [VerifierSourceNK.lean](nkrefine/VerifierSourceNK.lean) (`659c8ada`) and [VerifierNK.lean](nkrefine/VerifierNK.lean) (`aede48e5`) directly on top.

* **Headline theorems with unchanged statements:** `selectors_active_nk_refines` (`SelectorsActiveNK`); `pin8_domain_tag_bytes`, `cross_crate_binding_24_pin8_eq`, `s2_inactive_groups_nk_exact`, `accum_inactive_and_mask_f_nk_refines`, `at_table_g_nk_refines` and `semantic_packed_24_nk_refines` (`VerifierBlocksNK`); `evaluate_pair_with_selectors_24_nk_refines` and `terminal_f5w24_nk_refines` (`VerifierCopyNK`); `back_read_state_f5_with_slices_nk`, `back_verify_unobserved_with_slices_nk` and `returns_verify_nk` (`ExplicitVerifierNK`); all 12 theorems in `VerifierSourceNK` (`final_split_nk` through `source_log_nk`); and all 6 headlines in `VerifierNK` (`cube_evaluate_folded_nk_eq`, `supertrace_coins_nk`, `emitted_accepts_nk`, `emitted_accepts_nk_library4`, `verifier_pin8_accepts_implies_acceptsNK` and `verifier_pin8_extracts_nk`).
* **Internal lemmas whose statements changed:** only two internal stage-erasure lemmas in [ExplicitVerifierNK.lean](foldpin/lean/nkrefine/ExplicitVerifierNK.lean), neither of which is called outside `ExplicitVerifierNK`. `back_PreparedF5W24_from_proof_with_slices_nk` now takes a word-canonicality premise on `proof[OFF_OOD..OFF_INACTIVE]`, and `back_final_sumcheck_checks_f5_nk` now takes canonicality premises on `p`, `final_message`, `claim`, `rhs2` and `powers`. Both premises are discharged inside `back_verify_unobserved_with_slices_nk` from `canonical_scan_f5`, leaving `back_verify_unobserved_with_slices_nk`, `returns_verify_nk`, `VerifierSourceNK` and `VerifierNK` completely unchanged in statement.

Across all 27 compiled Lean modules (542.97 s total wall time, peak RSS 6,136,784 KiB, exit 0, zero swaps; [lean-foldpin-runs.tsv](foldpin/receipts/lean-foldpin-runs.tsv)), every `#print axioms` audit across 147 declarations ([lean-foldpin-axioms.tsv](foldpin/receipts/lean-foldpin-axioms.tsv)) depends strictly on a subset of eight names inside the 86-name V2-PIN-8/9 baseline (`Classical.choice`, `Quot.sound`, `propext`, `alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`, `solana_hash.Hash`, `solana_hash.Hash.to_bytes`, `solana_sha256_hasher.hashv`). Zero axioms were added or removed, and zero `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` dependencies appear.

## What remains for the release replay

Focused verifier compilation stops at `nkrefine.VerifierNK`. Promoting FOLDPIN into a pinned release requires the release-point cone and full manifest replay handled by the release lead:

1. Verify whether `complete9/RevSemanticNK9.lean` needs any update against `foldpin`'s `AspisV2Pin8/Funs.lean` (`AspisV2Prover` and `AspisV2Client` are unchanged, so prover-side arithmetic modules do not change, while verifier-side reverse links that inspect `AspisV2Pin8` arithmetic may need canonicality transport if any unfold changed bodies).
2. Recompile the downstream composition cone above `nkrefine.VerifierNK` (`PoolCodeNK`, `Pool8`, `Single8`, `WalletCodeNK` and the top-level security headlines) against the staged `AspisV2Pin8` translation and record one clean-room full manifest replay and axiom audit.
3. If promoted to a new pin, bump `PROFILE_BINDING` and `RELEASE_BINDING` in the verifier adapter and client, rebuild the ID-bound verifier ELF, and run the end-to-end wallet and relayer lifecycle check.

Security obligations outside the Lean replay remain those recorded in [CLOSEOUT8.md](CLOSEOUT8.md#remaining-obligations) and [TRUST-V2.md](TRUST-V2.md).

## Stacking with Pool overlays

FOLDPIN composes cleanly with the two Pool candidate overlays on the archive branches because the modified source file sets are pairwise disjoint:

* **FOLDPIN (`v2-128-foldpin`, `foldpin/overlay_foldpin.py`):** `crates/aspis-core/Cargo.toml`, `crates/aspis-core/src/field.rs`, `crates/aspis-core/src/field/quintic.rs`, `crates/aspis-r1-cost-probe/Cargo.toml`, `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs`, `programs/r1-cost-probe/Cargo.toml`.
* **Pool permutation swap (`archive/v2-128-fields`, `poolswap/overlay_poolswap.py`, commit `c0390bf9`):** `programs/aspis-pool/Cargo.toml`, `programs/aspis-pool/src/pair_forest_w24.rs`, `Cargo.lock`, plus new crate `crates/solmath-fields`.
* **Pool deposit limits (`archive/v2-128-poolcap`, `poolcap/overlay_poolcap.py`, commit `6ebe85d3`):** `programs/aspis-pool/src/deposit_limits.rs`, `programs/aspis-pool/src/lib.rs`, `programs/aspis-pool/src/pair_forest_w24.rs`, `programs/aspis-pool/src/processor.rs`.

Zero source files are shared between FOLDPIN and either Pool overlay, and because `sbpf-mod64-fold` is enabled only by `programs/r1-cost-probe`, neither Pool overlay activates FOLDPIN code inside `aspis-pool`.

## Provenance and receipts

Branch `v2-128-foldpin`, directory [foldpin/](foldpin/).

* Overlay and generators: [overlay_foldpin.py](foldpin/overlay_foldpin.py), [make_diff_foldpin.py](foldpin/make_diff_foldpin.py), [gen_verifier_leaf_foldpin.py](foldpin/gen_verifier_leaf_foldpin.py).
* Build, gate and emission receipts: [elf-sha256.tsv](foldpin/receipts/elf-sha256.tsv), [emit-sha256.tsv](foldpin/receipts/emit-sha256.tsv), [cuceil-cases.tsv](foldpin/receipts/cuceil-cases.tsv), [proof-cache.sha256](foldpin/receipts/proof-cache.sha256), [summary.json](foldpin/receipts/summary.json), [invariant.tsv](foldpin/receipts/invariant.tsv), [negative-summary.tsv](foldpin/receipts/negative-summary.tsv), [diff-tests.txt](foldpin/receipts/diff-tests.txt).
* Lean proof modules and receipts: [foldpin/lean/nkrefine/](foldpin/lean/nkrefine/), [lean-foldpin-runs.tsv](foldpin/receipts/lean-foldpin-runs.tsv), [lean-foldpin-axioms.tsv](foldpin/receipts/lean-foldpin-axioms.tsv).
