# Single-transaction feasibility of a quintic V2 verifier

An updated component-summed SBF v3 measurement in [REMAINDER.md](REMAINDER.md) shows that a single-transaction native quintic verifier over F = M31[X]/(X⁵ − X − 6) with width-24 Poseidon2 (`d = 10` digest limbs), full F-valued out-of-domain sampling and single-column F masking now projects to **1,137,193 CU** at 36 columns (132,807 CU below the 1,270,000-CU headroom objective and 162,806 CU below the 1,299,999-CU strict limit), or **1,167,902 to 1,169,902 CU** at 40 columns when adding four auxiliary partial-round witness columns to retain 1,024 trace rows. The earlier preliminary conclusion in this note held 847,624 CU of the OPENING2 withdrawal fixed at eight-limb E cost and therefore projected 1,351,998 to 1,392,998 CU. Full-transaction bracketing of that 847,624-CU block in [REMAINDER.md](REMAINDER.md) showed that 271,853 CU of the unmeasured remainder (chiefly `Prepared::from_point` claim batching at 96,831 CU and `final_sumcheck_checks` outside `PointWeights` at 134,209 CU) together with `joint_base` and `line_sums` inside opening folds are extension-field calculations that shrink substantially in F, while five protocol-preserving overlays on the complete E build recovered a further 19,222 CU of field-independent adapter, transcript and Merkle savings (35,652 CU total on E, bringing E from 1,712,102 to 1,676,450 CU). The eight-limb E verifier remains well above 1,270,000 CU. Target not yet established; the quintic figures remain component-summed SBF v3 measurements rather than an integrated native-F verifier ELF, and adaptive list binding, V2 copy candidate charges, an effective extractor and abort budget, shared-oracle adaptive transport, accepted-run source refinement, joint adaptive privacy simulation and any >256-bit tree collision margin remain open.

Here p = 2³¹ − 1, M = F_p, C = M[i]/(i² + 1), K = C[u]/(u² − (2 + i)), E = K[v]/(v² − u) and F = M[X]/(X⁵ − X − 6). Every quantity below is labelled as measured, proved or estimated.

## 1. Tuned quintic kernels and measured terminal sections

The quintic diagnostic builds directly on the reconstructed OPENING2 source tree pinned by [opening2-sources.sha256](opening2-sources.sha256). To avoid modelling error, we ported `point_copy.rs`, `point_terminal.rs` and `point_poseidon.rs` verbatim onto a drop-in quintic field module `quint_field.rs`, and ported the heap-allocated `PointWeights` evaluator from [fix_ood.py](fix_ood.py) together with `wide_round` from `point_verify.rs` onto F. All table constants (`COPY_LINKS`, `COPY_PATTERNS`, `ACTIVE_ROW_MASKS`, `S2_INACTIVE_GROUPS`, `S2_INACTIVE_MASKS`, `POOL_V1_PAIR_EMPTY_ROOTS_V1` and the Plonky3 0.6.1 Poseidon2 constants) come directly from the reconstructed tree. Extension-field inputs and public digests are deterministic pseudo-random stand-ins generated from three seeds (17, 23 and 31) with the exact fee-37 SPL withdrawal control flow (`Withdrawal` variant, `fee_amount = 37`, `next_pair_index = 1`, `carry = 1 < 20`), passed through `core::hint::black_box` to prevent constant folding.

The quintic kernels apply four delayed-reduction optimisations over [TOWER.md](TOWER.md). First, because every reduced convolution coefficient c_k after a single 31-bit fold `(x & p) + (x >> 31)` satisfies c_k ≤ 8p, the five linear combinations modulo X⁵ − X − 6 (namely c_0 + 6c_5, c_1 + c_5 + 6c_6, c_2 + c_6 + 6c_7, c_3 + c_7 + 6c_8 and c_4 + c_8) stay strictly below 50p < p · 2³¹ and require one final fold and one conditional subtraction instead of two folds. Second, squaring uses a dedicated 15-multiplication symmetric formula instead of 25-multiplication dense multiplication. Third, `DenseDot` accumulates unreduced 64-bit convolution sums (below 50p per product, so 4,096 products remain below 2⁴⁹) and reduces once in `finish`, while `pack_base4` packs four elements in the M-linearly independent basis {1, X, X², X³} with only positive coefficients in {1, 6} and one reduction per limb. Fourth, `wide_round_f` unpacks the round challenge into five 64-bit registers once per round and fuses the coefficient addition into the single final fold of each Horner step. Native release differential tests in `quint_diff` passed 10,000 cases per field operation (including zero, one and p − 1) against independent signed `i128` polynomial convolution, `DenseDot` and `ScalarDot` up to 4,096 maximal-limb terms, 1,000 cases of fused `external_linear_packed_f` at widths 16 and 24, the official Plonky3 0.6.1 width-16 and width-24 KAT vectors lifted to F, and 1,000 rounds of `wide_round_f`.

Measured median SBF v3 primitive costs across the three seeds (128 iterations each, after subtracting the measured 210-CU empty bracket, recorded in [microbench.csv](quint-evidence/microbench.csv)) are 203.98 CU for `F::mul` (down from 217.14 CU in TOWER.md), 143.09 CU for 15-multiplication `F::square` (down from 162.09 CU), 60.24 CU for `F::add`, 54.43 CU for `F::mul_m31`, 129.35 CU for `F::pack_base4`, 205.50 CU per `F::DenseDot` term (down from 263.48 CU) and 45.72 CU per `F::ScalarDot` term. In the same ELF, the E controls measured 487.56 CU for `E::mul` and 334.12 CU for `E::square`.

To validate the standalone SBF diagnostic harness against the full-transaction OPENING2 profile, we also compiled and timed the unmodified OPENING2 E functions for five terminal sections inside the same ELF on the same stand-in withdrawal inputs. Every E control agreed with [opening2-profile.csv](opening2-profile.csv) within 0.01% to 0.41% (at most 128 CU difference across 624,000 CU). All quintic and diagnostic functions compiled with zero SBF stack frame overflows.

| Section (all values measured in SBF v3) | E in OPENING2, CU | E control in same harness, CU | F (OPENING2 2-copy / 2-θ shape), CU | F (native 1-copy / 1-θ shape), CU | E / F ratio (native) |
|---|---:|---:|---:|---:|---:|
| Selector table | 44,740 | 44,709 | 18,752 | 18,752 | 2.39× |
| Poseidon terminal (width 16, incl. block selector sum) | 133,299 | 133,331 | 57,021 | 57,021 | 2.34× |
| Packed payment constraints | 172,245 | 172,373 | 72,633 | 72,633 | 2.37× |
| Copy checks | 254,274 | 254,246 | 143,251 | 122,970 | 2.07× |
| Constraint combination | 19,088 | 18,993 | 13,485 | 6,516 | 2.93× |
| Final opening weights (2 OOD points) | 144,672 | — | 66,939 | 66,939 | 2.16× |
| Ten Horner rounds and decoding | 96,160 | — | 72,495 | 72,495 | 1.33× |
| **Sum of seven measured sections** | **864,478** | — | **444,576** | **417,326** | **2.07×** |

Three measurements outside this core table are also recorded in [sections.csv](quint-evidence/sections.csv). Evaluating `PointWeights` in F with three OOD points instead of two cost 74,280 CU, giving a measured delta of +7,341 CU for a third OOD point inside `PointWeights`. Evaluating the terminal equality product, μ weighting and mask addition (`terminal_finish_f`, corresponding to the 13,916-CU gap between markers 105 and 12 in OPENING2) cost 6,011 CU in F, saving 7,905 CU. In the existing OPENING2 layout, `Final opening weights` used K-valued OOD points (144,672 CU), whereas the measured 66,939 CU for F already evaluates full F-valued OOD circle factors on the heap. The lower speedup ratio on two copy checks (1.78×) and two-pass constraint combination (1.42×) occurs because E multiplies by K-valued challenges λ and θ via `mul_qm31` instead of full E multiplication; switching to F's single copy check and single θ pass recovers a 2.07× and 2.93× speedup.

## 2. Semantic digest widening in F and in E

As established from the spend-relation source in [REPAIR.md](REPAIR.md) (`crates/aspis-statement/src/poseidon2.rs:56–60`, `spend.rs:121–156`, `payment_relation.rs:581–582`, `pair_trace.rs:364–374,580–585`), the current eight-limb M31 Poseidon2 digest has range p⁸ ≈ 2²⁴⁸ and generic birthday collision scale p⁴ ≈ 2¹²⁴. An offline collision in `note_commitment` (`DOMAIN_NOTE`), `merkle_node_compress_v3` (pair-leaf and Merkle compression) or `derive_owner_key` (`DOMAIN_OWNER_KEY`) directly produces a valid witness to a false accepted spend (arbitrary value inflation or double spend). Widening these three digests beyond eight M31 limbs is therefore mandatory for more than 128 bits of classical security.

We built and differential-tested SBF prototypes of the state-only two-round-per-row Poseidon2 terminal for both widening designs in both F and E:

- **(a) Width-24 Poseidon2 with Plonky3 0.6.1 parameters (`R_F = 8 = 4 + 4`, `R_P = 22`, 30 rounds total).** The external linear layer applies `M_4` to six four-element chunks and adds column sums across all six chunks; the internal linear layer applies `1 + Diag([-2, 2⁰, 2¹, …, 2²²])`; the output produces six base-4 packed lanes. In `quint_diff`, the projected width-24 oracle vanished identically on all 15 two-round transitions of the official Plonky3 0.6.1 width-24 KAT trace in both F and E.
- **(b) Two domain-separated width-16 Poseidon2 permutations (`R_F = 8`, `R_P = 14`, 32 state columns, 8 packed lanes, 16 output limbs).** We measured both a shared-constant implementation (interpolating the identical width-16 round constants once and injecting domain separation into the row-0 capacity) and two independent calls. Native checks verified bit-for-bit equality between the shared and independent evaluators in both F and E.

| Field and Poseidon2 terminal variant (measured in SBF v3, median across 3 seeds) | Terminal CU | Delta vs width-16, CU | Ratio vs width-16 |
|---|---:|---:|---:|
| F, width-16 baseline (`evaluate_state_only_poseidon_oracle_projected`) | 54,528 | 0 | 1.000× |
| F, width-24 (`R_F = 8, R_P = 22`, 6 packed lanes) | 81,576 | +27,048 | 1.496× |
| F, 2× width-16 domain-separated (shared constants, 8 packed lanes) | 104,692 | +50,164 | 1.920× |
| F, 2× width-16 domain-separated (independent calls, 8 packed lanes) | 109,066 | +54,538 | 2.000× |
| E, width-16 control (`evaluate_state_only_poseidon_oracle_projected`) | 129,359 | 0 | 1.000× |
| E, width-24 (`R_F = 8, R_P = 22`, 6 packed lanes) | 191,381 | +62,022 | 1.479× |
| E, 2× width-16 domain-separated (shared constants, 8 packed lanes) | 247,487 | +118,128 | 1.913× |
| E, 2× width-16 domain-separated (independent calls, 8 packed lanes) | 258,744 | +129,385 | 2.000× |

*(Note: Mode 3 and Mode 4 bracket `evaluate_state_only_poseidon_oracle_projected` directly without the 56-addition `sum_high(selectors, &[0..57])` helper, accounting for the exact 2,493-CU offset in F and 3,972-CU offset in E against Table 1; all deltas are measured identically.)*

### Collision-resistance comparison for the three affected primitives

Width-24 Poseidon2 (option a) achieves at least 128-bit generic collision resistance across all three primitives with standard sponge indifferentiability and single-permutation Merkle compression. Choosing digest width d = 10 and capacity c = 10 leaves rate r = 14 (or d = 9, c = 9, r = 15). Under an ideal width-24 permutation, sponge indifferentiability holds up to generic inner collision scale p^{c/2} = p⁵ ≈ 2¹⁵⁵·⁰ for c = 10 (or p^{4.5} ≈ 2¹³⁹·⁵ for c = 9), covering `note_commitment` (2 permutations at rate 14 for a 2d + 2 = 22-limb preimage) and `derive_owner_key` (1 permutation). For `merkle_node_compress_v3`, two 10-limb child digests occupy 2d = 20 ≤ 24 limbs, leaving four capacity limbs for domain separation and producing a 10-limb digest (generic birthday scale p⁵ ≈ 2¹⁵⁵·⁰) in one single permutation.

Two domain-separated width-16 permutations (option b) fail to provide standard >128-bit sponge indifferentiability or single-pair Merkle compression, and cost nearly twice as much on SBF. For `derive_owner_key` (a single-block call on an 8-limb key with no chaining), concatenating two domain-separated width-16 outputs gives 16 limbs with generic collision scale p⁸ ≈ 2²⁴⁸. For `note_commitment` and `merkle_node_compress_v3`, however, each width-16 rate-8 sponge has capacity c = 8 (248 bits), so the Bertoni–Daemen–Peeters–Van Assche sponge indifferentiability bound breaks down at p⁴ ≈ 2¹²⁴ queries. Even without indifferentiability, two domain-separated width-16 permutations cannot compress two 16-limb child digests (32 limbs) in one parallel pair. Splitting the children across the two permutations (`P_1(L_0‖R_0) ‖ P_2(L_1‖R_1)`) drops collision resistance back to 2¹²⁴ on either half independently, whereas feeding all 32 limbs into both rate-8 sponges requires four permutations per sponge (eight width-16 permutations per Merkle node, expanding the 45 Merkle nodes from 45 blocks to 360 blocks and forcing a 4,096-row or 8,192-row trace). On SBF, the terminal evaluation alone costs +50,164 CU in F and +118,128 CU in E while adding 16 state columns instead of 8. Width-24 Poseidon2 is therefore the strictly superior widening choice in both security and compute.

## 3. Quintic protocol design and security screens

Because 5 is prime, the only proper subfield of F = M[X]/(X⁵ − X − 6) is M = F_p, so neither C nor K embeds into F. A complete quintic protocol replaces every K-valued object catalogued in [TOWER.md](TOWER.md) with a native F-valued counterpart while keeping the M31 circle encoding domain unchanged.

### Replacing K-valued objects

| Object | Eight-limb E protocol | Native quintic F protocol |
|---|---|---|
| Committed extension columns | Three K columns (`H1`, `G`, `D`): 12 M31 lanes | Two F columns (`H`, `D`): 10 M31 lanes (28 total cols at width 16; 36 at width 24) |
| Copy check and helper | Two K helpers (`H1` and active rows of `G`), two K pairs `(λ_1, χ_1), (λ_2, χ_2)` | One F helper `H` (214 active rows, 810 F-random inactive rows), one F pair `(λ, χ)` |
| Sumcheck mask | Split K halves `D + vG`, 560+2 K entries (`d[448], g[448]` repair in REPAIR.md) | Single F column `D`, 280 F entries (14 of 16 in blocks 4..19, 60..63), 744 F spare entries |
| Constraint combination | Two K Horner passes `P(θ_0) + v P(θ_1)` (56 muls) | Single F Horner pass `P(θ)` (28 muls at width 16; 30 at width 24) |
| Sumcheck round challenges | Restricted 5-coordinate subset of E (141.918 bits) | Unrestricted full F (146.923 bits) |
| Residual batching | Split `(a ∈ K, b ∈ M)`, Bézout bound `256 a_5` (147.000 bits) | Full `ρ ∈ F`, direct degree-16 bound `16 a_5` (151.000 bits); same 5-limb `joint_base` layout |
| OOD circle parameters | `E \ CM31` (REPAIR.md), rejecting p² subfield values including ±i | `F \ M`, rejecting p subfield values; no singular poles exist in F |

### Masking freedom count and rank criterion in F (proved)

In the E protocol, masking lost two K-dimensions at five-coordinate points because the prover committed `D` and `G` in the subfield K while opening `D(α)` and `G(α)` separately in E ([MASK-FIVE.md](MASK-FIVE.md)). In the quintic protocol, `D ∈ F¹⁰²⁴` is committed in F itself, there is no separate `G` mask column, and the verifier opens the single value `D(α) = M(α) ∈ F` at kind 4. No extra index-448 coefficient is needed.

**Proposition (unconditional round-and-terminal rank in F, proved).** Partition `D ∈ F¹⁰²⁴` into the 280 selected mask coefficients `H_sel = F²⁸⁰` (`d_{i,j}` for 0 ≤ i ≤ 9, 0 ≤ j ≤ 27) and the 744 spare entries `S = F⁷⁴⁴`. Let `R: F²⁸⁰ → F²⁸¹` send `H_sel` to the initial mask sum `512 Σ_i (h_i(0) + h_i(1))` and all 280 coefficients of the ten masked degree-27 round polynomials at any fixed `α ∈ F¹⁰`, and let `T_mask: F²⁸⁰ → F` send `H_sel` to `D(α) = Σ_{i=0}⁹ h_i(α_i)`. Then for every `α ∈ F¹⁰` (with no degenerate locus), `rank_F(R) = 271`, `dim_F ker(R) = 9`, `rank_F(T_mask) = 1`, `rank_F([R; T_mask]) = 271`, and `dim_F R(ker T_mask) = 270`.

*Proof.* Each non-constant coefficient `d_{i,j}` (0 ≤ i ≤ 9, 1 ≤ j ≤ 27, 270 variables in total) enters round polynomial i at degree j scaled by 2^{9−i} ≢ 0 (mod p) and enters no higher-degree term of round i and no earlier round, giving triangular rank 270. Modulo those 270 coordinates, every entry of `R` depends solely on the single constant sum `U = Σ_{i=0}⁹ d_{i,0}`, so `rank_F(R) = 271` and `ker(R) = { d : d_{i,j} = 0 (j ≥ 1), Σ_i d_{i,0} = 0 }` has dimension 9. Every element of `ker(R)` satisfies `D(α) = Σ_i d_{i,0} = 0`, so `T_mask` lies in the row space of `R` (indeed `D(α) = r_9(α_9)`) and has rank 1 because `d_{0,0}` has coefficient 1. Hence `rank_F([R; T_mask]) = 271`, and by rank-nullity `dim_F R(ker T_mask) = 271 − 1 = 270`, matching the full F-dimension of arbitrary degree-27 F round-message differences compatible with the ten sumcheck recurrences and fixed `M(α)`. ∎

**Opening-map rank criteria in F (proved conditional on the prover guard).** For fixed challenges `(α, z_0, z_1, γ, κ, α_0, α_1, queries)`, let `O_D: F¹⁰²⁴ → F²²¹` concatenate all opening observations of `D` conservatively before γ-batching: the 7 raw opening functionals (kinds 0..6, with kind 4 equal to `T_mask`), the 64 twice-folded coefficients, 68 original query channels, 68 folded query channels and 14 opening-polynomial coefficients. Because `w_4` vanishes on `S`, `rank_F(O_{D, S ∪ H_sel}) ≥ rank_F(O_{D, S}) + 1` always. The sufficient fixed-challenge rank criterion for `D` is

    rank_F(O_{D, S ∪ H_sel}) = rank_F(O_{D, S}) + 1.

When this equality holds, the masking freedom count is `280 − 1 = 279` F-dimensions, the conditioned round-message image has full dimension `279 − 9 = 270`, and the 744 spare F-columns absorb the 220 remaining F-rows (with two spare F-entries per 16-entry mask block absorbing only one twice-folded F-equation per block, twice the per-block margin of E). Separately, partitioning the single copy helper `H ∈ F¹⁰²⁴` into its 214 active rows `C_H` and 810 inactive spare rows `S_H`, the compensation criterion for `H` is `rank_F(O_{H, S_H ∪ C_H}) = rank_F(O_{H, S_H})`, where 810 spare F-columns absorb at most 221 F-rows. As in [REPAIR.md](REPAIR.md), a complete privacy theorem still requires proving a uniform rank-drop probability bound across query sets, witness-independent retry simulation and joint trace/padding/commitment hiding.

### Out-of-domain circle sampler in F and sharpened two-point bound (proved)

Because p = 2³¹ − 1 ≡ 3 (mod 4), −1 is a quadratic non-residue in M, so X² + 1 is irreducible over M. Since the extension degree [F : M] = 5 is odd, X² + 1 remains irreducible over F; equivalently, `1 + t² ≠ 0` for every `t ∈ F` and no singular poles ±i exist in F. The rational circle parameterisation `φ(t) = ((1 − t²)/(1 + t²), 2t/(1 + t²))` is therefore defined on all of F, is injective on all of F (with inverse `t = y/(x + 1)` since `x + 1 = 2/(1 + t²) ≠ 0`), and maps `F \ M` bijectively onto `C(F) \ C(M)`, avoiding the entire M31 evaluation circle.

Using the deterministic counter loop of [fix_ood.py](fix_ood.py) (`counter = 0, …, 15`, hashing `(absorbed, [1, counter])`, reducing modulo p⁵, accepting the first `t` with `(t_1 | t_2 | t_3 | t_4) ≠ 0`, advancing `state = H(absorbed || [2, counter])`, rejecting on 16-attempt exhaustion and rejecting if `z_0 = z_1`), exact rational arithmetic in [security128.py](security128.py) (`--field p5`) gives:

1. **Single-attempt M-subfield rejection probability (proved):** dividing 2²⁵⁶ by p⁵ gives `p_rej = 2⁻¹²⁴·⁰⁰⁰⁰⁰⁰` (exact numerator and denominator in [tower-security-p5.csv](quint-evidence/tower-security-p5.csv)).
2. **16-attempt exhaustion probability (proved):** `p_rej¹⁶ = 2⁻¹⁹⁸⁴·⁰⁰⁰⁰⁰⁰` for one draw and `2 · p_rej¹⁶ = 2⁻¹⁹⁸³·⁰⁰⁰⁰⁰⁰` across two draws.
3. **Conditional atom on `F \ M` (proved):** `a_{5,ood} = a_5 / (1 − p_rej) = 2⁻¹⁵⁵·⁰⁰⁰⁰⁰⁰`, which also bounds `z_0 = z_1` rejection.
4. **Sharpened exact degree-1,024 two-point OOD bound (proved conditionally on list binding):** in [TOWER.md](TOWER.md), the quintic OOD union screen fell to 127.760 bits only because it reused the loose numerator degree `2 · 1023 = 2,046`. Every function `P(x, y)` in the 1,024-dimensional Circle STARK basis is a linear combination of products `y^{b_0} x^{b_1} π(x)^{b_2} … π⁸(x)^{b_9}` with `b_k ∈ {0, 1}` and `π(x) = 2x² − 1`. Substituting `(x, y) = φ(t)` gives denominator `(1 + t²)^1` for `y`, `(1 + t²)^1` for `x`, and `(1 + t²)^{2^{k−1}}` for `π^{k−1}(x)` (k = 2, …, 9). Summing the denominator exponents gives `1 + 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 + 256 = 512`. Multiplying `P(φ(t))` by `(1 + t²)⁵¹²` clears every denominator and produces a polynomial `N_P(t) ∈ F[t]` of degree at most `2 · 512 = 1,024` (with `N_P ≡ 0` if and only if `P ≡ 0` on the circle, because the 1,024 basis functions are linearly independent on `C(M)`). Hence any nonzero difference between two 1,024-dimensional codewords vanishes at at most 1,024 parameters `t ∈ F`, improving the two-draw union screen `2 · C · 1024 · L_0 · a_{5,ood}` (under the exact same pre-OOD L_0 = 1,336 list-binding hypothesis) by `log₂(2046/1024) = 0.9986` bits:
   - `C = 28` columns (native quintic, width-16): **128.809 bits**
   - `C = 29` columns (OPENING2 column count): **128.758 bits**
   - `C = 36` columns (native quintic, width-24): **128.446 bits**
   - `C = 37` columns (width-24, 29 + 8): **128.407 bits**
   All four exceed 128 bits without requiring a third OOD draw. Moreover, for simultaneous collision of any two distinct candidates `f ≠ g ∈ L_j` at both independent draws `(z_0, z_1)`, the pairwise bound `C · C(L_0, 2) · (1024 · a_{5,ood})²` gives **265.064 bits** at `C = 36`. If a protocol reduction nevertheless adds a third OOD draw in F, the measured SBF delta in `PointWeights` is **+7,341 CU** (`66,939 → 74,280 CU`), plus approximately 5,700 to 7,300 CU for endpoint batching (`C` multiplications in F), roughly 1,500 CU for one SHA-256 draw and `20 C` extra proof bytes (560 bytes at 28 columns, 720 bytes at 36 columns).

### All field-dependent terms in F (`security128.py --field p5`)

Exact rational outputs are stored in [tower-security-p5.csv](quint-evidence/tower-security-p5.csv). Running `security128.py` without `--field` reproduced all four original files in `security128-output.sha256` byte for byte.

| Term (`--field p5`, exact rational) | Status | Single-draw bits |
|---|---|---:|
| Ten sumcheck round tests (full F, degree 27) | Proved local (fixed polynomials) | 146.923 |
| Payment `θ` (single F pass, width-16 deg 28 / width-24 deg 30) | Proved local (fixed polynomial) | 150.193 / 150.093 |
| Copy `λ` / `χ` (single F draw, legacy R1 candidate charges 217,600 / 54,400) | Conditional on legacy charges | 137.269 / 139.269 |
| Zerocheck `z` / `μ` / `η` in F | Proved local | 151.678 / 154.000 / 155.000 |
| OOD two-draw union screen (exact deg 1,024, 28 / 36 cols) | Conditional on pre-OOD L_0 = 1,336 list | 128.809 / 128.446 |
| OOD two-draw union screen (conservative deg 2,046, 29 cols) | Conditional (superseded degree bound) | 127.760 |
| OOD two-point pairwise candidate separation (36 cols) | Conditional on pre-OOD L_0 = 1,336 list | 265.064 |
| OOD M-subfield rejection / 16-try exhaustion (two draws) | Proved local | 124.000 / 1,983.000 |
| Opening `γ` (28 / 36 cols), `κ` (deg 6), two folds (deg 6) | Proved local | 150.245 / 149.871, 152.415, 151.415 |
| Residual batching `ρ` (full F, degree 16) | Proved local | 151.000 |
| Final claim batching / six quadratic final rounds | Proved local | 155.000 / 151.415 |
| Two-support query term (17 distinct queries, N = 2²⁴) | Conditional on list binding | 132.665 |
| Illustrative 160-trial decoder bank | Conditional on V2 extractor | 134.697 |

## 4. Single-transaction totals and verdict

Full-transaction bracketing of the 847,624-CU remainder and opening/Merkle block from OPENING2, together with SBF v3 prototypes of every remaining F-dependent section, Itoh–Tsujii F out-of-domain inversions and non-Poseidon width-24 widening deltas, is documented in [REMAINDER.md](REMAINDER.md). The table below replaces the earlier fixed-847,624-CU table with the directly measured component breakdown for the fee-37 SPL withdrawal after proof staging. Every column applies the measured field-independent protocol-preserving savings from `rest_opt1_adapter.py` (−13,147 CU), lazy `Transcript::queries` from `rest_opt2_transcript.py` (−1,390 CU) and zero-copy multi-slice `sol_sha256` in `oct_parents` from `rest_opt3_merkle.py` (−4,685 CU), totalling −19,222 CU of field-independent savings. The E column also reflects `rest_opt4_batch.py` (−4,240 CU) and `rest_opt5_final.py` (−11,078 CU), reconciling with the integrated 1,676,450-CU E build once the remaining −1,112 CU of `rest_opt2_transcript.py` and the +130-CU profile offset are included.

| Component (fee-37 SPL withdrawal after proof staging) | Eight-limb E (width-16, after opt1..5), CU | Quintic F (width-16, 28 cols), CU | Quintic F (width-24, 36 cols, d=10), CU | Quintic F (w24 + 4 aux, 40 cols, d=10), CU | Measurement status |
|---|---:|---:|---:|---:|---|
| Pool pre-CPI, post-CPI and SPL settlement | 72,707 | 72,707 | 72,707 | 72,707 | Measured (full-tx E profile) |
| Adapter, auth, `public_bytes`, `emit_result` (after opt1) | 30,037 | 30,037 | 30,037 | 30,037 | Measured (full-tx E profile minus opt1 −13,147) |
| Transcript rows 0..24, opening tx (after opt2a), geometry, λ | 47,212 | 47,212 | 47,212 | 47,212 | Measured (full-tx E profile minus opt2a −1,390) |
| Canonical limb word scan | 12,062 | 9,382 | 11,110 | 11,928 | Measured (E full-tx; F 28c/36c Mode 5; 40c scaled +818 est.) |
| Merkle authentication and leaf hashing (after opt3) | 119,227 | 118,547 | 119,635 | 120,179 | Measured (E full-tx minus opt3 −4,685; leaf deltas Mode 5) |
| Seven terminal and Horner sections (width-16 base) | 864,494 | 417,326 | 417,326 | 417,326 | Measured (OPENING2 E full-tx; QUINTIC F SBF v3) |
| Width-24 Poseidon2 terminal delta (`R_F = 8, R_P = 22`) | — | 0 | 27,048 | 27,048 | Measured (QUINTIC SBF v3 Mode 3/4) |
| Width-24 non-Poseidon terminal deltas (copy +1,859, pay +10,163, comb +1,393) | — | 0 | 13,415 | 13,415 | Measured (REMAINDER SBF v3 Mode 3/4) |
| Terminal finish, entry setup and mask check | 16,786 | 9,090 | 9,090 | 9,090 | Measured (E full-tx; QUINTIC `terminal_finish_f` 6,011 + E setup/mask) |
| Two-draw OOD sampler (incl. Itoh–Tsujii F inversions) | 6,681 | 6,707 | 7,109 | 7,309 | Measured (E full-tx; F 28c/36c Mode 0; 40c +200 est.) |
| Row 25 decode, γ powers, claim batching and Horner (incl. F OOD) | 101,333 | 45,474 | 58,202 | 64,567 | Measured (E after opt4 −4,240; F 28c/36c Mode 1; 40c +6,365 est.) |
| Opening batching and query folds (`wide_batch`..`line_sums`) | 275,158 | 224,329 | 266,308 | 287,090 | Measured (E full-tx; F 28c/36c/40c Mode 2) |
| Two relation rounds and final sumcheck (excl. `PointWeights`) | 131,735 | 57,994 | 57,994 | 57,994 | Measured (E after opt5 −11,078; F Mode 1) |
| **Subtotal (measured components; 40c includes +7,383 scaled)** | **1,677,432** | **1,038,805** | **1,137,193** | **1,165,902** | **Component sum (integrated E opt1..5 = 1,676,450)** |
| Four-per-row partial-round wiring (30 rounds in 16-row blocks) | — | 0 | — | +2,000..+4,000 | Estimated (same 22 S-boxes, 4 extra linear links) |
| **Projected single-transaction total** | **1,676,450 (w16)** | **1,038,805** | **1,137,193** | **1,167,902..1,169,902** | **Integrated E; component-summed F** |
| **Headroom below 1,270,000-CU objective (and 1,299,999 strict)** | **−406,450 (−376,451)** | **+231,195 (+261,194)** | **+132,807 (+162,806)** | **+100,098..+102,098 (+130,097..+132,097)** | **Fits below 1,270,000 CU in F; fails in E** |

### Verdict

One single transaction now fits below 1,270,000 CU in native quintic F according to these component-summed SBF v3 measurements, with **132,807 CU** of headroom at 36 columns (**1,137,193 CU**) and roughly **100,000 CU** of headroom at 40 columns (**1,167,902 to 1,169,902 CU**) when four auxiliary partial-round witness columns keep the trace at 1,024 rows. Even without the 19,222 CU of field-independent savings from `rest_opt1`–`rest_opt3`, the 36-column total is 1,156,415 CU (113,585 CU below 1,270,000 CU) and the 40-column total is roughly 1,187,000 to 1,189,000 CU (roughly 81,000 CU below 1,270,000 CU). These totals conservatively retain the eight-limb E cost of sumcheck rows 15..24 hashing (which shrinks by roughly 3,360 bytes in F) and retain the E cost of terminal entry setup and mask checking. In contrast, the eight-limb E verifier remains at 1,676,450 CU even at width 16 before adding E-OOD (+25,323 CU) and width-24 widening (+155,000 to +207,000 CU), so eight-limb E cannot fit inside one transaction.

Verification and settlement stay in one transaction. Target not yet established: these quintic totals come from standalone SBF v3 component measurements combined with the full-transaction E profile rather than an integrated native-F verifier ELF, and proving >128-bit classical security without grinding still requires closing adaptive list binding, V2 copy candidate charges, an effective extractor and abort budget, shared-oracle adaptive transport, accepted-run source refinement, joint adaptive privacy simulation, and an assessment of SHA-256 tree collision resistance above 2¹²⁸.

## 5. Evidence and reproduction

Work was conducted on branch `v2-128-quint` over pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in the new Linux build-host sibling `/home/BUILD_USER/project-offloads/v2-smoke.Z4CgcQve/quint-20261213`, copied from the prepared tree `review-1797176133749` (kept intact) and patched with the OPENING2 overlays verified against `opening2-sources.sha256`. All builds and runs executed in release mode inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` at `-j3` with zero swap, leaving concurrent host jobs untouched. No Lean campaign, deployment, network transaction or key cleanup ran.

- Generator and parser scripts: [quint_bench.py](quint_bench.py), [quint_results.py](quint_results.py), extended [security128.py](security128.py).
- Retained evidence CSVs and logs in [quint-evidence/](quint-evidence/host-receipt.txt), authenticated by [quint.sha256](quint.sha256).
- Diagnostic SBF v3 ELF SHA-256: `ee1cd84b7d902dd8a2109e821e0fa8a65e5b3eaa55bee12a9ef8fa15a6460a58` (build wall time 23.41 s, peak RSS 518,992 KiB, 0 swaps, exit 0, 0 frame overflows in quintic/diagnostic functions).
- LiteSVM runner SHA-256: `33266014728f56bf34a6172130e8d0e6684fc19e020150befbabd33181298823` (build wall time 27.86 s, peak RSS 553,492 KiB, 0 swaps, exit 0; execution of all 18 mode/seed transactions took 0.03 s, peak RSS 25,448 KiB, 0 swaps, exit 0).
- Native differential test `quint_diff`: wall time 21.27 s, peak RSS 588,512 KiB, 0 swaps, exit 0, all seven test groups passed.

To reproduce on a disposable OPENING2 tree, run `python3 quint_bench.py .`, run the release `quint_diff` example on `aspis-statement` with the optimised terminal features, compile `programs/r1-cost-probe` with `cargo-build-sbf --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked`, compile `quint_runner` in `stage/proofs/emission/r1-cost-probe`, execute `quint_runner` on the resulting `.so`, then run `python3 quint_results.py` and `python3 security128.py --field p5 --out quint-evidence`. Verify all retained artifacts from `docs/v2-128/` with `shasum -a 256 -c quint.sha256`.
