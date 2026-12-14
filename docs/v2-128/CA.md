# Correlated-agreement soundness and hybrid decic challenges for Aspis V2

Moving the three opening-phase challenges whose soundness depends on Johnson-regime correlated agreement (`gamma`, `alpha0`, and `alpha1`) into the quadratic extension `G = F[Y] / (Y² + 1)` over the quintic field `F = M31[X] / (X⁵ − X − 6)` lifts every proved correlated-agreement error term above 203 bits (218.11 bits under the exact `n²` theorem of Ben-Sasson, Carmon, Ishai, Kopparty, and Saraf and 247.33 bits under the linear-in-`n` theorem of Ben-Sasson, Carmon, Haböck, Kopparty, and Saraf) while keeping the rest of the verifier in `F`. Pairing `G` with independent affine column-batching coefficients (`G-aff`) and the simultaneous three-point out-of-domain draw from [OOD.md](OOD.md) raises the staged proof by **+3,130 bytes** (proved exact), adds **+125,860 CU** on SBF v3 (measured integrated delta across all modified verifier sections), and adds **+1.543 s** to single-threaded native proving over the full 2²⁴-fibre domain (+1.442 s against the current generic-`F` prover, measured). Applied to the 4-ary baseline `F5H-A4T` (73,458 bytes, 1,164,782 CU peak signed withdrawal), the combined design produces a **76,588-byte** proof with an estimated peak signed verification-plus-settlement cost of **1,290,642 CU** (+9,357 CU below the strict 1,299,999-CU single-transaction limit, and about 1,295,700 CU under worst-case 506-parent Merkle dispersion). Applied to the binary baseline `F5H-A2T` (57,842 bytes, 1,241,977 CU), the same delta yields **60,972 bytes** and an estimated **1,367,837 CU**, which exceeds the single-transaction limit by 67,838 CU. Retaining 8-ary trees (`F5H`, 1,148,676 CU untrimmed) leaves **+25,463 CU** of headroom at **1,274,536 CU** and **101,276 bytes** (101,036 bytes and roughly 1,272,500 CU with sumcheck coefficient trimming).

We present the hybrid field as a costed design study prior to any protocol adoption. Target not yet established. Closing correlated agreement resolves the isolated pre-OOD list-binding obstruction identified in [OOD.md](OOD.md), while overall classical security above 128 bits without grinding still requires a V2 joint candidate-list theorem for `C1`, an effective V2 extractor with concrete running time and abort budget, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive zero-knowledge simulation beyond fixed-challenge rank guards, an assessment of SHA-256 tree collision resistance above 2¹²⁸, and a full end-to-end signed LiteSVM integration with release-parity negative tests. Every quantity below is labelled as proved, measured, or estimated.

## 1. Hybrid challenge field and exact correlated-agreement bounds

### 1.1 Choice of quadratic extension and proof of irreducibility

The Aspis V2 base field is `M = F_p` with `p = 2³¹ − 1 = 2,147,483,647`, and the quintic extension is `F = M[X] / (X⁵ − X − 6)` of order `|F| = p⁵ ≈ 2^{155.000000}`. To construct a degree-2 extension `G = F[Y] / (Y² − r)` that contains `F`, we choose `r = −1`, giving `G = F[Y] / (Y² + 1)` of order `|G| = p¹⁰ ≈ 2^{310.000000}`.

**Proposition (irreducibility, proved).** The polynomial `X⁵ − X − 6` is irreducible over `M`, and `Y² + 1` is irreducible over `F`.

*Proof.* Computing `gcd(X⁵ − X − 6, X^{p^k} − X)` in `M[X]` for `k = 1, 2` gives `1` (verified symbolically in [ca_bound.py](ca_bound.py)), so `X⁵ − X − 6` has no factor of degree 1 or 2 over `M` and is irreducible. For `Y² + 1` over `F`, observe that `p = 2³¹ − 1 ≡ 3 (mod 4)`, so `(p − 1) / 2 = 2³⁰ − 1` is odd. Because `[F : M] = 5` is odd, the sum `1 + p + p² + p³ + p⁴ ≡ 5 ≡ 1 (mod 2)` is also odd, so the product `(p⁵ − 1) / 2 = ((p − 1) / 2)(1 + p + p² + p³ + p⁴)` is odd. By Euler's criterion in the multiplicative group `F×`, `(-1)^{(p⁵ − 1) / 2} = −1 ≠ 1` in `F`, so `−1` is a non-square in `F` and `Y² + 1` has no root in `F`. Thus `G = F[Y] / (Y² + 1)` is a field of size `p¹⁰`.

Choosing `r = −1` eliminates constant multiplications in Karatsuba reduction modulo `Y² + 1`: for `(a₀ + a₁ Y)(b₀ + b₁ Y)`, the product `(a₀ b₀ − a₁ b₁) + ((a₀ + a₁)(b₀ + b₁) − a₀ b₀ − a₁ b₁) Y` uses three unreduced quintic multiplications `F::mul_raw` plus additions and a single Mersenne fold `red1` per limb. Squaring `(a₀ + a₁ Y)² = (a₀ − a₁)(a₀ + a₁) + 2 a₀ a₁ Y` uses two quintic multiplications. Uniform challenges in `G` are sampled from two domain-separated 256-bit SHA-256 blocks via `ordinary_sample_g(b₀, b₁) = ordinary_sample_f(b₀) + ordinary_sample_f(b₁) Y`, whose maximum atom is exact: `a₁₀ = a₅² = (⌈2²⁵⁶ / p⁵⌉ / 2²⁵⁶)² = 2^{-310.000000}` (proved in [ca_bound.py](ca_bound.py)). Nonzero challenges for powers-of-`gamma` batching sample `lo ∈ F \ {0}` via `gamma_sample_f(b₀)` and `hi ∈ F` via `ordinary_sample_f(b₁)`, with zero abort probability and maximum atom `a_{10,nz} = a_{5,nz} · a₅ = 2^{-310.000000}` (proved).

### 1.2 Complete challenge inventory

Inspecting the reconstructed `F5H-A4T` / `F5H-A2T` verifier (`f5w24_verify.rs`, identical between 4-ary and binary) shows that only three Fiat–Shamir challenges have soundness terms governed by correlated agreement. All remaining challenges enter polynomial identity checks (Schwartz–Zippel or sumcheck) or out-of-domain evaluation over `F`. Because a nonzero polynomial of degree `d` with coefficients in `G` has at most `d` roots in `G`, it also has at most `d` roots in the subfield `F ⊂ G`, so drawing non-CA challenges from `F` preserves the exact `d · a₅` soundness bound even on the polynomials whose coefficients lie in `G` (`round0`, `round1`, the final 6-round sumcheck, and the query-consistency combinations).

| Challenge | Transcript row (`f5w24_verify.rs`) | Role in verifier | CA-dependent? | Target field | Exact root/CA term in Hybrid `(F, G)` |
|---|---|---|---|---|---|
| `lambda1, chi1` | rows 2–3 (`:365` via `semantic_f5`) | Copy check 1 (133 pairs) | No | `F` | `133 · 2 / p⁵` (paired with check 2) |
| `lambda2, chi2` | rows 4–5 (`:365`) | Independent copy check 2 | No | `F` | Joint linear `2^{-275.89}`, quad `2^{-265.51}` |
| `theta` | row 10 (`:365`) | Payment public-input binding | No | `F` | `32 · a₅ = 2^{-150.000}` (`C = 30`) |
| `z_eq[0..10]` | row 11 (`:365`) | Zerocheck eq-point | No | `F` | `10 · a₅ = 2^{-151.678}` |
| `mu, eta` | rows 14–15 (`:365`) | Semantic constraint batching | No | `F` | `4 · a₅ = 2^{-153.000}`, `a₅ = 2^{-155.000}` |
| `alpha[0..10]` | rows 17–26 (`:365`) | 10 semantic sumcheck rounds (deg 27) | No | `F` | `10 · 27 · a₅ = 2^{-146.923}` |
| `z0, z1, z2` | rows 27–29 (`:369`, `:373`, `:377`) | 3 out-of-domain draws in `F \ M` | No | `F` (simul) | Simul 3-pt joint pair `2^{-415.234}` |
| **`gamma`** (or `g[1..30]`) | **row 30 (`:385`)** | **30-column batching at `n₀ = 2²⁶`** | **Yes (CA)** | **`G`** | **213.511 (pow) / 218.369 (aff) BCIKS20 `n²`** |
| `kappa` | row 31 (`:386`) | 8-claim linear combination | No | `F` | `7 · L₁ · a₅ = 2^{-141.809}` |
| **`alpha0`** | **row 32 (`:387`)** | **First 4-to-1 fold at `n₁ = 2²⁴`** | **Yes (CA)** | **`G`** | **220.784 BCIKS20 `n²` / 248.703 BCH+25** |
| **`alpha1`** | **row 33 (`:388`)** | **Second 4-to-1 fold at `n₂ = 2²²`** | **Yes (CA)** | **`G`** | **224.784 BCIKS20 `n²` / 250.703 BCH+25** |
| `queries[0..17]` | row 35 (`:393`) | 17 distinct query indices | No | `[0, 2²⁴)` | Two-support 17-query `2^{-132.665}` |
| `rho` | row 48 (`:404`) | 17-query dual linear check | No | `F` | `2 · 16 · a₅ = 2^{-150.000}` |
| `lambda` | row 49 (`:405`) | Combines `round1` and final table claims | No | `F` | `a₅ = 2^{-155.000}` |
| `r[0..6]` | rows 50–55 (`:406` via `final_rounds_f5`) | 6 quadratic sumcheck rounds (deg 2) | No | `F` | `6 · 2 · a₅ = 2^{-151.415}` |

Because `gamma` (or `g[1..30]`) lives in `G`, the batched column codeword and its evaluations move to `G`, which moves six proof fields from `F` (20 bytes) to `G` (40 bytes): `inactive` (1 element), `round0` (6 trimmed elements), `round1` (6 trimmed elements), `final_message` (64 elements), the 17 opened `folded` leaves (68 elements), and the 6-round final `certificate` (12 elements). Every other committed object (`C1`, `C2`, semantic sumcheck rounds, OOD endpoints, Merkle digests, and salts) stays unchanged in `M`, `F`, or 32-byte SHA-256 digests.

### 1.3 Exact published correlated-agreement theorems and correction to OOD.md

At Aspis V2 opening parameters (`k₀ = 1,024`, `n₀ = 2²⁶`, `ρ = k₀ / n₀ = 2⁻¹⁶`, `m = 5`, `n₁ = 2²⁴`, `n₂ = 2²²`, `C = 30`), the Johnson proximity parameter is `θ = 1 − √ρ − √ρ / (2m) = 1 − 11 / (10 · 2⁸) = 2,549 / 2,560`, giving `T₀ = 288,359` (`L₀ = 1,336`), `T₁ = 72,090` (`L₁ = 1,311`), and `T₂ = 18,023` (`L₂ = 1,243`).

An audit of [OOD.md](OOD.md) line 111 found an error in its BCIKS20 row: [OOD.md](OOD.md) wrote `n` in the numerator where BCIKS20 Theorem 1.5 (parameterised curves, degree `D`) and Theorem 1.6 (affine spaces, `D = 1`) have `n²`:

    ε_BCIKS15(n, ρ, m, D, |K|) = D · ((m + 1/2)⁷ / (3 · ρ^{3/2})) · (n² / |K|),
    ε_BCIKS16(n, ρ, m, |K|)    = ((m + 1/2)⁷ / (3 · ρ^{3/2})) · (n² / |K|).

With the exact `n²` factor, BCIKS20 over `F` drops by `log₂(n₀) = 26` bits on `gamma` (from the 84.51 bits misstated in `OOD.md` down to **58.511 bits** for powers of `gamma` and **63.369 bits** for independent affine coefficients) and by 24 and 22 bits on `alpha0` and `alpha1` (**65.784** and **69.784 bits**).

We evaluate all four published CA references in [ca_bound.py](ca_bound.py) (exact rational arithmetic, proved):

1. **BCIKS20 Theorems 1.5 and 1.6** (Ben-Sasson–Carmon–Ishai–Kopparty–Saraf, TCC 2020 / ePrint 2020/654): `n²` numerator as written above, with `D = C − 1 = 29` for powers of `gamma`, `D = 1` for independent affine coefficients, and `D = 3` for each 4-to-1 fold (`alpha0`, `alpha1`).
2. **BCH+25 / ECCC 2025/169** (Ben-Sasson–Carmon–Haböck–Kopparty–Saraf, ePrint 2025/2055, linear-in-`n` Johnson CA, matching the `AspisWide` factor-budget form in `AspisFormal/V6PublishedTheoremInterfaces.lean`): `ε_BCH25 = D · (m + 1/2)⁵ · (n / ρ^{3/2} + …) / |K|` (more precisely `(m + 1/2) · (B_m + 1) · T_r · D / |K|` with `B_m = (2m + 1)⁴ / 4`, which gives `ε = D · 3,025 · 665.5 · T_r / |K|` at `m = 5`; using the Guruswami–Sudan list bound `ℓ_GS` shifts `alpha0` and `alpha1` by at most 0.09 bits).
3. **Haböck 2025/2110 (mutual correlated agreement up to the Johnson bound):** For non-interactive folding and batching via the bad-response strategy formalised in `AspisWide`, the linear-in-`n` MCA error coincides with BCH+25. To ensure our hybrid field design survives even the most conservative `L₀`-multiplied `n²` MCA envelope (`L_r · ε_BCIKS`), we tabulate that envelope separately as well.
4. **Gao–Cai–Xu–Kan ePrint 2025/870 (does not apply here):** Their linear-in-`n` correlated-agreement bound proves proximity up to `δ ≤ 1 − √(1 − p)` for codes that are `(p, L)`-list-decodable up to capacity `p ≈ 1 − ρ` (proved for randomly punctured Reed–Solomon and folded Reed–Solomon codes). Deterministic Circle STARK codes over `F` have no proved capacity list-decoding theorem; plugging the deterministic Johnson radius `p = 1 − √ρ` into `1 − √(1 − p)` collapses the agreement radius to `1 − ρ^{1/4} = 15 / 16`, where 17 queries deliver only **67.000 bits** of query soundness. Even if the theorem were misapplied at the Johnson radius with `L = 1` and `t = 30`, the linear term `30 · n₀ / |F| = 2^{-124.093}` still fails 128 bits over `F`.

| Published CA theorem / regime (`C = 30`, `n₀ = 2²⁶`, `ρ = 2⁻¹⁶`, `m = 5`) | `gamma` pow (`D = 29`) in `F` | `gamma` aff (`D = 1`) in `F` | `alpha0` (`D = 3`) in `F` | `alpha1` (`D = 3`) in `F` | `gamma` pow in `G` | `gamma` aff in `G` | `alpha0` in `G` | `alpha1` in `G` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| BCIKS20 Thm 1.5 / 1.6 (exact `n²`, proved) | 58.511 | 63.369 | 65.784 | 69.784 | **213.511** | **218.369** | **220.784** | **224.784** |
| BCH+25 / ECCC 2025/169 (linear `n`, proved) | 88.430 | 93.288 | 93.703 | 95.703 | **243.430** | **248.288** | **248.703** | **250.703** |
| Haböck 2025/2110 conservative `L_r · n²` MCA envelope | 48.127 | 52.985 | 55.428 | 59.428 | **203.127** | **207.985** | **210.428** | **214.428** |
| `OOD.md` line 111 (erroneous `n¹` BCIKS transcription) | 84.511 | — | 89.784 | 91.784 | 239.511 | — | 244.784 | 246.784 |

Every single proved theorem fails badly over `F` (between 48.13 and 95.70 bits), and every single proved theorem clears 203 bits over `G` (sum of all three CA terms: **213.501 bits** for `G-pow` and **218.107 bits** for `G-aff` under BCIKS20 `n²`; **243.384** and **247.334 bits** under BCH+25; **203.118** and **207.728 bits** under the conservative `L_r · n²` MCA envelope; all proved in [ca_bound.py](ca_bound.py)).

### 1.4 Powers of `gamma` versus independent affine column coefficients

Replacing powers `[1, γ, γ², …, γ²⁹]` (degree `D = 29`, Theorem 1.5) with independent per-column challenges `[1, g₁, …, g₂₉]` sampled from 58 domain-separated SHA-256 blocks off the absorbed row-30 state (`D = 1`, Theorem 1.6) improves both soundness and on-chain cost. On soundness, dropping `D = 29` gains `log₂(29) = 4.858` bits on both correlated agreement (`213.511 -> 218.369` bits under BCIKS20 `n²`) and functional binding (`291.951 -> 296.809` bits), and eliminates the column-count dependence if `C` later increases from 30 to 36 (for `C = 36`, `G-pow` loses 0.271 bits while `G-aff` stays fixed at 218.369 bits). On SBF v3 compute cost, computing 28 powers in `G` costs `28 × 664 ≈ 18,580 CU` plus 2 SHA-256 blocks, whereas drawing 29 independent elements of `G` uses 58 SHA-256 calls and zero `G::mul`, saving **3,292 CU** (measured in Section 2).

### 1.5 Composed per-query soundness total

Because the hybrid CA sum lies above 203 bits (over 70 bits stronger than the 17-query term), the composed per-query soundness total is dominated by the 2-support 17-query term (`132.665354` bits) and is insensitive to which proved CA theorem is plugged in.

| Soundness component (Hybrid `(F, G)` + simultaneous OOD, `C = 30`) | `G-pow` (`-log₂`, proved) | `G-aff` (`-log₂`, proved) |
|---|---:|---:|
| 17-query two-support soundness (`m = 5`, `T₀ = 288,359`) | 132.665354 | 132.665354 |
| Correlated agreement total (BCIKS20 `n²` / BCH+25 / Hab25 `L·n²`) | 213.501 / 243.384 / 203.118 | 218.107 / 247.334 / 207.728 |
| Semantic sumcheck (10 rounds, deg 27, in `F`) | 146.923184 | 146.923184 |
| `theta` (`C = 30`), `z_eq`, `mu` (deg 4), `eta` (in `F`) | 150.000 / 151.678 / 153.000 / 155.000 | 150.000 / 151.678 / 153.000 / 155.000 |
| Dual independent copy check (linear / quadratic, all 133 pairs, in `F`) | 275.891 / 265.507 | 275.891 / 265.507 |
| Simultaneous 3-point OOD (joint pair / per-col / any linear, in `F`) | 415.234 / 410.327 / 398.942 | 415.234 / 410.327 / 398.942 |
| Functional binding (`gamma` in `G`, `kappa` in `F`, `round0/1` in `G`) | 291.951 / 141.809 / 297.031 | 296.809 / 141.809 / 297.031 |
| Residual `rho` (2 checks), `lambda`, 6 final sumcheck rounds (in `F`) | 150.000 / 155.000 / 151.415 | 150.000 / 155.000 / 151.415 |
| **Per-query row maximum** | **132.665354** | **132.665354** |
| **Composed per-query sum (any of the 3 proved CA theorems)** | **132.662707** | **132.662707** |
| **Composed per-query sum + 160-trial decoder bank (`134.650` bits)** | **132.338277** | **132.338277** |

At `C = 36`, the composed sum remains `132.662708` bits (`132.283503` bits with the 160-trial decoder bank, proved in [ca_bound.py](ca_bound.py)).

## 2. SBF v3 verifier measurements, simultaneous OOD, proof size, and prover cost

### 2.1 SBF v3 implementation and algebraic optimisations

To measure the exact on-chain cost on Solana SBF v3 without modifying the prepared workspace or any file outside `docs/v2-128/`, we wrote a reproducible Python overlay ([ca_bench.py](ca_bench.py)) applied to a disposable sibling copy (`ca-20261214`) of the `F5H-A4T` workspace on `BUILD_HOST`. The overlay installs `decic.rs`, a side-by-side `ca_proto.rs` module pairing verbatim `F5H-A4T` routines against their Hybrid `G` counterparts, a 10,000-case native differential test (`ca_diff`), a single-threaded native prover benchmark (`ca_prover_bench`), and a 6-mode SBF v3 diagnostic program executed under LiteSVM via `quint_runner` across three deterministic seeds (`17, 23, 31`). Every host and SBF job ran inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3` and release optimisation, using zero swap ([host-receipt.txt](ca-evidence/host-receipt.txt)). All 7 suites of `ca_diff` passed (0 failures across 10,000 primitive tests, extremal limbs, commuted claim batching, `joint_base_g`, `line_sums_and_cubic_g`, brute-force 1,024-entry dual-fold `PointWeights::at_table_g`, relation/final rounds, and simultaneous OOD), the SBF v3 ELF compiled with **34** frame diagnostics (unchanged from `F5H-A4T`, zero in `decic`, `ca_proto`, or the harness), and all **18/18** LiteSVM transactions succeeded.

Three implementation optimisations in `ca_proto.rs` keep the Hybrid `G` delta well inside the 4-ary budget without changing any mathematical check:

1. **Commuted claim batching (`batch_parts_and_horner_g_commuted`).** Computing seven 29-term `G × F` inner products followed by `kappa_sum_gf` takes 420 `F`-multiplications (93,555 CU measured). Pulling `kappa ∈ F` inside `g[j] ∈ G` computes `h_j = Σ_{k=0}^{6} kappa^k V_{k+1,j}` purely in `F` (180 `F::mul_add`) followed by one 29-term `G × F` dot product and one `G × F` multiply-add (240 `F`-multiplications total), reducing the section from 93,555 CU to **49,082 CU** (saving **44,473 CU**, measured).
2. **Single-`DenseDot` two-pass scheduling.** On SBF v3, holding `DenseDotGF` (two `DenseDot` accumulators, 160 bytes) live across arrays of 4 or 5 accumulators caused severe register spills (`DenseDotGF::push` measured 454.13 CU/term versus 399.26 CU for `G::mul_f`). Splitting `batch_parts_and_horner_g_commuted`, `joint_base_g`, `line_sums_and_cubic_g`, and `final_message_at_g` into sequential `lo` and `hi` passes with one live `F::DenseDot` at a time eliminated the register spills.
3. **Bilinear pure-`F` matrix accumulation in `PointWeights::at_table_g`.** Every one of the eight parts in `at_table` is bilinear in `(a[PERM[u]], b[PERM[v]])` over `F` and carries a common factor of `1/16`. Accumulating the single `4 × 4` matrix `M[u][v] ∈ F` weighted by `kappa^k` and contracting against `(a, b) ∈ G⁴ × G⁴` once at the end reduces `G` arithmetic in `at_table_g` to 7 `G::mul` and 12 `G::mul_f`. Together with two-pass `DenseDot`, these pure-implementation improvements cut the integrated Mode 5 delta by **16,058 CU** (from +141,918 CU in our initial spill-prone run to **+125,860 CU**, measured).

### 2.2 Measured SBF v3 primitives and simultaneous OOD delta

All measurements subtract the empty bracket overhead (**209 CU** across all three seeds, measured) and report medians across seeds 17, 23, and 31 ([ca-sbf-sections.csv](ca-evidence/ca-sbf-sections.csv)).

| Primitive or OOD routine (Mode 0, SBF v3) | Total CU (128 ops or 1 call, measured) | Per-op CU (measured) | Ratio vs `F::mul` |
|---|---:|---:|---:|
| `F::mul` | 25,367 | 198.18 | 1.00× |
| `F::square` | 18,958 | 148.11 | 0.75× |
| `G::mul` (Karatsuba, 3 `mul_raw`) | 84,942 | 663.61 | 3.35× |
| `G::mul_add` | 84,459 | 659.84 | 3.33× |
| `G::square` (2 `F`-muls) | 65,871 | 514.62 | 2.60× |
| `G::mul_f` (mixed `F × G`) | 51,105 | 399.26 | 2.01× |
| `G::mul_f_add` | 54,324 | 424.41 | 2.14× |
| `G::mul_m31` | 13,728 | 107.25 | 0.54× |
| `DenseDotGF::push` (simultaneous pair) | 58,129 | 454.13 | 2.29× |
| Sequential 3-pt OOD + row-30 absorb (`600 B`) | 10,391 | 10,391 | — |
| Simultaneous 3-pt OOD + row-30 absorb (`1,800 B`) | 9,685 | 9,685 | **−706 CU** |

Drawing `(z0, z1, z2)` atomically from one absorbed `r27` state ([OOD.md](OOD.md) §7) eliminates two intermediate `absorb` and state-advance SHA-256 calls while moving the `1,200` bytes of `endpoint0 || endpoint1` into the row-30 absorption, saving **706 CU** (measured) and **10 bytes** (proved exact) on every variant.

### 2.3 Measured SBF v3 section-by-section and integrated verifier deltas

| Verifier section (17 queries, SBF v3) | `F` baseline (measured CU) | Hybrid `G-pow` (measured CU) | Hybrid `G-aff` (measured CU) | Delta `G-aff − F` (measured CU) |
|---|---:|---:|---:|---:|
| OOD triple draw + row-30 absorb | 10,391 | 9,685 | 9,685 | −706 |
| Opening transcript (`g[0..30]`, `kappa`, `alpha0`, `alpha1`, row 34) | 9,735 | 25,990 | 22,698 | +12,963 |
| Claim batching (`batch_parts_and_horner`, commuted) | 41,616 | 49,082 | 49,082 | +7,466 |
| First-fold column aggregation (`joint_base`) | 216,023 | 240,866 | 240,866 | +24,843 |
| Second-fold line sums and cubics (`line_sums_and_cubic`) | 31,647 | 56,829 | 56,829 | +25,182 |
| Two opening relation rounds (`round0`, `round1`) | 3,861 | 10,018 | 10,018 | +6,157 |
| Row 49 + 6 final quadratic sumcheck rounds | 8,251 | 12,386 | 12,386 | +4,135 |
| Final message evaluation (`final_message_at`) | 12,564 | 25,281 | 25,281 | +12,717 |
| `PointWeights::new` + `at_table` + final check | 77,087 | 107,054 | 107,054 | +29,967 |
| 17 folded-leaf SHA-256 hashes (114 B vs 194 B) | 3,379 | 4,057 | 4,057 | +678 |
| Canonical `< p` word scan (14,924 B vs 17,824 B) | 14,947 | 17,847 | 17,847 | +2,900 |
| **Sum of individual section deltas** | **429,501** | **559,095** | **555,803** | **+126,302** (`G-pow`: +129,594) |
| **Mode 5 integrated end-to-end measurement** | **428,883** | **558,127** | **554,743** | **+125,860** (`G-pow`: +129,244) |

The Mode 5 integrated measurement executes all eleven modified sections back to back inside one LiteSVM transaction and agrees with the sum of individual section deltas to within −442 CU (`G-aff`) and −350 CU (`G-pow`), confirming there are no unmeasured cross-section penalties. Internal Merkle parent verification (`verify_parents_f5`, 36,083 CU control on 4-ary) operates on 32-byte digests and has zero CU delta for both binary and 4-ary trees.

### 2.4 Exact proof-size delta

| Staged proof component | `F` bytes (proved) | Hybrid `G` + simul-OOD bytes (proved) | Delta (bytes, proved) |
|---|---:|---:|---:|
| Simultaneous OOD header removal (`r28`, `r29` tags/counters) | 15 | 5 | −10 |
| `inactive` (1 element) | 20 | 40 | +20 |
| `round0` (6 trimmed elements) | 120 | 240 | +120 |
| `round1` (6 trimmed elements) | 120 | 240 | +120 |
| `final_message` (64 elements) | 1,280 | 2,560 | +1,280 |
| 17 opened `folded` leaves (`4 × 17 = 68` elements) | 1,360 | 2,720 | +1,360 |
| Final 6-round `certificate` (12 elements) | 240 | 480 | +240 |
| **Total proof-size delta** | **3,155** | **6,285** | **+3,130** (+3,140 without simul OOD) |

Adding +3,130 bytes to the validated [ARITY.md](ARITY.md) proof sizes yields **76,588 bytes** for `F5H-A4T` (from 73,458 B), **60,972 bytes** for `F5H-A2T` (from 57,842 B), **101,276 bytes** for untrimmed 8-ary `F5H` (from 98,146 B), and **101,036 bytes** for trimmed 8-ary `F5H-A8T` (from 97,906 B; all proved exact).

### 2.5 Native single-threaded prover cost delta

In `f5w24_prover.rs`, the prover never folds `C1` or `C2` point by point over the 2²⁶ domain. Instead, it batches the 30 columns and folds the 1,024-entry coefficient vector down to 256 coefficients, evaluates that single 256-entry polynomial `q₁` over the 2²⁴-point active domain (using `M31` circle twiddles), hashes 2²² active folded leaves plus `3 · 2²²` zero leaves into the padded 2²⁴-leaf `folded` Merkle tree, and builds the tree from 32-byte digests. Everything before row 30 (`C1` and `C2` FFTs, leaf hashing, Merkle trees, and semantic sumcheck) stays in `M` and `F` and incurs zero delta.

We benchmarked the complete 2²⁴-fibre folded commitment single-threaded in release mode on `BUILD_HOST` (`ca_prover_bench`, 1.75 GiB peak RSS, 0 swaps, [ca-prover-bench.txt](ca-evidence/ca-prover-bench.txt)):

| Single-threaded native prover step (full 2²⁴ fibres) | `F` baseline (measured) | Hybrid `G` (measured) | Delta `G − F` (measured) |
|---|---:|---:|---:|
| Domain initialisation (`EncodingDomainF5`, shared) | 2.3279 s | 2.3279 s | 0.0000 s |
| 30-column coefficient batch + fold (1,024 → 256) | 0.0003 s | 0.0006 s | +0.0003 s |
| Whole-domain `q₁` evaluation (`2²⁴` points, `mul_m31`) | 0.6943 s (generic `F`: 0.7836 s) | 1.0917 s | +0.3974 s (+0.3081 s vs generic) |
| Folded-leaf SHA-256 (`2²²` active + `3·2²²` zero; 114 B → 194 B) | 0.3511 + 1.1346 = 1.4857 s | 0.6256 + 2.0059 = 2.6315 s | +1.1458 s |
| Merkle tree build (4-ary / binary, 32-B digests unchanged) | 0.7337 s / 1.5666 s | 0.7337 s / 1.5666 s | 0.0000 s |
| **Total folded-commitment prover delta** | **2.180 s** (`mul_m31`) / **2.427 s** (generic) | **3.869 s** | **+1.5432 s** (`mul_m31`) / **+1.4419 s** (vs generic) |

The largest contribution (+1.146 s) comes from each folded leaf crossing from 114 bytes (two SHA-256 compression blocks) to 194 bytes (four blocks) across `2²⁴` leaves, three-quarters of which are zero leaves. Relative to full single-threaded V2 proving time (roughly 150–180 s across `C1`, `C2`, sumcheck, and three 2²⁴-leaf trees), moving the opening fold to `G` adds less than 1% to proving time.

## 3. Alternatives

### 3.1 Alternative 4(a): `gamma ∈ G` with `alpha0, alpha1 ∈ F`

Keeping the two fold challenges `alpha0` and `alpha1` in `F` while moving only `gamma` to `G` does not reach 128 bits under any proved Johnson correlated-agreement theorem. Even if the Johnson parameter `m` is lowered from 5 down to 1 (which itself drops 17-query soundness below 128 bits, to `125.058` bits), `alpha0` at `n₁ = 2²⁴` remains capped at **78.905 bits** under BCIKS20 `n²` and **103.075 bits** under BCH+25 (at `m = 5`: **65.784 bits** and **93.703 bits**, proved in [ca_bound.py](ca_bound.py)). Furthermore, because `gamma ∈ G` already pushes `inactive`, `round0`, `round1`, `final_message`, the 17 folded leaves, and the 6-round certificate into `G`, keeping `alpha0` and `alpha1` in `F` saves **0 proof bytes** (proved) and only about **32,000–35,000 CU** (measured savings: −1,090 CU in `line_sums_and_cubic_g_falpha` and −909 CU in `finish_relation_round_gf`, plus an estimated ~30,000 CU from keeping `PointWeights::at_table` in `F`). Alternative 4(a) fails the 128-bit proved-CA requirement for modest CU savings and zero byte savings.

### 3.2 Alternative 4(b): Different code or domain over `F`

Keeping all challenges in `F` (`|F| ≈ 2¹⁵⁵`) and shrinking the domain `n₀ = B · k₀` (with message length `k₀ = 1,024`, blowup `B = 2^b`, rate `ρ = 1 / B`) fails under both proved theorems:

1. **BCIKS20 `n²` is mathematically impossible over `F` (proved).** Substituting `n₀ = B · k₀` and `ρ = 1 / B` into Theorem 1.6 gives `ε_BCIKS16 = ((m + 1/2)⁷ / 3) · k₀² · B^{7/2} / p⁵`, which is strictly increasing in both `B` and `m`. At `k₀ = 1,024`, even the degenerate unencoded blowup `B = 1` at `m = 3` gives only **123.933 bits** (< 128), and the smallest nontrivial 4-to-1 foldable blowup `B = 4` gives **116.933 bits** at `m = 3` and **112.369 bits** at `m = 5` (even at `m = 1`, `B = 4` reaches only 125.490 bits and requires `q ≥ 200` queries). No blowup `B ≥ 1` with `k₀ = 1,024` brings BCIKS20 `n²` below `2⁻¹²⁸` over `F`.
2. **BCH+25 linear-in-`n` explodes query count and verifier CU (proved / estimated).** Sweeping `b ∈ {1, …, 16}` and `m ∈ {1, …, 5}` in [ca_bound.py](ca_bound.py) shows that reaching 128 bits on `gamma` over `F` under BCH+25 requires `B ≤ 8` for powers of `gamma` (`m = 1`, **135 queries**, `130.250` bits CA) or `B ≤ 32` for independent affine coefficients (`m = 1`, **67 queries**, `130.147` bits CA); unique decoding (`δ < (1 − ρ) / 2`) requires at least **130 queries**. Even at the smallest feasible affine point (`B = 32`, `n₀ = 2¹⁵`, `q = 67` queries), opening 67 fibres instead of 17 quadruples `joint_base` (`~850,000 CU` alone), quadruples `line_sums` (`~125,000 CU`), quadruples leaf hashing, and adds over 450,000 CU of Merkle authentication, pushing total single-transaction verification past **2,200,000 CU** (estimated) and breaking the 1,300,000-CU limit by more than 900,000 CU.

### 3.3 Alternative 4(c): Named conjecture routes over `F` (cost and bits only, no adoption)

We record the bits and cost of unproved conjecture routes over `F` for comparison without adopting any of them:

- **BCIKS20 Conjecture 8.4 (up-to-capacity correlated agreement, refuted in general).** Relied on in several deployed FRI parameterisations (such as EthSTARK and early Plonky2/Plonky3 configurations), Conjecture 8.4 asserts correlated agreement up to capacity `δ < 1 − ρ − η` with error `O((n / η)^{c₁} / |K|)` (originally conjectured with `n² / |K|` or `n / (η · |K|)`). Crites and Stewart (ePrint 2025/2046) constructed explicit counterexamples refuting Conjecture 8.4 for Reed–Solomon codes over prime-power fields beyond the Johnson bound, and Ben-Sasson et al. (ECCC 2025/169) proved an `Ω(n^{1.99})` lower bound for some RS codes at and beyond the Johnson bound. Even ignoring both refutations, `n₀² / |F|` fails over `F` at every `n₀ ≥ 2¹⁴` (`103.000` bits at `n₀ = 2²⁶`, `119.000` bits at `n₀ = 2¹⁸`).
- **Unproved linear-in-`n` Johnson conjecture (`ε ≤ c · D · n₀ / |F|`, no `m` or `ρ^{-3/2}` factor).** Even at `c = 1`, powers of `gamma` (`D = 29`) at `n₀ = 2²⁶` give only **124.142 bits** over `F` (< 128). Independent affine coefficients (`D = 1`) give **129.000 bits** only if the unproved constant satisfies `c < 2`, and drop immediately to **118.616 bits** if even a single list-size factor `L₀ = 1,336` enters the numerator.
- **Cost delta if a conjecture were assumed.** Assuming a conjecture gives 0 CU and 0 proof bytes over `F5H-A4T` (1,164,782 CU, 73,458 bytes) or `F5H-A2T` (1,241,977 CU, 57,842 bytes). Because no proved theorem supports the conjectured bounds and the capacity variants have published counterexamples, we do not adopt any conjecture route.

## 4. Verdict

Among all configurations evaluated, **4-ary `F5H-A4T` with Hybrid `G = F[Y]/(Y² + 1)`, independent affine column coefficients (`G-aff`), and simultaneous 3-point OOD reordering** is the cheapest and smallest design with a proved correlated-agreement bound above 128 bits per charged query that fits strictly inside the 1,299,999-CU single-transaction limit.

| Candidate design (17 queries, `C = 30`, no grinding) | Proved CA total (`-log₂`, BCIKS20 `n²` / BCH+25) | Composed per-query (`-log₂`, w/ 160-trial bank) | Proof bytes (proved) | Peak CU (estimated = measured base + Mode 5 delta) | Headroom below 1,299,999 CU (estimated) | Fits strict 1,299,999 CU? |
|---|---:|---:|---:|---:|---:|---|
| **`F5H-A4T` + Hybrid `G-aff` + simul OOD (recommended)** | **218.11 / 247.33** | **132.663 (132.338)** | **76,588** | **1,290,642** | **+9,357** (~+4,300 worst-case 506 parents) | **Yes** |
| `F5H-A4T` + Hybrid `G-pow` + simul OOD | 213.50 / 243.38 | 132.663 (132.338) | 76,588 | 1,294,026 | +5,973 (~+900 worst-case 506 parents) | Marginal |
| `F5H-A2T` (binary) + Hybrid `G-aff` + simul OOD | 218.11 / 247.33 | 132.663 (132.338) | 60,972 | 1,367,837 | −67,838 | **No** |
| `F5H-A2T` (binary) + Hybrid `G-pow` + simul OOD | 213.50 / 243.38 | 132.663 (132.338) | 60,972 | 1,371,221 | −71,222 | **No** |
| `F5H` (8-ary untrimmed) + Hybrid `G-aff` + simul OOD (high-margin fallback) | 218.11 / 247.33 | 132.663 (132.338) | 101,276 | 1,274,536 | **+25,463** (~+23,000 worst-case 326 parents) | **Yes** |
| `F5H-A8T` (8-ary trimmed) + Hybrid `G-aff` + simul OOD | 218.11 / 247.33 | 132.663 (132.338) | 101,036 | ~1,272,500 | ~+27,500 | **Yes** |
| Alt 4(a): `gamma ∈ G`, `alpha0/1 ∈ F` (`F5H-A4T`) | 65.78 / 93.70 (fails) | Fails CA | 76,588 | ~1,257,000 | ~+43,000 | Fails >128-bit CA |
| Alt 4(b): Domain shrink over `F` (`B = 32`, `q = 67`, aff) | Impossible / 130.15 | >128 (BCH+25 only) | >180,000 | >2,200,000 | < −900,000 | **No** |

On the root-history page rollover boundary (`next_pair_index = 127 -> 128`, which adds +560 CU to `F5H-A4T` in [ARITY.md](ARITY.md)), `F5H-A4T + G-aff + simul OOD` lands at an estimated **1,291,202 CU** (+8,797 CU headroom), and adding the worst-case +18 extra internal 4-ary parents above the fixture (about +4,500 CU estimated) keeps total cost near **1,295,700 CU** (+4,300 CU headroom). Because that worst-case margin is tight enough that full end-to-end signed integration or wider Merkle digests could erode it, `F5H-A8T + G-aff + simul OOD` (101,036 bytes, ~1,272,500 CU, ~27,500 CU headroom) serves as the immediate high-margin fallback if full signed integration needs extra CU budget. Binary `F5H-A2T` cannot absorb the +125,860-CU Hybrid `G` delta inside 1,299,999 CU without exceeding the single-transaction limit.

## 5. Reproduction and artifacts

All exact rational bounds, irreducibility checks, composed totals, and alternative sweeps reproduce locally with:

```sh
python3 docs/v2-128/ca_bound.py
```

All SBF v3 verifier measurements, differential checks, and native prover measurements reproduce on a disposable sibling copy of the `F5H-A4T` tree (reconstructed from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via `bash docs/v2-128/prepare_arity.sh <dir> a4t`):

```sh
python3 docs/v2-128/ca_bench.py <dir>
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  cargo +1.94.1 run --locked --release -j3 -p aspis-r1-cost-probe --features r1p-check,aspis --example ca_diff
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  cargo-build-sbf --manifest-path <dir>/programs/r1-cost-probe/Cargo.toml --features aspis --tools-version v1.57 --arch v3 -j 3 --sbf-out-dir <dir>/ca_sbf -- --locked
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  ./quint_runner <dir>/ca_sbf/aspis_r1_cost_probe_program.so
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  cargo +1.94.1 run --locked --release -j3 -p aspis-r1-cost-probe --features r1p-check,aspis --example ca_prover_bench
```

- Exact rational bounds script and summary: [ca_bound.py](ca_bound.py), [ca-evidence/ca-bound-summary.txt](ca-evidence/ca-bound-summary.txt).
- Reproducible SBF v3 and native prover overlay: [ca_bench.py](ca_bench.py) (diagnostic SBF v3 ELF `aspis_r1_cost_probe_program.so`, 897,720 bytes, 34 frame diagnostics, SHA-256 `4fa31b68362a24cbaaa15be07d7259126946c9b5357630bee3da974cebd248a4`).
- Redacted measurement artifacts: [ca-evidence/ca-sbf-run.log](ca-evidence/ca-sbf-run.log), [ca-evidence/ca-sbf-sections.csv](ca-evidence/ca-sbf-sections.csv), [ca-evidence/ca-prover-bench.txt](ca-evidence/ca-prover-bench.txt), [ca-evidence/host-receipt.txt](ca-evidence/host-receipt.txt).
- Artifact manifest: [ca.sha256](ca.sha256) (verify from `docs/v2-128/` with `shasum -a 256 -c ca.sha256`).
