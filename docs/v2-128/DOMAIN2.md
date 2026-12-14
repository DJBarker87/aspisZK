# Smaller Circle STARK domains on binary G-aff Aspis V2

Shrinking the binary-tree, hybrid decic challenge (`G-aff`), and simultaneous out-of-domain Aspis V2 design of [BINCU.md](BINCU.md) from `2²⁴` leaves per tree (`17` queries, `60,972` bytes, `1,208,979` CU peak, `41.07` s single-threaded in Apple M3 Chrome) to **`2²¹` leaves (`21` queries)** cuts single-threaded Apple M3 browser proving to **6.48 seconds** (2.28 seconds at 8 threads, 78.63 to 88.25 MiB peak linear memory, measured) while keeping verification and settlement in one Solana transaction at **1,286,190 CU** peak (**13,809 CU** headroom below the strict `1,299,999`-CU limit, `65,372`-byte proofs, 8/8 strict signed LiteSVM payments passing, 48/48 signed negative and root-history rollover tests passing, 561/561 native mutations rejected, 34 SBF v3 frame diagnostics, measured) and preserving virtually the same composed per-query soundness total (**132.624 bits** vs `132.663` bits at `2²⁴`, proved). Choosing **`2²²` leaves (`19` queries)** leaves **50,745 CU** of headroom at **1,249,254 CU** peak (`62,548`-byte proofs, 8/8 strict signed payments, 48/48 negative and rollover tests, 561/561 mutations, 34 frame diagnostics, measured) and proves in **11.13 seconds** single-threaded on Apple M3 Chrome (**3.16 seconds** at 8 threads, measured) with a composed per-query soundness total of **129.395 bits** (proved). Shrinking further to **`2²⁰` leaves (`23` queries)** brings single-threaded Apple M3 Chrome proving down to **3.97 seconds** (1.86 seconds at 8 threads, `67,812` bytes, `133.856` bits composed), but the six extra queries push the signed fee-37 SPL withdrawal to **1,318,067 CU** (measured under a `1,400,000`-CU diagnostic budget), exceeding the strict `1,299,999`-CU single-transaction limit by `18,068` CU on three of eight payments.

Target not yet established for overall classical security above 128 bits without grinding. All smaller domains studied here retain the proved hybrid `G-aff` correlated-agreement margin (rising from `218.11` bits at `2²⁴` to `239.11` bits at `2¹⁸` under BCIKS20 `n²`) and simultaneous three-point out-of-domain separation (`415.23` to `421.33` bits), while the same open V2 proof obligations recorded in [BINCU.md](BINCU.md) remain: a V2 joint candidate-list theorem for `C1`, an effective V2 extractor with explicit running time and abort budget, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive zero-knowledge simulation, and SHA-256 tree collision resistance above `2¹²⁸`. Every figure below is labelled as proved, measured, or estimated.

## 1. Summary for the owner

All four rows in the summary table below were built end to end from the pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc` using the binary `G-aff` `opt7` verifier and the SIMD128, fused-salt, precomputed-midstate prover kernels ported from [SPEED.md](SPEED.md). No grinding, no two-transaction split, and no weakening of the `m = 5` proved charges are used.

| Leaf domain `N` (rate `ρ = 1024/(4N)`) | Queries `q` | Proof bytes (exact) | Peak signed CU (SPL-wd-fee37, measured) | Headroom below `1,299,999` CU | Apple M3 Chrome 1t (measured) | Apple M3 Chrome 8t (measured) | Composed security (`+160`-trial bank, proved) | Strict 8/8 & 48/48 |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `2²⁴` (`2⁻¹⁶`, [BINCU.md](BINCU.md)) | 17 | 60,972 | 1,208,979 | +91,020 | 41.07 s | 8.74 s | 132.663 b (132.338 b) | Pass (8/8, 48/48) |
| **`2²²` (`2⁻¹⁴`)** | **19** | **62,548** | **1,249,254** | **+50,745** | **11.13 s** | **3.16 s** | **129.395 b (129.376 b)** | **Pass (8/8, 48/48)** |
| **`2²¹` (`2⁻¹³`)** | **21** | **65,372** | **1,286,190** | **+13,809** | **6.48 s** | **2.28 s** | **132.624 b (132.505 b)** | **Pass (8/8, 48/48)** |
| `2²⁰` (`2⁻¹²`) | 23 | 67,812 | 1,318,067 (diag) | −18,068 | 3.97 s | 1.86 s | 133.856 b (133.664 b) | Fail (5/8 strict) |

Two feasible smaller-domain operating points stand out for mobile browsers where single-threaded proving matters most. At `2²¹` leaves and `21` queries, single-threaded Apple M3 Chrome proving reaches `6.48` seconds (close to V1's roughly `5.5` seconds on `2¹⁸` leaves) at `132.624` bits composed security, leaving `13,809` CU of headroom on the peak withdrawal (`10,863` CU on the prefunded-marker positive test and `17,412` CU on the rollover boundary). At `2²²` leaves and `19` queries, single-threaded Apple M3 Chrome proving takes `11.13` seconds (nearly four times faster than `2²⁴` and well below `20` seconds) while preserving `50,745` CU of headroom (`47,799` CU on prefunded marker and `50,225` CU on rollover) for future protocol or pool adjustments.

## 2. Exact rational security sweep (`2¹⁸` to `2²⁴`)

We evaluated leaf domains `N = 2^b` for `b ∈ {18, 19, 20, 21, 22}` alongside the `b = 24` reference in [domain2_bound.py](domain2_bound.py) using exact `fractions.Fraction` arithmetic and the identical proved charges from [ca_bound.py](ca_bound.py), [ood_bound.py](ood_bound.py), and [security128.py](security128.py). Throughout, the base field is `M = F_p` with `p = 2³¹ − 1`, the quintic extension is `F = M[X]/(X⁵ − X − 6)` of order `p⁵ ≈ 2¹⁵⁵`, the decic challenge extension is `G = F[Y]/(Y² + 1)` of order `p¹⁰ ≈ 2³¹⁰`, the message dimension is `k₀ = 1,024`, the initial circle domain has size `n₀ = 4N = 2^{b+2}` with rate `ρ = 1024/(4N) = 2^{8-b}`, the committed column count is `COLS = 30`, and the Johnson multiplicity is fixed at `m = 5`. For odd `b ∈ {19, 21}` where `√(1/ρ)` is irrational, `domain2_bound.py` computes an exact rational upper bound on `√(1/ρ)` to `60` fractional bits so every correlated-agreement security figure is a strict lower bound.

Shrinking `N` reduces the Johnson list cap `L₀` roughly in proportion to `√(1/ρ)` (from `1,336` at `2²⁴` down to `162` at `2¹⁸`) and reduces `n₀` linearly. Consequently, every correlated-agreement bound (`BCIKS20 n²`, `BCH+25`, and the conservative `L·n²` MCA envelope), simultaneous three-point out-of-domain separation, functional binding (`func_gamma_G`, `func_kappa_F`, `func_round0/1_G`), dual copy check, and 160-trial decoder bank all strictly **improve** as `N` shrinks. Only the two-support query term `2 · C(support, q) / C(N, q)` weakens per query at larger rate `ρ`, so reaching above 128 bits requires increasing `q` from `17` at `2²⁴` to `19` (`2²²`), `21` (`2²¹`), `23` (`2²⁰`), `25` (`2¹⁹`), and `27` (`2¹⁸`). Because every correlated-agreement total over `G-aff` exceeds `218` bits (and every other term exceeds `141` bits), the composed per-query sum is governed almost entirely by the two-support query term and is identical to six decimal places across all three proved CA theorems (`BCIKS20 n²`, `BCH+25`, and `Haböck L·n²`).

### Exact per-domain parameters and security terms (`-log₂`, proved, `m = 5`, `COLS = 30`, `G-aff` + simultaneous OOD)

| Quantity | `2¹⁸` (`q = 27`) | `2¹⁹` (`q = 25`) | `2²⁰` (`q = 23`) | `2²¹` (`q = 21`) | `2²²` (`q = 19`) | `2²⁴` (`q = 17`) |
|---|---:|---:|---:|---:|---:|---:|
| Rate `ρ = 1024/(4N)` | `2⁻¹⁰` | `2⁻¹¹` | `2⁻¹²` | `2⁻¹³` | `2⁻¹⁴` | `2⁻¹⁶` |
| Threshold `T₀` / `T₁` | 36,045 / 9,012 | 50,976 / 12,744 | 72,090 / 18,023 | 101,951 / 25,488 | 144,180 / 36,045 | 288,359 / 72,090 |
| Johnson list cap `L₀` / `L₁` | 162 / 159 | 232 / 228 | 330 / 324 | 469 / 460 | 665 / 653 | 1,336 / 1,311 |
| Bad support `max(⌈T₀/4⌉, T₁) − 1` | 9,011 | 12,743 | 18,022 | 25,487 | 36,044 | 72,089 |
| Composed total at `q − 1` (fails 128) | 125.476032 | 127.732473 | 127.993780 | 126.261136 | 122.531584 | 124.802516 |
| Two-support `q`-query term | 130.342589 | 133.097727 | 133.858069 | 132.624793 | 129.394828 | 132.665354 |
| CA `G-aff` total (`BCIKS20 n²`) | 239.106846 | 235.606846 | 232.106846 | 228.606846 | 225.106846 | 218.106846 |
| CA `G-aff` total (`BCH+25` linear `n`) | 262.333606 | 259.833607 | 257.333608 | 254.833608 | 252.333608 | 247.333608 |
| CA `G-aff` total (`Haböck L·n²` MCA) | 231.771441 | 227.753003 | 223.744888 | 219.738009 | 215.733967 | 207.727634 |
| Simultaneous 3-pt OOD (joint / 30-col) | 421.329 / 416.422 | 420.290 / 415.383 | 419.272 / 414.365 | 418.256 / 413.349 | 417.248 / 412.341 | 415.234 / 410.327 |
| OOD 3-draw counter exhaustion | 1,982.415037 | 1,982.415037 | 1,982.415037 | 1,982.415037 | 1,982.415037 | 1,982.415037 |
| `JointFunctionalBinding` `gamma` (in `G`) | 299.852795 | 299.334664 | 298.826323 | 298.319201 | 297.815435 | 296.808941 |
| `JointFunctionalBinding` `kappa` (in `F`) | 144.852795 | 144.334664 | 143.826323 | 143.319201 | 142.815435 | 141.808941 |
| `JointFunctionalBinding` `round0`, `round1` (in `G`) | 300.075187 | 299.557056 | 299.048715 | 298.541593 | 298.037827 | 297.031333 |
| Semantic sumcheck (10 rounds, deg 27, in `F`) | 146.923184 | 146.923184 | 146.923184 | 146.923184 | 146.923184 | 146.923184 |
| `theta` (deg 32) / `z_eq` / `mu` (deg 4) / `eta` | 150 / 151.68 / 153 / 155 | 150 / 151.68 / 153 / 155 | 150 / 151.68 / 153 / 155 | 150 / 151.68 / 153 / 155 | 150 / 151.68 / 153 / 155 | 150 / 151.68 / 153 / 155 |
| Dual independent copy check (linear `L₀`) | 278.934875 | 278.416744 | 277.908403 | 277.401281 | 276.897515 | 275.891021 |
| Residual `rho` (2 checks, deg `q − 1`, in `F`) | 149.299560 | 149.415037 | 149.540568 | 149.678072 | 149.830075 | 150.000000 |
| Final `lambda` / 6 quadratic rounds (in `F`) | 155.000 / 151.415 | 155.000 / 151.415 | 155.000 / 151.415 | 155.000 / 151.415 | 155.000 / 151.415 | 155.000 / 151.415 |
| Query-scan exhaustion (64 draws for `q` distinct) | 446.321810 | 518.803053 | 596.546770 | 679.712009 | 768.505855 | 911.204569 |
| 160-trial decoder bank (conditional) | 137.694082 | 137.175877 | 136.667590 | 136.160526 | 135.656694 | 134.650239 |
| **Composed per-query total (any proved CA)** | **130.342507** | **133.096990** | **133.856396** | **132.623824** | **129.394686** | **132.662707** |
| **Composed total + 160-trial decoder bank** | **130.333700** | **133.014050** | **133.664231** | **132.504577** | **129.376009** | **132.338277** |
| Exact binary proof bytes (`SLOT_NODES`) | 71,540 (`[356,356,304]`) | 69,868 (`[357,357,309]`) | 67,812 (`[354,354,310]`) | 65,372 (`[347,347,307]`) | 62,548 (`[336,336,300]`) | 60,972 (`[338,338,306]`) |
| Worst-case binary Merkle parents (`2p_c + p_f`) | 1,094 | 1,095 | 1,084 | 1,061 | 1,026 | 1,030 |

Domains `2¹⁸` (`q = 27`) and `2¹⁹` (`q = 25`) add `10` and `8` queries over the `2²⁴` baseline (`17` queries). Because our measured marginal SBF v3 cost on binary `G-aff` `opt7` is roughly `18,000` to `20,000` CU per added query (driven by `joint_base_g`, `line_sums_and_cubic_g`, `query_weight_mle_pairs_f5`, leaf hashing, and canonical scanning), `2¹⁹` and `2¹⁸` land at an estimated `1,355,000` to `1,395,000` CU and cannot fit inside `1,299,999` CU without a new verifier architecture. We therefore built and measured `2²²` (`q = 19`), `2²¹` (`q = 21`), and `2²⁰` (`q = 23`). At `2²⁰`, note that `q = 22` reaches `127.993780` bits under `m = 5` (missing `128` bits by `0.00622` bits); raising the proof-only Johnson multiplicity to `m = 6` (`L₀ = 393`, `CA_BCIKS = 230.35` bits) lifts `2²⁰` at `q = 22` to `128.47` bits, which would save roughly `18,500` CU relative to `q = 23` and still sit near `1,299,500` CU with almost no worst-case margin, so we kept `m = 5` fixed throughout.

## 3. Domain scaling overlay and on-chain verification results

The parameterised overlay [domain2_scale.py](domain2_scale.py) applies directly onto the seven-overlay `bincu` `opt7` workspace produced by `prepare_bincu.sh <dir> opt7` and preserves every `opt1..opt7` SBF v3 optimisation, every hardened adapter and pool settlement check from [HARDEN.md](HARDEN.md), and every wire invariant. For any leaf domain `N = 2^b` (`n₀ = 4N = 2^{b+2}`), the circle group of order `2³¹` generated by `g = (2, 1268011823)` maps fibre `u ∈ [0, 2^b)` to `g^(coset + step · rev_b(u))` with `coset = 2^{28 - b}` and `step = 4 · coset = 2^{30 - b}`. Because `rev_b(u)` splits cleanly into `b_lo = ⌈b/2⌉` low bits and `b_hi = ⌊b/2⌋` high bits for both even and odd `b`, `fast_domain.rs` evaluates `fibre_point(u)` with two table lookups (`2,048 + 2,048` entries at `b = 22`, `2,048 + 1,024` at `b = 21`, `1,024 + 1,024` at `b = 20`) and one `CM31` multiplication.

Four implementation details required exact parameterisation for odd `b = 21` and general `QUERIES`:

1. **Odd-depth ping-pong binary Merkle roots (`f5w24_one_tx.rs`).** Both `verify_parents_prefixed_f5` and `verify_parents_pair_prefixed_f5` alternate between `buf_a` and `buf_b` at each level; when `TREE_LEVELS` is odd (`21`), the final root lands in `buf_b[0]` rather than `buf_a[0]`, so the verifier selects the parity-matched root buffer (copying back into `buf_a[0]` in the single-tree helper) before comparing against the committed root.
2. **General 3-unrolled query fold (`lane_vals_f` in `f5w24_one_tx.rs`).** The register-resident inner loop from `opt1` now iterates `while idx + 3 <= QUERIES` followed by a `while idx < QUERIES` tail, keeping the exact `fold_m31` overflow margin (`< 0.76 · 2⁶⁴`) for any query count.
3. **Rank-guard dimensions (`f5w24_rank.rs`).** In `ranks_joint_g`, the observation matrix row count scales to `180 + 20 · QUERIES` (`560` at `q = 19`, `600` at `q = 21`, `640` at `q = 23`), and in `trace_guard_w24`, the per-column M31 observation count scales to `35 + 4 · QUERIES` (`111`, `119`, and `127`, all well below the `221` free base cells available in column `0`).
4. **23-byte `DOMAIN_TAG` alignment (`f5w24_format.rs`).** Each scaled configuration uses a distinct 23-byte tag `v2-f5h-a2t-gaff-b{b}-q{q}`, keeping the 80-byte stack header in `read_state_f5_with_slices` and initial SHA-256 byte count unchanged.

### Native verification, rank guards, and mutation suite (`bincu_fixture`, measured)

All three scaled builds ran `bincu_fixture withdrawal` and `bincu_fixture transfer` in release mode on `BUILD_HOST` inside `6G/8G` zero-swap scopes (`-j3`). Every build passed all `2,000+` `Decic` arithmetic and inversion differentials, all `8` `PointWeightsF5W24::at_table_g` differentials, binary Merkle worst-case sibling capacity checks, attempt-0 proving with full round/joint/trace-guard ranks, and all `561/561` mutations on both fixtures.

| Domain & queries | Proof bytes | Attempt | `round_ranks` | `joint_ranks` | `trace_guard` | Withdrawal `used_sibs` / cap | Withdrawal `sha_calls` (tx / leaf / par) | Mutations | SBF v3 frames (mod.) |
|---|---:|---:|---|---|---|---:|---:|---:|---:|
| `2²²`, `q = 19` | 62,548 | 0 | `[271, 1, 271]` | `[477, 478, 478]` | `27 × 111` | `[324,324,288]` / `[336,336,300]` | 1,237 (190 / 57 / 990) | 561/561 (wd & tr) | 34 (0) |
| `2²¹`, `q = 21` | 65,372 | 0 | `[271, 1, 271]` | `[509, 510, 510]` | `27 × 119` | `[339,339,299]` / `[347,347,307]` | 1,290 (190 / 63 / 1,037) | 561/561 (wd & tr) | 34 (0) |
| `2²⁰`, `q = 23` | 67,812 | 0 | `[271, 1, 271]` | `[541, 542, 542]` | `27 × 127` | `[344,344,300]` / `[354,354,310]` | 1,313 (190 / 69 / 1,054) | 561/561 (wd & tr) | 34 (0) |

### Signed eight-payment LiteSVM matrices (`sigverify ON`, measured)

Both `2²²` (`q = 19`) and `2²¹` (`q = 21`) passed all eight signed payments under the strict `1,299,999`-CU single-transaction limit with `replay_unchanged = true`, matching all eight 888-byte return-data SHA-256 digests and post-settlement vault/payout/destination balances of [BINCU.md](BINCU.md). Under a `1,400,000`-CU diagnostic budget, `2²⁰` (`q = 23`) passed all five SOL cases and `SPL-transfer-fee0` below `1,299,999` CU but exceeded `1,299,999` CU on the three heavier SPL payments, peaking at `1,318,067` CU.

| Payment case | `2²⁴, q=17` strict CU ([BINCU.md](BINCU.md)) | `2²², q=19` strict CU (headroom) | `2²¹, q=21` strict CU (headroom) | `2²⁰, q=23` diag CU (vs `1,299,999`) |
|---|---:|---:|---:|---:|
| `SPL-transfer-fee0` | 1,188,552 | 1,219,684 (+80,315) | 1,262,683 (+37,316) | 1,296,133 (+3,866) |
| `SPL-transfer-fee37` | 1,198,352 | 1,237,159 (+62,840) | 1,275,575 (+24,424) | 1,306,480 (−6,481) |
| `SPL-withdrawal-fee0` | 1,198,784 | 1,234,646 (+65,353) | 1,273,680 (+26,319) | 1,300,017 (−18) |
| **`SPL-withdrawal-fee37`** | **1,208,979** | **1,249,254 (+50,745)** | **1,286,190 (+13,809)** | **1,318,067 (−18,068)** |
| `SOL-transfer-fee0` | 1,185,604 | 1,222,728 (+77,271) | 1,262,152 (+37,847) | 1,294,991 (+5,008) |
| `SOL-transfer-fee37` | 1,188,991 | 1,228,818 (+71,181) | 1,265,156 (+34,843) | 1,298,113 (+1,886) |
| `SOL-withdrawal-fee0` | 1,188,670 | 1,227,043 (+72,956) | 1,265,290 (+34,709) | 1,294,554 (+5,445) |
| `SOL-withdrawal-fee37` | 1,194,707 | 1,229,569 (+70,430) | 1,263,709 (+36,290) | 1,299,206 (+793) |

### Signed 48 negative and root-history rollover tests (`f5h_negative`, strict `1,299,999` CU, measured)

Both feasible smaller domains passed **48 / 48** signed LiteSVM negative and root-history rollover tests against the unchanged hardened pool ELF (`a0f5175f...`) at the strict `1,299,999`-CU limit (42 negative checks rejected with account state unchanged; all 6 positive checks succeeded with positive headroom).

| Positive test (`f5h_negative`, strict `1,299,999` CU) | `2²², q = 19` CU (headroom) | `2²¹, q = 21` CU (headroom) |
|---|---:|---:|
| `adapter_baseline_v2_ok` | 1,184,114 (+115,885) | 1,221,039 (+78,960) |
| `adapter_v1_flag_clear_valid_ok` | 1,180,748 (+119,251) | 1,217,673 (+82,326) |
| `pool_spl_baseline_ok` | 1,249,254 (+50,745) | 1,286,190 (+13,809) |
| `pool_marker_prefunded_succeeds` | 1,252,200 (+47,799) | 1,289,136 (+10,863) |
| `pool_root_page_genesis_ok` | 1,250,327 (+49,672) | 1,284,608 (+15,391) |
| `pool_rollover_boundary_ok` | 1,249,774 (+50,225) | 1,282,587 (+17,412) |

## 4. Browser and native prover benchmarks (`SPEED.md` kernels on `G-aff`)

The prover-only overlay [domain2_speed.py](domain2_speed.py) ports every byte-identical kernel from [SPEED.md](SPEED.md) onto the binary `G-aff` prover for arbitrary `TREE_LEVELS ∈ [16, 24]`. Because the half-twiddle negation identity `levels[d][2j + 1] == −levels[d][2j]` depends only on `step · 2^{b-1} = 2^{30-b} · 2^{b-1} = 2²⁹` (giving `g^(2²⁹) = ±i` for every `b`), the half-multiplication 4-column `M31x4` LDE butterfly applies unchanged across all domains. For the `G`-valued folded polynomial `q₁` (10 M31 limbs per coefficient), `pack_q1_g_coeffs` packs the 10 limbs into three `M31x4` groups, active 160-byte `G`-folded leaves reuse the 194-byte 4-way SIMD128 SHA-256 kernel with tag `0x72`, and inactive zero-payload `G`-folded leaves (three quarters of the folded tree) precompute the constant 2-block (128-byte) SHA-256 midstate to cut inactive leaf hashing from 4 compressions down to 2 compressions per leaf on both `wasm32` SIMD128 and native `sha2`.

Every one of the four points (`2²⁴`, `2²²`, `2²¹`, `2²⁰`) passed `self_test_kernels() == true`, passed `bincu_fixture` at 8 threads with SHA-256 digests identical bit-for-bit to the scalar `bincu` prover on both withdrawal and transfer, and matched SHA-256 digests identically across native x86_64 (`verified = true`), `BUILD_HOST` Headless Chrome 149 (COOP/COEP `SharedArrayBuffer`), and Apple M3 Headless Chrome 158 (COOP/COEP `SharedArrayBuffer` running the exact same `.wasm` binaries).

| Domain & queries (proof bytes) | Apple M3 Chrome 158: **1t wd** | Apple M3 Chrome 158: **8t wd / 8t tr** | `BUILD_HOST` Chrome 149: **1t wd** | `BUILD_HOST` Chrome 149: **8t wd / 8t tr** | `BUILD_HOST` native x86_64: **1t wd / 8t wd / 8t tr** | Peak browser linear RAM (1t / 8t) |
|---|---:|---:|---:|---:|---:|---:|
| `2²⁴, q = 17` (60,972 B) | **41.07 s** | 8.74 s / 8.91 s | 44.99 s | 8.01 s / 8.16 s | 29.07 s / 5.06 s / 5.05 s | 89.13 / 96.13 MiB |
| **`2²², q = 19` (62,548 B)** | **11.13 s** | **3.16 s / 3.09 s** | **12.40 s** | **3.12 s / 3.21 s** | **7.93 s / 2.08 s / 2.08 s** | **77.88 / 86.19 MiB** |
| **`2²¹, q = 21` (65,372 B)** | **6.48 s** | **2.28 s / 2.26 s** | **7.07 s** | **2.53 s / 2.50 s** | **4.70 s / 1.64 s / 1.70 s** | **78.63 / 88.25 MiB** |
| `2²⁰, q = 23` (67,812 B) | **3.97 s** | 1.86 s / 1.87 s | 4.49 s | 2.23 s / 2.26 s | 2.93 s / 1.48 s / 1.54 s | 80.38 / 90.50 MiB |

Peak native RSS remained between `40.82` and `52.97` MiB across all twelve native runs, and peak browser linear memory stayed between `77.88` and `96.13` MiB across all twenty-four Chrome runs. Notice that at `2²¹` and `2²⁰`, the serial remainder (semantic sumcheck plus the `F`-linear joint rank guard `ranks_joint_g` over `600 × 3,072` or `640 × 3,072` entries and `trace_guard_w24`) becomes roughly `1.3` to `1.5` seconds of the wall time, which explains why 8-thread scaling flattens near `1.86` to `2.28` seconds while single-threaded time still scales cleanly with domain size (`41.07 s → 11.13 s → 6.48 s → 3.97 s`).

## 5. Reproduction and evidence

All `BUILD_HOST` builds and LiteSVM runs executed on `BUILD_USER@BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, LiteSVM only, and no deployment or network transactions. Reconstructing any of the four source trees from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` is reproducible locally via:

```sh
python3 docs/v2-128/domain2_bound.py
bash docs/v2-128/prepare_domain2.sh <new_dir> 21 21 --speed
bash docs/v2-128/prepare_domain2.sh <new_dir> 22 19 --speed
```

- Exact rational security script and JSON output: [domain2_bound.py](domain2_bound.py), [domain2-evidence/domain2-bounds.json](domain2-evidence/domain2-bounds.json).
- Reproducible overlays and reconstruction script: [domain2_scale.py](domain2_scale.py), [domain2_speed.py](domain2_speed.py), [prepare_domain2.sh](prepare_domain2.sh).
- Redacted LiteSVM and prover benchmark artifacts: [domain2-evidence/host-receipt.txt](domain2-evidence/host-receipt.txt), [domain2-evidence/b22_matrix_strict.json](domain2-evidence/b22_matrix_strict.json), [domain2-evidence/b22_negative_48.json](domain2-evidence/b22_negative_48.json), [domain2-evidence/b21_matrix_strict.json](domain2-evidence/b21_matrix_strict.json), [domain2-evidence/b21_negative_48.json](domain2-evidence/b21_negative_48.json), [domain2-evidence/b20_matrix_diag.json](domain2-evidence/b20_matrix_diag.json), and the 36 benchmark records `domain2-evidence/b{24,22,21,20}_{native,chrome,mac_chrome}_{wd_t1,wd_t8,tr_t8}.json`.
- Artifact manifest: [domain2.sha256](domain2.sha256) (verify from `docs/v2-128/` with `shasum -a 256 -c domain2.sha256`).
