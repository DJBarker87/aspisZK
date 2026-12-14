# Out-of-domain soundness of Aspis V2 over the quintic field

Conditional on pre-OOD list binding and collision-free SHA-256, the three out-of-domain draws in `F5H-A2T` over `F = M[X]/(X⁵ − X − 6)` (where `p = 2³¹ − 1` and `|F| = p⁵ ≈ 2¹⁵⁵`) exceed 128 bits per charged hash query when evaluated under the joint three-point check that the verifier actually enforces, giving **415.234 bits** for joint-list pairwise separation (**410.327 bits** across 30 per-column lists, **410.064 bits** at 36 columns) and **398.942 bits** even for arbitrary-candidate three-point linear agreement (**398.679 bits** at 36 columns), for a composed per-query total of **132.587 bits** at 30 columns (**132.572 bits** at 36 columns) dominated by the 132.665-bit query term. Two qualifications prevent that local OOD figure from closing the V2 soundness contract. First, the current verifier draws `z₀`, `z₁`, and `z₂` sequentially with prover-supplied evaluation records absorbed between them, so a row-by-row Fiat–Shamir proof cannot charge all three points together and hits the single-draw pairwise collision floor of **125.234 bits** for the joint list (**120.327 bits** across 30 per-column lists), while an adaptive prover working without joint list binding can grind the intermediate records to cut three-point separation from 410.327 bits to 146.000 bits. Reordering the three draws to sample `(z₀, z₁, z₂)` simultaneously from one transcript state before absorbing any OOD evaluation eliminates both defects while saving 10 proof bytes and an estimated 200 to 400 CU on both `F5H-A2T` and `F5H-A4T`. Second, **target not yet established**: pre-OOD list binding itself is unproved for V2, and isolating the exact missing step exposes a deeper field-size obstruction in correlated agreement (`gamma`, `alpha0`, `alpha1`), where every currently proved Johnson-regime theorem over `|F| ≈ 2¹⁵⁵` at domain size `2²⁶` yields only 84 to 96 bits.

One parameter correction is required before giving the tables. The reconstructed `F5H-A2T` binary verifier (`crates/aspis-r1-cost-probe/src/f5w24_format.rs:6–8`) commits **30 columns** (`COLS = 30`: 24 Poseidon2-24 state columns, 3 quad-partial auxiliary columns, 2 quintic copy helpers `H1` and `H2`, and 1 quintic mask column `D`), because Phase B retired the 10 legacy M31 mask columns of the earlier 36-column width-24 projection in [QUINTIC.md](QUINTIC.md). Every exact calculation below is reported for both `C = 30` (the implemented `F5H-A2T` source) and `C = 36` (the parameter count in the question). All probabilities come from exact rational arithmetic in [ood_bound.py](ood_bound.py), with base-two logarithms rounded to six decimal places. Every quantity is labelled as proved, measured, or estimated.

## 1. Exact protocol map around out-of-domain sampling

All line citations in this section refer to the `F5H-A2T` source tree reconstructed from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via `prepare_arity.sh <dir> a2t` and authenticated by [arity-a2t-sources.sha256](arity-a2t-sources.sha256).

### Transcript order from commitments through queries

1. **Initial absorption (`f5w24_verify.rs:230–238`).** The verifier hashes `r1_wire::DOMAIN`, `DOMAIN_TAG` (`b"v2-quintic-f5h-a2-trim"`, `f5w24_format.rs:16`), byte `0`, the four-byte length of `public_bytes`, `public_bytes`, and the 32-byte Merkle root `c1_root`. The tree rooted at `c1_root` has `2²⁴` binary leaves (`f5w24_format.rs:13–14`), each storing four fibre points of the 27 base M31 columns (`0..26`) and the quintic mask column `D` (column `29`) together with a 32-byte salt (`f5w24_format.rs:35–36`, `f5w24_one_tx.rs:387–394`).
2. **Copy challenges and second commitment (`f5w24_verify.rs:243–255`, `f5w24_format.rs:79–80`).** Rows `0` to `3` absorb empty framed records and draw `lambda1`, `chi1`, `lambda2`, and `chi2` uniformly in `F` via `ordinary_sample_f`. Row `4` absorbs the framed 32-byte Merkle root `c2_root` and draws `theta` in `F`. The tree rooted at `c2_root` has `2²⁴` binary leaves storing four fibre points of the two quintic copy helpers `H1` and `H2` (columns `27` and `28`) with a 32-byte salt (`f5w24_format.rs:37–38`, `f5w24_one_tx.rs:395–402`). Both column commitments `c1_root` and `c2_root`, covering all 30 columns, are therefore absorbed by row `4`, strictly before sumcheck and strictly before any out-of-domain point is drawn.
3. **Semantic sumcheck (`f5w24_verify.rs:256–292`).** Rows `5` to `15` draw the ten zerocheck coordinates `z_eq[0..9]` and `mu` in `F`. Row `16` absorbs `mask_sum` (20 bytes) and draws `eta` in `F`. Rows `17` to `26` absorb ten trimmed degree-27 sumcheck round polynomials (27 `F`-elements per round, with linear coefficient `c₁` reconstructed from `running` in `wide_round_f5`, `f5w24_verify.rs:140–218`) and draw `alpha[0..9]` in `F`. The verifier then parses record `r27` (`2,405` bytes = 5-byte header plus `4 × 30` elements of `F`, `f5w24_format.rs:83`, `f5w24_verify.rs:277–279`), decoding `values[0..120]`: the claimed multilinear evaluations of all 30 columns at `alpha` (`values[0..30]`), `successor_point_f(&alpha)` (`values[30..60]`), and `xor12_point_f(&alpha)` (`values[60..90]`), together with the claimed mask-functional values `extras[0..30]` (`values[90..120]`). Line `285` evaluates `terminal_f5w24` on `values[0..90]`, and lines `288–291` check `running == values[119] + eta * terminal`. At this point `read_state_f5` returns the transcript state prior to absorbing `r27`.
4. **Sequential out-of-domain draws (`sample_ood_f_triple`, `f5w24_verify.rs:76–111, 364–370`).** The verifier draws the three out-of-domain points `z₀`, `z₁`, and `z₂` sequentially across three distinct transcript states, absorbing prover-supplied OOD evaluation records between draws:
   - Row `27` (`f5w24_verify.rs:104`): `sample_ood_f_one(state, 27, r27, hash)` computes `absorbed_27 = H(state || [0, 0xbb] || r27)` and runs a deterministic counter loop for `counter = 0..15` (`:84–92`). At each counter it computes `block = H(absorbed_27 || [1, counter])`, decodes `t = ordinary_sample_f(&block)` (`quintic.rs:543–583`), and calls `circle_point_from_param_f(t)` (`quintic.rs:526–539`), which rejects if and only if `(t₁ | t₂ | t₃ | t₄) == 0` (that is, `t ∈ M`) and otherwise returns `z₀ = φ(t) = ((1 − t²)/(1 + t²), 2t/(1 + t²)) ∈ C(F) \ C(M)` and advances `state1 = H(absorbed_27 || [2, counter])`. Exhausting all 16 counters returns `None` and rejects the proof.
   - Row `28` (`f5w24_verify.rs:105, 366, 368`): the verifier decodes record `r28` (`605` bytes = 5-byte header plus `endpoint0[0..30] ∈ F³⁰`, the prover's claimed circle evaluations at `z₀`), absorbs `r28` into `state1`, and runs the same 16-attempt counter loop to draw `(z₁, state2)`.
   - Row `29` (`f5w24_verify.rs:106, 367, 369`): the verifier decodes record `r29` (`605` bytes = 5-byte header plus `endpoint1[0..30] ∈ F³⁰`, the prover's claimed circle evaluations at `z₁`), absorbs `r29` into `state2`, and runs the same counter loop to draw `(z₂, state3)`.
   - Distinctness check (`f5w24_verify.rs:107–109`): the verifier rejects if `z₀ == z₁ || z₀ == z₂ || z₁ == z₂`.
5. **Reseed, absorption of the third OOD vector, and opening transcript (`f5w24_verify.rs:378–390`).** `TranscriptF5::new(hash, state3, Variant::S2)` (`:29–35, 384`) reseeds the transcript with `H("UNPROVED:V2:F5:PRIVATE-SALTED:P3" || [variant] || state3)`. Row `30` (`:385`) absorbs the 600-byte raw vector `y2_bytes` (stored in the wire slice `OFF_Y1..OFF_INACTIVE`, `f5w24_format.rs:29, 50–51`, carrying the prover's claimed evaluations `y2[0..30] ∈ F³⁰` at `z₂`, canonically validated in `canonical_scan_f5`, `f5w24_format.rs:159`) and draws nonzero `gamma ∈ F \ {0}` via `gamma_sample_f` (`quintic.rs:590–683`). Row `31` (`:386`) absorbs `inactive` (20 bytes) and draws `kappa ∈ F`. Row `32` (`:387`) absorbs trimmed `round0` (6 `F`-coefficients) and draws `alpha0 ∈ F`. Row `33` (`:388`) absorbs `folded_root || round1` (32 bytes plus 6 `F`-coefficients) and draws `alpha1 ∈ F`. Row `34` (`:389`) absorbs `final_message` (`64` `F`-elements) and draws 17 distinct query indices `queries ∈ [0, 2²⁴)¹⁷` via `queries_lazy` (`transcript.rs:40–133`). Row `35` (`:390`) absorbs the empty slice and draws `rho ∈ F`.

### Which checks consume which OOD points and values

The verifier consumes `endpoint0`, `endpoint1`, `y2`, and `(z₀, z₁, z₂)` in exactly two places, and nowhere else:

- **Opening claim batching (`batch_parts_and_horner_f5`, `f5w24_verify.rs:309–349, 392–393`).** Using powers `g[j] = gamma^j` (`0 ≤ j < 30`), the verifier forms eight batched scalars: `parts[0] = inactive`; `parts[1..=4] = ∑_{j=0}^{29} gamma^j · values[k, j]` for the four row-27 functionals; and `parts[5] = ∑_j gamma^j · endpoint0[j]`, `parts[6] = ∑_j gamma^j · endpoint1[j]`, and `parts[7] = ∑_j gamma^j · y2[j]`. Horner evaluation via `kappa_sum_f` (`f5w24_weights.rs:88–96`) combines all eight into the single scalar `claim = ∑_{k=0}^{7} kappa^k · parts[k]`.
- **Two-fold pairing and final 6-round sumcheck (`f5w24_one_tx.rs:237–254, 358–382, 562–573`, `f5w24_weights.rs:105–280`).** `finish_relation_round_f5` steps `claim` through `round0` at `alpha0` to obtain `claim0`, and through `round1` at `alpha1` to obtain `claim1`. In `final_sumcheck_checks_f5`, row `49` absorbs `claim1 || rhs2` to draw `lambda ∈ F`, rows `50` to `55` run six quadratic sumcheck rounds drawing `r[0..6] ∈ F`, and `PointWeightsF5W24::new(*p.point_alpha, &p.z)` followed by `at_table` (`f5w24_weights.rs:105–127, 220–246, 279`) evaluates the doubly folded dual weights of all eight linear functionals, placing circle evaluations at `z₀`, `z₁`, and `z₂` in `parts[5]`, `parts[6]`, and `parts[7]`, and combines them as `w_at = ∑_{k=0}^{7} kappa^k · parts[k]`. Line `378` checks `f_at · (w_at + lambda · q_at) == current`.

Three checks do **not** consume `z₀, z₁, z₂` or `endpoint0, endpoint1, y2`: `terminal_f5w24` (`f5w24_verify.rs:285`), the query-folding checks `joint_base_f5`, `line_sums_and_cubic_f5`, and `lhs1 == rhs1` (`f5w24_one_tx.rs:95–234, 556–561`), and the binary Merkle checks `merged_merkle_f5` (`f5w24_one_tx.rs:527–540, 575`). In particular, unlike Circle STARK DEEP-ALI or STIR, `F5H-A2T` forms **no DEEP quotients** `(W(x) − y_k)/(x − z_k)`; it checks the three OOD evaluations purely as three linear functionals `F₅, F₆, F₇` paired against the twice-folded batched codeword alongside `F₀..F₄`.

## 2. Out-of-domain sampling lemma and classification of bad events

Let `D₀ ⊂ C(M)` be the evaluation domain of size `n₀ = 4N = 2²⁶ = 67,108,864` partitioned into `N = 2²⁴` fibres of four points, and let `C₀ ⊂ F^{D₀}` be the 1,024-dimensional Circle STARK code over `F = F_{p⁵}`. For any received word `W_l ∈ F^{D₀}` and agreement threshold `T₀`, write `Agr(W_l, f) = |{x ∈ D₀ : W_l(x) = f(x)}|` and `L(W_l) = {f ∈ C₀ : Agr(W_l, f) ≥ T₀}`. For a `C`-tuple `W = (W_0, ..., W_{C-1}) ∈ (F^{D₀})^C`, write the joint close-candidate list as

```
Lambda(W) = { t = (t_0, ..., t_{C-1}) ∈ C₀^C : |{ x ∈ D₀ : ∀l, W_l(x) = t_l(x) }| ≥ T₀ }.
```

### Algebraic foundation and deterministic list caps (proved)

**Lemma 1 (Circle zero count and Johnson list caps, proved).** Let `p = 2³¹ − 1`, `F = M[X]/(X⁵ − X − 6)`, `n₀ = 2²⁶`, `d₀ = 1,024`, `T₀ = 288,359`, and `C ∈ {30, 36}`.
1. Because `p ≡ 3 (mod 4)` and `[F : M] = 5` is odd, `−1` is a non-square in `F`, so `1 + t² ≠ 0` on all of `F`. The rational map `φ(t) = ((1 − t²)/(1 + t²), 2t/(1 + t²))` bijects `F` onto `C(F) \ {(−1, 0)}` and bijects `F \ M` onto `C(F) \ C(M)`. Every nonzero `P ∈ C₀` vanishes at most `d₀ = 1,024` times on `C(F) \ {(−1, 0)}` (hence at most `1,024` times on `C(F) \ C(M)` and on `D₀`).
2. For every `W_l ∈ F^{D₀}`, `|L(W_l)| ≤ L₀ = 1,336`.
3. For every `W ∈ (F^{D₀})^C`, `|Lambda(W)| ≤ L₀ = 1,336`.

*Proof.*
For (1), the basis element of index `j = b₀ + 2k` (`b₀ ∈ {0, 1}`, `0 ≤ k ≤ 511`) is `y^{b₀} ∏_{m ∈ bits(k)} T_{2^m}(x)`. Under `(x, y) = φ(t)`, `y` has numerator degree `1` and denominator `1 + t²`, while `T_{2^m}(x)` has numerator degree `2^{m+1}` and denominator `(1 + t²)^{2^m}`. Multiplying `P(φ(t))` by `(1 + t²)⁵¹²` clears all denominators and gives `N_P(t) ∈ F[t]` of degree at most `(b₀ + 2k) + 2(512 − b₀ − k) = 1024 − b₀ ≤ 1,024`. Because `D₀ ⊂ φ(M)` has size `2²⁶` and the 1,024 basis elements are linearly independent on `D₀`, `P ≢ 0` implies `N_P ≢ 0`, so `N_P` has at most `1,024` roots in `F`.

For (2), let `L = |L(W_l)|`. For each `f ∈ L(W_l)`, choose a subset `A_f ⊆ {x ∈ D₀ : W_l(x) = f(x)}` of cardinality exactly `T₀`. For distinct `f, g ∈ L(W_l)`, part (1) gives `|A_f ∩ A_g| ≤ d₀`. Writing `m_x = |{f ∈ L(W_l) : x ∈ A_f}|`, Cauchy–Schwarz yields
`(L T₀)² = (∑_{x ∈ D₀} m_x)² ≤ n₀ ∑_{x ∈ D₀} m_x² = n₀ (∑_f |A_f| + ∑_{f ≠ g} |A_f ∩ A_g|) ≤ n₀ (L T₀ + L(L − 1) d₀)`.
Since `T₀² = 83,150,912,881 > 68,719,476,736 = n₀ d₀`, dividing by `L` gives `L ≤ ⌊n₀ (T₀ − d₀) / (T₀² − n₀ d₀)⌋ = 1,336` (exact check in [ood_bound.py](ood_bound.py): `1337 · (T₀² − n₀ d₀) > n₀ (T₀ − d₀)`).

For (3), assume for contradiction that `|Lambda(W)| ≥ 1,337`, and pick `S ⊆ Lambda(W)` with `|S| = 1,337`. For any two distinct tuples `t ≠ t' ∈ S`, the polynomial `P_{t,t'}(Z) = ∑_{l=0}^{C-1} Z^l (t_l − t'_l) ∈ C₀[Z]` is nonzero of degree at most `C − 1` and therefore has at most `C − 1` roots in `F`. Summing over all `C(1337, 2) = 893,116` unordered pairs excludes at most `893,116 · (C − 1)` nonzero values of `Z`: `25,900,364` for `C = 30` and `31,259,060` for `C = 36`, both strictly below `p = 2,147,483,647 < p⁵ − 1`. Hence there exists `Z* ∈ F \ {0}` separating all `1,337` tuples. For every `t ∈ S`, `∑_l (Z*)^l t_l ∈ C₀` agrees with the single received word `W_{Z*} = ∑_l (Z*)^l W_l` on every point where `t` jointly agrees with `W`, hence on at least `T₀` points. This produces `1,337` distinct elements of `L(W_{Z*})`, contradicting part (2). ∎

The identical Cauchy–Schwarz calculation for the first-folded code `C₁` (`n₁ = N = 2²⁴`, `d₁ = 255`, `T₁ = 72,090`) proves `|L(V)| ≤ L₁ = 1,311`.

### Out-of-domain sampling lemma (WHIR / STIR / DEEP-ALI form)

Let `a₅ = ⌈2²⁵⁶ / p⁵⌉ / 2²⁵⁶` be the maximum atom of `ordinary_sample_f` on a fresh 256-bit random-oracle output, let `p_rej = (p · ⌈2²⁵⁶ / p⁵⌉) / 2²⁵⁶ = 2⁻¹²⁴·⁰⁰⁰⁰⁰⁰` (exact check: `2²⁵⁶ mod p⁵ ≥ p`) be the exact single-attempt `M`-subfield rejection probability, and let `a_{5,ood} = a₅ / (1 − p_rej) = 2⁻¹⁵⁵·⁰⁰⁰⁰⁰⁰` be the conditional maximum atom on `F \ M`. Set `ε = 1,024 · a_{5,ood} = 2⁻¹⁴⁵·⁰⁰⁰⁰⁰⁰`.

**Lemma 2 (Out-of-domain sampling over `F \ M`, proved).** Fix committed words `W ∈ (F^{D₀})^C` before sampling `s` independent out-of-domain points `z₀, ..., z_{s-1} ∈ C(F) \ C(M)` via `sample_ood_f_one` (with `OOD_MAX_ATTEMPTS = 16`). Let `Lambda(W)` be the joint list of Lemma 1(3) and `L_l = L(W_l)` be the per-column lists of Lemma 1(2).
1. **Sampler exhaustion and equal-point rejection.** The probability that at least one of the `s` draws exhausts 16 counter attempts is at most `s · p_rej¹⁶` (`2⁻¹⁹⁸²·⁴¹⁵⁰³⁷` for `s = 3`). Conditioned on non-exhaustion, the probability that any two of the `s` draws coincide is at most `C(s, 2) · a_{5,ood}` (`2⁻¹⁵³·⁴¹⁵⁰³⁷` for `s = 3`).
2. **Simultaneous pairwise in-list separation (WHIR / STIR uniqueness event).**
   - On the joint list `Lambda(W)`, the probability that there exist distinct `t ≠ t' ∈ Lambda(W)` satisfying `t(z_k) = t'(z_k)` for all `k ∈ {0, ..., s − 1}` is at most `C(L₀, 2) · ε^s`.
   - On the `C` separate per-column lists `L₀, ..., L_{C-1}`, the probability that there exist `l ∈ {0, ..., C − 1}` and distinct `f ≠ g ∈ L_l` satisfying `f(z_k) = g(z_k)` for all `k ∈ {0, ..., s − 1}` is at most `C · C(L₀, 2) · ε^s`.
3. **Fixed-polynomial linear-in-`L₀` collision (DEEP-ALI event).** Fix any `t* ∈ C₀^C \ Lambda(W)` (or per-column `f*_l ∈ C₀ \ L_l`) before `(z₀, ..., z_{s-1})` are drawn.
   - The probability that some single `t ∈ Lambda(W)` satisfies `t(z_k) = t*(z_k)` for all `k ∈ {0, ..., s − 1}` is at most `L₀ · ε^s` (and across `C` per-column lists, at most `C · L₀ · ε^s`).
   - Even allowing a different `t^{(k)} ∈ Lambda(W)` at each draw `k`, the probability that for every `k` there exists `t^{(k)} ∈ Lambda(W)` with `t^{(k)}(z_k) = t*(z_k)` is at most `(L₀ · ε)^s` (and across `C` per-column lists, at most `C · (L₀ · ε)^s`).
   - By contrast, the probability that `t*` agrees with some element of `Lambda(W)` at **at least one** draw `k` is bounded by `s · L₀ · ε` (and across `C` per-column lists by `s · C · L₀ · ε`).

*Proof.* For each counter attempt `c ∈ {0, ..., 15}`, a fresh random-oracle output lands in any fixed target set `S ⊆ F \ M` with probability at most `|S| · a₅`, and lands in `M` with exact probability `p_rej`. Summing over the first accepting counter gives
`Pr[accepted draw lands in S] = ∑_{c=0}^{15} p_rej^c · Pr[try c lands in S] ≤ |S| · a₅ · (1 − p_rej¹⁶)/(1 − p_rej) < |S| · a_{5,ood}`.
Exhaustion on one draw requires all 16 independent tries to hit `M`, which has probability `p_rej¹⁶`, giving (1) by a union bound over `s` draws and `C(s, 2)` pairs. For (2), two distinct tuples `t ≠ t' ∈ Lambda(W)` differ in at least one column `l*`; by Lemma 1(1), `t_{l*} − t'_{l*}` has at most `1,024` zeros in `C(F) \ C(M)`, so `t(z_k) = t'(z_k)` holds with probability at most `ε = 1,024 · a_{5,ood}` at each independent draw `k`, hence with probability at most `ε^s` simultaneously across all `s` draws. Taking a union over `C(L₀, 2)` pairs in `Lambda(W)` (or `C · C(L₀, 2)` pairs across `L₀, ..., L_{C-1}`) gives (2). For (3), `t* ∉ Lambda(W)` implies `t* ≠ t` for every `t ∈ Lambda(W)`, so the same root bound gives `ε^s` per fixed `t` (unioning to `L₀ · ε^s`), `L₀ · ε` per single draw `k` (multiplying across `s` independent draws to `(L₀ · ε)^s`), and `s · L₀ · ε` for the union of single-draw events. ∎

### Which charge actually applies to `F5H-A2T`

The choice among parts (2) and (3) of Lemma 2 is dictated by what `F5H-A2T` actually checks:

1. **All three OOD claims are consumed jointly.** In `batch_parts_and_horner_f5` (`f5w24_verify.rs:309–349`) and `PointWeightsF5W24::at_table` (`f5w24_weights.rs:207–280`), the verifier checks `parts[5]`, `parts[6]`, and `parts[7]` simultaneously inside one `kappa`-batched linear functional. Given `t ∈ Lambda(W)` from the opening check, `JointFunctionalBinding` (`gamma` degree `C − 1`, `kappa` degree `7`, proven in Section 3) forces `t_l(z₀) = endpoint0[l]`, `t_l(z₁) = endpoint1[l]`, and `t_l(z₂) = y2[l]` for every column `l` simultaneously.
2. **There is no fixed pre-OOD polynomial `f* ∉ L_l`, and the additive union `3 · C · L₀ · ε` is the wrong formula.** Before `z₀` is drawn, the prover has sent only four linear evaluations per column (`r27`), which do not determine a 1,024-coefficient polynomial `f*`. Even in a DEEP-ALI counterfactual where a fixed `f* ∉ L_l` did exist before OOD, passing `F5H-A2T` requires `f*` to agree with an element of `L_l` at **all three** points `z₀, z₁, z₂` simultaneously (`C · L₀ · ε³ = 2⁻⁴¹⁹·⁷⁰⁹` for the same candidate, or `C · (L₀ · ε)³ = 2⁻³⁹⁸·⁹⁴²` for arbitrary candidates), rather than at a single draw. The conservative additive union `s · C · L₀ · ε` (`128.124` bits for `s = 3, C = 30`; `127.861` bits for `s = 3, C = 36`) moves in the wrong direction as `s` grows: adding a third or fourth OOD draw shrinks the set of accepting transcripts, yet `s · C · L₀ · ε` worsens from `129.709` bits (`s = 1`) to `128.709` (`s = 2`), `128.124` (`s = 3`), and `127.709` (`s = 4`).
3. **The real OOD event for list disambiguation is simultaneous pairwise collision, which conflicts with sequential sampling.** Separating pairs `{t, t'} ⊂ Lambda(W)` (or `{f, g} ⊂ L_l`) at a single draw `z₀` alone gives only `125.234` bits (joint list) or `120.327` bits (`C = 30` per-column), both below 128 bits. Achieving above 128 bits for pairwise OOD uniqueness therefore **requires** simultaneous multi-point separation (`s ≥ 2`: `270.234` bits joint / `265.327` bits 30-col for `s = 2`, and `415.234` / `410.327` bits for `s = 3`). Whether a Fiat–Shamir proof can actually claim that simultaneous bound depends on the sequential order of rows 27–29, analysed in Sections 4 and 5.

## 3. Pre-OOD list binding: what is proved and what is missing

In V2, pre-OOD list binding must establish the **Opening Extraction Implication**: whenever the verifier accepts an `F5H-A2T` proof (outside explicitly bounded collision, query, residual, and algebraic bad-challenge events), there exists a candidate tuple `t = (t_0, ..., t_{C-1}) ∈ Lambda(W)` determined by the pre-OOD Merkle commitments `(c1_root, c2_root)` such that `t_l` has M31 coefficients for every base column `l < 27`, `F_k(t_l) = Y_{k, l}` for all seven functional families `F₁..F₇` (the four row-27 semantic claims and the three OOD claims) and all `l`, and `F₀(batch_gamma(t)) = inactive`.

This obligation decomposes cleanly into three parts: two that follow directly from standard arguments and Lemma 1, and one V2-specific obstruction.

### What is proved here

1. **Merkle binding plus circle Johnson list size (`|Lambda(W)| ≤ 1,336`).** Under SHA-256 collision resistance (generic bound `N_S(N_S − 1)/2²⁵⁷` over all adversarial and verifier hashes), `(c1_root, c2_root)` fix the `C` received words `W ∈ (F^{D₀})^C` on all queried leaves (and across all `4N` points in an extractor reading the random-oracle log). Lemma 1 proves unconditionally that `|L(W_l)| ≤ 1,336` for every column `l` and `|Lambda(W)| ≤ 1,336` for the joint tuple list. Base-column M31 descent also holds immediately: for `l < 27`, `W_l` takes values in `M`, and any `t_l ∈ C₀` agreeing with `W_l` on `T₀ = 288,359 > 1,024` points of `D₀` must have coefficients in `M` by linear independence of the 1,024 circle basis functions over `M`.
2. **Masks, `theta`, and `JointFunctionalBinding` given `t ∈ Lambda(W)`.** Neither the mask column `D` nor the copy helpers `H1, H2` obstruct list binding, because they are ordinary `F`-valued codewords in `C₀` covered by Lemma 1(3), and `theta` enters only the semantic sumcheck before OOD. Once the two-fold opening extracts `t ∈ Lambda(W)` satisfying `final_message = fold_{alpha1}(fold_{alpha0}(batch_gamma(t)))`, the exact V2 analogue of `R1JointFunctionalBinding` and `R1TwoRoundPairing` (`proofs/foundations/core/R1ConcreteBinding.lean`) bounds the functional-discrepancy bad sets directly using `|Lambda(W)| ≤ 1,336`:
   - `gamma` functional bad set (7 functional families, degree `C − 1`): at most `1,336 · 7 · (C − 1)` nonzero roots, giving **136.951 bits** (`C = 30`) or **136.680 bits** (`C = 36`).
   - `kappa` functional bad set (degree `7`): at most `1,336 · 7 = 9,352` roots, giving **141.809 bits**.
   - `round0` and `round1` pairing comparison bad sets (degree `6` each): at most `1,336 · 6 = 8,016` roots each, giving **142.031 bits** per fold round.
   All four exceed 128 bits with more than 8.6 bits of margin.

### Exact isolated missing step: correlated agreement in `F = F_{p⁵}`

What remains unproved in pre-OOD list binding is the **two-fold extraction bridge** from the query matching set `M = {u ∈ [0, N) : fold_{alpha0}(batch_gamma(W))(u) = V(u) ∧ fold_{alpha1}(V)(u/4) = secondEncoder(f)(u/4)}` of size `|M| ≥ 72,090` back to `∃ t ∈ Lambda(W)` with `f = fold_{alpha1}(fold_{alpha0}(batch_gamma(t)))`. In `F5H-A2T` (just as in R1 `R1TwoFoldExtraction.lean`), that bridge requires three applications of Johnson-regime **correlated agreement** at multiplicity `m = 5` and rate `ρ = 2⁻¹⁶`:

1. `alpha1` (degree-3 curve on 4 channels of `V`, length `n₂ = 2²²`);
2. `alpha0` (degree-3 curve on 4 channels of `batch_gamma(W)`, length `n₁ = 2²⁴`);
3. `gamma` (degree `C − 1` curve on `C` columns of `W`, length `n₀ = 2²⁶`).

In R1 (`|E| = p⁸ ≈ 2²⁴⁸`, `n₀ = 2²⁰`, `m = 3`), the proved BCH+25 / `AspisWide.FactorBudgets` bad-challenge caps were `2⁴⁸·²⁶` for `gamma` and `2⁴³·⁰⁹` for `alpha0`, leaving roughly 200 bits over `E`. In V2, shrinking the field from `2²⁴⁸` to `|F| = p⁵ ≈ 2¹⁵⁵` while enlarging the domain by `64×` to `n₀ = 2²⁶` and raising `m` from `3` to `5` (`ℓ = (m + 1/2)/√ρ = 1,408`) pushes every currently proved Johnson-regime correlated-agreement bound far below 128 bits (exact rational figures from [ood_bound.py](ood_bound.py)):

| Correlated-agreement bound over `F = F_{p⁵}` (`n₀ = 2²⁶`, `ρ = 2⁻¹⁶`, `m = 5`) | `gamma` (`C = 30`, deg 29) | `gamma` (`C = 36`, deg 35) | `alpha0` (deg 3, `n₁ = 2²⁴`) | `alpha1` (deg 3, `n₂ = 2²²`) | Status |
|---|---:|---:|---:|---:|---|
| BCIKS (2020) Thm 1.6 / 6.2: `D · (m+½)⁷ / (3 ρ^{3/2}) · n · a₅` | **84.511** | **84.240** | **89.784** | **91.784** | Proved theorem (below 128) |
| BCH+25 / R1 `FactorBudgets`: `D · ℓ · ((2/3)ℓ⁴ρ + 1) · n · a₅` | **88.430** | **88.159** | **93.703** | **95.703** | Proved theorem (below 128) |
| BCH+25 at smallest Johnson multiplicity `m = 1` (`T₀ = 393,217`) | **97.802** | **97.531** | **103.075** | **105.075** | Proved theorem (below 128) |
| Unique-decoding-style toy `D · n · a₅` (not proved at Johnson bound) | **124.142** | **123.871** | 129.415 | 131.415 | Unproved at `m ≥ 1` (`gamma` still < 128) |

Two structural consequences follow. First, because `F5H-A2T` has no DEEP quotients, once correlated agreement for `(gamma, alpha0, alpha1)` holds, `TwoFoldExtraction` together with `JointFunctionalBinding` already extracts `t ∈ Lambda(W)` satisfying the four semantic claims `F₁..F₄` without using `z₀, z₁, z₂` for soundness at all (matching R1's `R1LiteralTerminalSpend.lean`). Second, closing pre-OOD list binding above 128 bits in `F = F_{p⁵}` cannot be done by importing R1's correlated-agreement theorems; it requires either a substantially sharper correlated-agreement theorem (reducing the current `m, ρ, n` factors by more than 40 bits, noting that even `D · n / |F|` fails for `gamma` at `D = 29`), a larger challenge field for opening batching and folding, or a smaller code domain `n₀`.

## 4. State-restoration and Fiat–Shamir per-hash-query charge

Under the Aspis security contract ([docs/SOUNDNESS.md](../SOUNDNESS.md), [SECURITY128.md](SECURITY128.md)), an adaptive adversary makes `Q` random-oracle queries to SHA-256 and submits `k ≥ 1` proofs, with verifier reads `v_S` per submission (`N_S = Q + v_S k`; for `F5H-A2T`, `v_S ≤ 1,216` proved in [ARITY.md](ARITY.md)). A row-by-row Fiat–Shamir bound has the form `Q · C_row + k · V + collision(N_S) + extractor_abort`, where `C_row` is the maximum single-query bad-event probability over all transcript rows.

### Counter-redraw analysis and domain separation (proved)

In `sample_ood_f_one` (`f5w24_verify.rs:76–94`), the prover cannot influence redraws:
1. **No prover-supplied counter.** The wire format (`f5w24_format.rs`) contains no counter byte; the verifier deterministically tests `counter = 0, 1, ..., 15` in ascending order and stops at the first `t ∉ M`.
2. **Exact domain separation.** Every SHA-256 input in `sample_ood_f_one` is length- and tag-disjoint from every other SHA-256 role in `F5H-A2T`: `H(absorbed || [1, counter])` and `H(absorbed || [2, counter])` have exact length `34` bytes with byte `32` equal to `1` or `2`; ordinary transcript sampling/advancing hashes `33` bytes (`[1]` / `[2]`); transcript absorption hashes `≥ 34` bytes with byte `32` equal to `0` (`639` bytes at rows `28–29`, `2,439` bytes at row `27`); `TranscriptF5::new` hashes `65` bytes; binary Merkle parents hash `66` bytes prefixed by `[0x52, 2]`; and salted leaves hash `114`, `194`, or `546` bytes prefixed by `[0x10, tag]`.
3. **Zero factor-of-16 loss.** Each candidate counter `c` evaluated by an adversary is a separate random-oracle query counted in `Q`, and on any single query `H(x || [1, c])`, the unconditional probability of landing in a fixed target `S ⊆ F \ M` is at most `|S| · a₅ < |S| · a_{5,ood}` (a prover who pays `2¹²⁴` queries to force `counter = 0` into `M` still receives a fresh uniform draw at `counter = 1`, spending two queries for one accepted point instead of one). On the verifier's own submission reads (`k · V`), the geometric sum in Lemma 2 proves the accepted draw hits `S` with probability strictly below `|S| · a_{5,ood}`. Neither `Q · C_row` nor `k · V` incurs a factor of `16`.

### Grinding over the transcript: row-by-row vs chain charging

For the **current sequential OOD schedule** (`r27 → z₀ → r28 → z₁ → r29 → z₂ → y2`):
- **Row-by-row Fiat–Shamir charging (`Q · C_row`).** If a proof defines an independent bad event at row `27` alone, single-draw pairwise collision has per-query probability `C(L₀, 2) · ε = 2⁻¹²⁵·²³⁴` (joint list) or `30 · C(L₀, 2) · ε = 2⁻¹²⁰·³²⁷` (30 per-column lists), both below 128 bits. A row-by-row single-draw linear event has per-query probability `L₀ · ε = 2⁻¹³⁴·⁶¹⁶` (joint) or `C · L₀ · ε = 2⁻¹²⁹·⁷⁰⁹` (`C = 30`) / `2⁻¹²⁹·⁴⁴⁶` (`C = 36`), while the per-submission sum over three rows gives `3 · C · L₀ · ε = 2⁻¹²⁸·¹²⁴` (`C = 30`) or `2⁻¹²⁷·⁸⁶¹` (`C = 36`).
- **Three-step chain charging (with joint list binding `|Lambda(W)| ≤ L₀`).** Records `r28` and `r29` have exact fixed length `5 + 30 · 20 = 605` bytes (`f5w24_format.rs:24–25, 84`) with zero free nonce bytes. Consequently, for any fixed row-27 query producing `z₀` and any pair `{t, t'} ⊂ Lambda(W)` colliding at `z₀`, the only row-28 payload consistent with both `t` and `t'` is `endpoint0 = t(z₀) = t'(z₀)`, which fixes `r28` uniquely and permits at most one draw of `z₁` for that pair; by the same argument, `r29 = t(z₁) = t'(z₁)` fixes `z₂` uniquely. Across `Q₀ ≤ Q` row-27 queries, the probability of any three-point pairwise collision in `Lambda(W)` therefore remains at most `Q · C(L₀, 2) · ε³ = Q · 2⁻⁴¹⁵·²³⁴`. However, this chain argument breaks down whenever joint list binding is absent, as shown next.

## 5. Adaptive prover attack on sequential OOD ordering

We actively tested the sequential OOD order (`r27 → z₀ → r28 → z₁ → r29 → z₂ → y2`) and all unchecked fields (`values[90..118]`, `inactive`) for adaptive strategies.

### Attack 1 (Counterexample to simultaneous 3-point bounds without joint list binding)

Suppose the soundness proof bounds only per-column Johnson lists `L₀, ..., L_{C-1}` (each of size `L₀ = 1,336`) rather than the joint list `Lambda(W)`. Then an adversary constructs `W = (W_0, ..., W_{C-1})` in which every column `W_l` lies within threshold `T₀` of `L₀` distinct codewords in `L_l` (on column-specific supports), yielding `L₀^{C-1} ≈ 2³⁰¹` valid combinations across the other `C − 1` columns.

1. **Stage 1 (Row 27, find one collision at `z₀`).** The adversary varies `r27` (or earlier transcript messages before row 27) until `z₀` yields a single colliding pair `f₀(z₀) = g₀(z₀)` (`f₀ ≠ g₀ ∈ L_{l*}`) in some column `l*`. Expected cost: `1 / (C · C(L₀, 2) · ε) = 2¹²⁰·³²⁷` SHA-256 queries (`C = 30`).
2. **Stage 2 (Row 28, hold `z₀` fixed and grind `r28` to hit `z₁`).** Fixing `endpoint0[l*] = f₀(z₀) = g₀(z₀)`, the adversary iterates over valid choices of `(endpoint0[l])_{l ≠ l*} ∈ ∏_{l ≠ l*} {h(z₀) : h ∈ L_l}`. Every choice produces a distinct valid 605-byte record `r28` and therefore draws a fresh, independent `z₁` while keeping `f₀` and `g₀` consistent with `endpoint0[l*]`. Expected cost to force `f₀(z₁) = g₀(z₁)`: `1 / ε = 2¹⁴⁵·⁰⁰⁰` queries.
3. **Stage 3 (Row 29, hold `z₀, z₁` fixed and grind `r29` to hit `z₂`).** Fixing `endpoint1[l*] = f₀(z₁) = g₀(z₁)` and iterating over `endpoint1[l]` for `l ≠ l*` forces `f₀(z₂) = g₀(z₂)` in another `1 / ε = 2¹⁴⁵·⁰⁰⁰` queries.

**Result (proved exact expected work in [ood_bound.py](ood_bound.py)).** In the per-column list model, sequential absorption of `r28` and `r29` reduces three-point pairwise collision from `2⁴¹⁰·³²⁷` queries to **`2¹⁴⁶·⁰⁰⁰` queries** (a 264.3-bit collapse). The identical stage-by-stage grinding cuts three-point same-candidate linear agreement from `2⁴¹⁹·⁷⁰⁹` to `2¹⁴⁶·⁰⁰⁰` queries, and cuts three-point arbitrary-candidate linear agreement from `2³⁹⁸·⁹⁴²` to **`2¹³⁵·⁶⁴⁰` queries** (`2¹³⁵·⁶³⁶` at `C = 36`). While these specific attack costs remain above `2¹²⁸`, they prove that the naive `2⁻⁴¹⁰` and `2⁻³⁹⁹` exponents are **false** under sequential OOD sampling unless joint list binding (`|Lambda(W)| ≤ L₀`) is proved.

### Other checked surfaces (no attack found)

- **`values[90..118]` (`extras[0..28]`) in `r27`.** Although `read_state_f5` (`f5w24_verify.rs:288–291`) checks only `values[119]` (`D` mask), all 30 entries of `values[90..120]` enter `parts[4]` in `batch_parts_and_horner_f5` (`:320–326`), so mutating them breaks `F₄(t_l) = values[90 + l]` at opening.
- **`inactive` in row 31 (`f5w24_verify.rs:379, 386`).** Although the verifier does not assert `inactive == 0` (unlike the honest prover at `f5w24_prover.rs:980`), `inactive` enters `parts[0]` (`f5w24_verify.rs:319`), so it is fixed to `F₀(batch_gamma(t))` by the opening check and cannot serve as a free grinding nonce for `kappa`.
- **Counter-redraw loop (`sample_ood_f_one`).** As proved in Section 4, the prover cannot select `counter` or gain an advantage by forcing `M`-subfield retries.

## 6. Exact per-query numbers and composed verdict

All figures below are exact rational outputs from [ood_bound.py](ood_bound.py) (`m = 5`, `T₀ = 288,359`, `L₀ = 1,336`, `T₁ = 72,090`, `L₁ = 1,311`, `SUPPORT = 72,089`, `17` distinct queries on `N = 2²⁴`).

### Non-OOD baseline terms (excluding unproved correlated agreement and hash collisions)

- Two-support 17-query term (`2 · C(72089, 17)/C(2²⁴, 17)`): **132.665354 bits** (conditional on list binding).
- Ten semantic sumcheck rounds (`270 a₅` sum / `27 a₅` single-round max): **146.923184 / 150.245112 bits** (proved local).
- Semantic batching (`theta` deg 32 / `z_eq` / `mu` deg 4 / `eta`): **150.000000 / 151.678072 / 153.000000 / 155.000000 bits** (proved local; `theta` deg 30 at `C = 36` is `150.093109`).
- Opening batching, local (`gamma` / `kappa` / two folds / `rho` two checks / `lambda` / 6 final rounds): **150.142019** (`C = 36`: `149.870717`) / **152.192645 / 151.415037 / 150.000000 / 155.000000 / 151.415037 bits** (proved local).
- Opening `JointFunctionalBinding` over `Lambda(W)` (`gamma` / `kappa` / `round0` / `round1`): **136.950960** (`C = 36`: `136.679658`) / **141.808941 / 142.031333 / 142.031333 bits** (proved given `t ∈ Lambda(W)`).
- Dual copy (all-133 linear-`L₀` / quadratic-`L₀²` union): **275.891021 / 265.507317 bits** (conditional on copy reduction).
- Semantic digest Poseidon2-24 (`d = 10, c = 10`, ideal generic collision scale `p⁵`): **155.000000 bits** (quadratic birthday term `N_P(N_P − 1)/(2 p¹⁰)`, separate from linear per-query terms).
- Illustrative 160-trial decoder bank: **134.650239 bits** (`C = 30`) / **134.396672 bits** (`C = 36`) (conditional on V2 extractor).
- Non-OOD composed sums (including 3-draw exhaustion `2⁻¹⁹⁸²·⁴¹⁵`): **132.665243 bits** (local), **132.586550 bits** (with `Lambda(W)` functional binding, `C = 30`; **132.572132** at `C = 36`), and **132.277137 bits** (adding the 160-trial bank, `C = 30`; **132.213363** at `C = 36`).

### Composed per-query totals across every OOD charge

| OOD event charge | OOD bits (`C = 30`) | Composed `max` / `sum` (`C = 30`, with func binding) | Composed `+ bank` (`C = 30`) | OOD bits (`C = 36`) | Composed `sum` (`C = 36`, with func binding) | Above 128 bits? |
|---|---:|---:|---:|---:|---:|---|
| Simultaneous 3-pt pairwise, joint `Lambda(W)` (exact WHIR uniqueness) | **415.234** | **132.665 / 132.587** | **132.277** | **415.234** | **132.572** | Yes (`+4.587` / `+4.572` bits) |
| Simultaneous 3-pt pairwise, `C` per-col lists | **410.327** | **132.665 / 132.587** | **132.277** | **410.064** | **132.572** | Yes (`+4.587` / `+4.572` bits) |
| Simultaneous 3-pt linear, same candidate (`C` cols) | **419.709** | **132.665 / 132.587** | **132.277** | **419.446** | **132.572** | Yes (`+4.587` / `+4.572` bits) |
| Simultaneous 3-pt linear, any candidate (`C` cols) | **398.942** | **132.665 / 132.587** | **132.277** | **398.679** | **132.572** | Yes (`+4.587` / `+4.572` bits) |
| Single-draw linear, 1 row (`C` cols, per-query `C_row`) | 129.709 | 129.709 / 129.525 | 129.485 | 129.446 | 129.290 | Yes (`+1.525` / `+1.290` bits) |
| Additive 3-draw linear union, joint `Lambda(W)` (`3 · L₀ · ε`) | 133.031 | 132.665 / 131.792 | 131.606 | 133.031 | 131.784 | Yes (`+3.792` / `+3.784` bits) |
| Additive 3-draw linear union, `C` cols (`3 · C · L₀ · ε`, `HARDEN.md` screen) | **128.124** | **128.124 / 128.060** | **128.046** | **127.861** | **127.807** | `C = 30`: `+0.060` (fragile); `C = 36`: **No (`−0.193`)** |
| Single-draw pairwise, joint `Lambda(W)` | **125.234** | **125.234 / 125.225** | **125.223** | **125.234** | **125.225** | **No (`−2.775` bits)** |
| Single-draw pairwise, `C` per-col lists | **120.327** | **120.327 / 120.326** | **120.326** | **120.064** | **120.063** | **No (`−7.674` / `−7.937` bits)** |

### Verdict

1. **OOD step alone (conditional on pre-OOD list binding):** **Above 128 bits by `+4.587` bits** (`132.587` bits composed at `C = 30`, `132.277` with the 160-trial decoder bank; `132.572` at `C = 36`) under the exact simultaneous three-point check that `F5H-A2T` enforces, **provided** the three draws are reordered to sample simultaneously from one state (or proved via a three-step chain analysis with joint list binding). Under the artificial additive union `3 · C · L₀ · ε`, `C = 30` has only `+0.060` bits of margin (`128.060` composed) and `C = 36` fails (`127.807`). Under a naive row-by-row single-draw pairwise charge, both `C = 30` (`120.326` / `125.225`) and `C = 36` (`120.063` / `125.225`) fail.
2. **Overall V2 soundness:** Pre-OOD list binding fails to close above 128 bits under every currently proved Johnson-regime correlated-agreement theorem in `F = F_{p⁵}` (84.5 to 95.7 bits for `gamma`, `alpha0`, `alpha1`), leaving the full security target unestablished alongside the remaining obligations in Section 8.

## 7. Smallest fix and cost comparison (`F5H-A2T` vs `F5H-A4T`)

From [ARITY.md](ARITY.md) (measured peak fee-37 SPL withdrawal, strict `1,299,999`-CU limit, `COLS = 30`), `F5H-A4T` (4-ary, trimmed) uses **73,458 bytes** and **1,164,782 CU** (**135,218 CU** headroom; `134,658` CU on rollover), while `F5H-A2T` (binary, trimmed) uses **57,842 bytes** and **1,241,977 CU** (**58,023 CU** headroom; `52,044` CU on rollover; ~`47,000` CU worst-case 1,030-parent separation).

1. **Recommended smallest fix for the OOD step: simultaneous 3-point reordering.** Absorb `r27` once (`absorbed_27`), draw all three points `(z₀, z₁, z₂)` atomically from `absorbed_27` with domain-separated tags `[1, draw_idx, counter]` (`draw_idx ∈ {0, 1, 2}`, advancing `state` once with `[2, c₀, c₁, c₂]` after confirming pairwise distinctness), and then transmit `endpoint0 || endpoint1 || y2` together as one 1,800-byte block absorbed at row `30` before drawing `gamma`. This eliminates Attack 1 completely, turns `(z₀, z₁, z₂)` into one atomic macro-challenge in row-by-row Fiat–Shamir (`415.234` bits joint pairwise, `410.327` bits 30-col pairwise, `398.942` bits any-candidate linear), preserves the exact zero-knowledge observation matrices, and costs **−10 proof bytes** (removing the two 5-byte headers of `r28` and `r29`) and **−200 to −400 CU (estimated)** (two fewer SHA-256 `absorb` calls). **Both `F5H-A2T` and `F5H-A4T` afford it because it is strictly cheaper.**
2. **Proof-level zero-cost fallback if an additive union were ever retained: reduce proof multiplicity `m` from `5` to `2` or `3`.** Changing `m` in the security analysis requires **0 proof bytes and 0 CU** (exact sweep in [ood_bound.py](ood_bound.py)): at `m = 3` (`T₀ = 305,835`, `L₀ = 824`, `SUPPORT = 76,458`), 17 queries still give `131.222` bits while the additive union rises to `128.822` bits (`C = 30`) and `128.559` bits (`C = 36`); at `m = 2` (`L₀ = 567`), 17 queries give `129.530` bits and the additive union rises to `129.361` bits (`C = 30`) and `129.098` bits (`C = 36`).
3. **Why a fourth OOD draw is the wrong fix.** Adding a fourth draw `z₃` costs an estimated **+15,000 CU** (`+7,341` CU measured in `PointWeights` from [QUINTIC.md](QUINTIC.md), `~+6,165` CU for 30-column `gamma` batching, `~+1,500` CU for one counter-redraw draw and inversion) and **+600 to +605 proof bytes** (`+720` B at `C = 36`). Both `F5H-A4T` and `F5H-A2T` could fit +15,000 CU, but under the additive union `4 · C · L₀ · ε` a fourth draw makes the bound **worse**, dropping even `C = 30` below 128 bits (`127.709` bits; `127.446` at `C = 36`), whereas under simultaneous charging three draws already exceed 398 bits.
4. **An 18th query.** Adding an 18th query on `N = 2²⁴` raises the two-support query term from `132.665` to `140.528` bits (or enables `m = 1`, `L₀ = 306`, giving `132.473` query bits and `130.251` / `129.988` additive OOD bits), at an estimated cost of `+2,700` bytes and `+25,000` to `+35,000` CU on binary `F5H-A2T` (tight on `F5H-A2T`'s ~`47,000`-CU worst-case headroom) versus roughly `+1,800` bytes and `+15,000` to `+20,000` CU on 4-ary `F5H-A4T` (easily affordable inside `135,218` CU headroom). It still leaves the 84–96 bit correlated-agreement gap open.

## 8. Open obligations and reproduction

Establishing more than 128 bits of classical security without grinding for Aspis V2 still requires closing: (1) Johnson-regime correlated agreement for `(gamma, alpha0, alpha1)` above 128 bits (the exact missing step of pre-OOD list binding, obstructed at 84–96 bits under proved theorems in `F = F_{p⁵}` at `n₀ = 2²⁶`), (2) an effective V2 extractor with concrete running time and abort budget, (3) shared-oracle adaptive Fiat–Shamir transport (simplified by the simultaneous OOD reordering in Section 7), (4) accepted-run source refinement from the Rust verifier to the model, (5) a uniform rank-drop probability bound and adaptive zero-knowledge simulation beyond the fixed-challenge rank guards, and (6) an assessment of SHA-256 tree collision resistance above `2¹²⁸`.

To reproduce every exact rational figure and assertion in this document from the repository root:

```sh
python3 docs/v2-128/ood_bound.py
```

To verify the `F5H-A2T` verifier line citations on a clean local reconstruction from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`:

```sh
bash docs/v2-128/prepare_arity.sh /unused/path/f5h-a2t a2t
```
