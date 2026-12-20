# Independent Referee Audit of Lean Pass 10

## Executive summary

I audited all 37 new Lean 4.32.0 modules in Pass 10 (`docs/v2-128/lean/P10/*.lean`), confirmed zero edits to Passes 1 through 9, and verified all 266 file digests in `docs/v2-128/lean/P10.sha256`. I checked every Pass 10 claim directly against [REFEREE-LEAN-P9.md](REFEREE-LEAN-P9.md), the analytical documents [PROOF128.md](PROOF128.md) and [ZK128.md](ZK128.md), and the V2 Rust source overlays (`bincu_gaff.py`, `domain2_scale.py`, `f5w24_statement.py`, `f5h_settlement.py`, `v2_zkfix_seed.py`, and `v2_zkfix_reject.py`), without relying on the classifications in [LEAN-P10.md](LEAN-P10.md). I independently recompiled all 264 targets in the Pass 10 dependency closure (225 local imports, all 37 Pass 10 modules, `Sound/FreshCampaign.lean`, and `Referee/SoundGeometry.lean`) sequentially one file at a time (`lake env lean -j1 -M6144`) into a clean object cache, followed by 10 new joint-satisfiability and boundary probes in [Referee/P10Probe.lean](lean/Referee/P10Probe.lean). Every target exited with status `0`, zero swaps, zero `sorry`, and `#print axioms` output restricted to subsets of `[propext, Classical.choice, Quot.sound]`.

Pass 10 makes concrete mathematical progress across all three workstreams. On campaign privacy, `Campaign.Seeded.many` (`P10/Groups.lean` through `P10/Calls.lean`) resolves Pass 9's `Split.incompatible` obstruction by keeping the master seed and all 200 private derivation seeds on the hidden label side, replacing the 80 derivation words with ones in an auxiliary zero-free observation, and proving a genuinely adaptive campaign comparison that retains the private derivation cache across payments. On soundness (F5), `Online.checked` and `Online.byteOracle` (`P10/Clock.lean` through `P10/Sequential.lean`) derive `Read` and `ordered` from recorded sequential producer transitions and issued reservation streams instead of assuming `readsProof`, add forward byte serialisation for the 2,037-byte public input (`P10/Public.lean`), and add relational checks for all three Merkle sibling areas and all five geometry inverse hints per query (`P10/Merkle.lean`, `P10/Wire.lean`). On publication (F9), `Base.fromThree` and `Base.products` (`P10/Circle.lean` through `P10/Products.lean`) construct all four multivariate polynomials with proved degree bounds (`15,870`, `54,176`, `8,192`, and `106,845`), prove invariance under arbitrary permutations between reverse-first-occurrence order and the chosen query enumeration, and reduce the entire publication bound to three concrete finite-field minor certificates (`119`, `209`, and `91`, totalling `66,123` scalar products).

On the key privacy question, the binding `2176 a` term inside `L` (which limits the Pass 10 bound to `123.9084` bits at `n = k = p = 2^20, q = 2^96`) does **not** come from modular-reduction bias or bounded retries in the private `F` mask sampler. The private `F` mask sampler in `v2_zkfix_reject.py` already runs two-try exact rejection sampling below `U - R`, contributing only `24,576 · (r/U)^2 ≈ 2^(-221.1565)` per proof (`201.1565` bits across `2^20` proofs). Instead, `a = ⌈2^256 / f⌉ / 2^256 ≈ 1/f ≈ 2^(-155)` is the maximum point mass of a single public Fiat-Shamir challenge drawn in `F`, and `2176 a = 8 × (2 + 270) a` is an eight-attempt union bound over two public-challenge bad events (`det(g_27, g_28) = 0` at `2a` and `det(R + η V) = 0` at `270a` in `P7/Sampling.lean`). Replacing 256-bit reduction modulo `f` with 512-bit reduction or exact unbounded rejection sampling changes `a` by only `3.94 × 10^-31` relative and leaves the combined bound fixed at `123.9084` bits to 30 decimal digits. Two zero-byte, zero-verifier-CU fixes lift the combined bound above 128 bits at `n = 2^20`: pure proof tightening (geometric retry factor `1.0653` plus conditioning `270a` on the `η`-independent `D`-rank event) reaches `130.3594` bits with zero code changes, while a five-line prover-only change in `ranks_joint_g` (splitting spare `D` into its own elimination group plus checking `det(g_27, g_28) ≠ 0`) eliminates `2176 a` completely and reaches `132.3561` bits with zero extra proof bytes, zero verifier changes, and negligible prover cost.

Target not yet established. Classical security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU remains open across the unclosed obligations listed in Section 7.2, namely eliminating or tightening `2176 a` in the campaign privacy bound, restoring full oracle consistency for the `100,665,232` leaf, parent, and transcript calls with online payloads and shared-cache continuation, deriving `Recorded` and `Nodes` from a standalone deterministic verifier function, certifying the three concrete F9 minors (`119`, `209`, `91`), closing F6 extraction cost metering, unifying the Lean 4.36 ArkLib BCH+25 discharge with Lean 4.32, constructing concrete `Geometry`/`Codes D`, proving Poseidon2 spend semantics, accounting for the SHA-256 collision margin, and proving source-to-model refinement.

---

## 1. Audit of Campaign Privacy (`P10/Groups` through `P10/Retained`)

### 1.1 Seed-grouped comparison, exact arithmetic, and crossings

In `P10/Groups.lean:13-45`, `Schedule.Group` partitions the private derivation keys into `200` protecting pairs (`80` original derivations, `16` private `0x7e`/`0x7f` tags, `24` tree salt streams covering all `24 · 2^21` salt derivations via their shared tree seeds, `40` further seed keys, and `40` expansion streams covering all `522,672` expansion blocks). Every protecting coordinate is proved hidden (`concealed : hide (position g)`, `Groups.lean:35-45`), and every active call in `privatePart` contains `w (position g)` at `readField k g` (`protectedKey`, `Groups.lean:80-98`). In `P10/Split.lean:23-85`, `Observer.sanitise` replaces the 80 words of `PrivateDraws.Row` with `1`, `Observer.unchanged` proves equality with the original observation whenever those 80 words are nonzero, and `Schedule.batch` keeps all `151,520,064` words on the random `Labels` side. This cleanly removes Pass 9's `Split.incompatible` artefact without assuming 200 independent master seeds.

Let `p = 2^31 - 1`, `f = p^5 = 45,671,926,060,252,476,630,107,084,286,792,841,360,213,803,007`, `U = 2^256`, `r = U mod f = 381,116,250,383,543,610,507,298,442,165,971,595,567,872`, `a = ⌈U/f⌉ / U = 2,535,301,206,359,416,914,826,800,145,153 / 2^256`, and `B = 151,520,064`. For campaign counts `(n, q, k, p₀)`, `P10/Numerics.lean:11-14` defines `R = q + 1369 k + 2^28 (p₀ + n)`, `L = 8(3/U + 29595/2^496) + 24576(r/U)^2 + 2176 a`, and

$$D(n, q, k, p_0) = \min\left\{1,\; n\left(\frac{B^2 + 200(1 + R)}{U} + L\right)\right\}.$$

I recomputed every quantity independently in exact rational arithmetic (`fractions.Fraction`) at the owner's proposed campaign parameters `n = k = p₀ = 2^20`, `q = 2^96`:

| Quantity | Exact rational / rounded value | Rounded `-log₂` (bits) | Match with `P10/Numerics.lean` |
|---|---:|---:|---|
| `R` | `79,228,162,514,264,900,544,932,872,192` | — | Exact |
| Oracle part `n(B^2 + 200(1 + R))/U` | `1.434929627469 × 10^-40` | `132.356144` | Exact (`< dy 132`) |
| Sampling + publication `n L` | `4.995851002627 × 10^-38` | `123.912537` | Exact (`> dy 124`) |
| Combined `D(2^20, 2^96, 2^20, 2^20)` | `5.010200298901 × 10^-38` | `123.908399` | Exact numerator/denominator match |
| Crossing `D(61504, 2^96, 2^20, 2^20)` | `2.938722223460 × 10^-39` | `128.000007` | Exact (`< dy 128`) |
| Crossing `D(61505, 2^96, 2^20, 2^20)` | `2.938770006040 × 10^-39` | `127.999983` | Exact (`> dy 128`) |
| Crossing `D(61504, 2^96, 0, 0)` | `2.938722223460 × 10^-39` | `128.000007` | Exact (`< dy 128`) |
| Crossing `61680 · L` vs `61681 · L` | `2.938691 × 10^-39` vs `2.938739 × 10^-39` | `128.000022` vs `127.999999` | Exact |

The exact fraction proved in `Seeded.evaluation` (`P10/Numerics.lean:34-39`) matches my independent rational reduction identically, and `Seeded.largest` (`P10/Numerics.lean:49-55`) correctly establishes `D(n, 2^96, 2^20, 2^20) ≤ 2^-128 ↔ n ≤ 61,504`.

### 1.2 Adaptivity, retained cache, and scope of the 151,520,064-slot schedule

The comparison in `Campaign.Seeded.many` (`P10/Calls.lean:48-53`) is **genuinely adaptive** and **retains the private derivation cache across payments**. The interaction tree `Calls` (`Calls.lean:27-30`, compiled to `Secret.Play` in `Adaptive.lean:12-18`) lets the adversary select every next oracle key `k` or every next payment request `c : Request Z` (including its public input, statement, valid trace, and continuation) as an arbitrary function of all previous oracle answers and payment outputs. In `Secret.real` (`Shared.lean:19-23`), each payment updates the oracle state via `resume pad h b w`, whose `base` is `extended h b w` and whose `prior` appends the payment's private keys, so every subsequent `.ask` and `.pay` reads from the accumulated cache. The backward hybrid proof (`Secret.erase`, `Shared.lean:41-68`) fixes future payment tapes via `suffix` (`Adaptive.lean:45-48`) and bounds each call against all earlier and later requests (`a + q + (n - 1) m ≤ R`). `Campaign.Seeded.many` further allows an arbitrary finite mixture `μ : PMF A` over both initial background oracles and adaptive strategies.

However, `Campaign.Seeded.many` does **not** cover the full `151,520,064`-slot schedule or oracle-consistent published Merkle and transcript paths, and each payment request still takes pre-supplied fixed inputs:

1. **Omission of all `100,665,232` leaf, parent, and transcript calls:** In `P10/Groups.lean:76-78`, `privatePart` defines `input i x := if savedSlot i then none else (program p d b f).input i x`. By `P9/Visible.lean:14-15`, `savedSlot` consists of all `24 · (2 · 2^21 - 1) = 100,663,272` leaf and parent hash slots plus all `8 · 245 = 1,960` transcript hash slots (`100,665,232` slots in total, leaving `50,854,832` active private-derivation slots and `376` unused padding slots). Those `100,665,232` calls never enter `extended h b w`; instead, `Schedule.batch` reads independent tape positions `x ∘ treeSlot` and `alloc x`. Consequently, in `Secret.real`, an attacker who queries the oracle on a published leaf preimage, a published parent pair, or a published transcript state receives an unprogrammed `base` answer that need not match the published Merkle root or transcript digest. In [Referee/P10Probe.lean](lean/Referee/P10Probe.lean), `privacy_200_groups_and_privatePart_scope_probe` formally exhibits this exact split on a concrete leaf slot.
2. **Pre-supplied fixed inputs per payment:** Inside `Request Z` (`Calls.lean:16-21`), the caller supplies fixed `Forest.Payload`, `Fin 8 → Schedule.Frames`, `Trial.Family s D`, and `view` rather than generating leaf payloads, proof frames, derived claims, and stopping counters online from earlier oracle outputs. The parameters `k` and `p₀` enter solely as read-budget allowances (`r ≤ q + 1369 k + 2^28 p₀ + (2^28 - B) n`), not from a transaction or verifier model.
3. **Separate single-call retained comparison (`P10/Retained.lean`):** `Schedule.groupedAfter` (`Retained.lean:108-115`) runs the full `151,520,064`-slot `Schedule.program` and retains all public leaf, parent, and transcript entries in the post-call oracle `programmed h s`, proving distance `(B(B + h) + 200 s) / U`. That theorem applies to a single call only, exposes all expander, tree, and transcript tape entries to the continuation (without a payment simulator), and still charges `B · h / U` against prior queries `h` (because `programmed` aborts on any overlap between a saved public key and `h.prior`), which would exceed `2^-128` across `n = 2^20` payments at `q = 2^96` (`2^20 · B · 2^96 / 2^256 ≈ 2^-112.8`).

---

## 2. Key Question: Exact Origin of `2176 a` and Cheapest Fix Above 128 Bits

### 2.1 Exact origin of `2176 a` in Lean and in the real V2 prover

Inspecting `docs/v2-128/v2_zkfix_reject.py`, `docs/v2-128/v2_zkfix_seed.py`, `docs/v2-128/ZK128.md`, `docs/v2-128/bincu_gaff.py`, `docs/v2-128/lean/P7/Sampling.lean`, and `docs/v2-128/lean/P5/Basis.lean` establishes that **`2176 a` is neither modular-reduction statistical distance of the private `F` sampler nor loose bounding of a private rejection sampler**.

First, inspect the private `F` mask sampler in the real prover. In `v2_zkfix_reject.py:99-161`, `derive_f5_column` calls `sample_f_uniform_row` and `try_sample_f_uniform` on every row of `D`, `H₁`, and `H₂` (`3 × 1,024 = 3,072` rows per attempt). Each draw compares the 256-bit little-endian SHA-256 digest against the exact multiple `U - R = ⌊2^256 / f⌋ · f` (`UNIFORM_F_LIMIT_LE_U64`), retries once on the 37-byte input `col_seed ∥ LE32(row) ∥ 0x01`, and returns `Err(Error::Semantic)` on two rejections. Conditional on acceptance, every private `F` mask draw is **exactly uniform on `F`** with zero modular bias. Its entire contribution to `L` is the double-rejection term `8 × 3,072 × (r/U)^2 = 24,576 · (r/U)^2 ≈ 2.662370 × 10^-67` (`221.1565` bits per proof, or `201.1565` bits summed across `2^20` proofs). The older unpatched modular-reduction statistical distance `d = r(f - r)/(f U) ≈ 2^-117.87` (`2,655 d ≈ 2^-106.50` per proof, `ZK128.md:187-196`) was already removed by `v2_zkfix_reject.py` and does not appear in `L`.

Second, trace `2176 a = 8 × (2 + 270) a` in `P7/Sampling.lean:38-88`, `P5/Basis.lean:67-98`, and `ZK128.md:103-116`:

1. **`a = ⌈2^256 / f⌉ / 2^256 ≈ 1/f ≈ 2^(-155.000000003)`** is the **maximum point mass of a single public Fiat-Shamir challenge drawn in `F`** (obtained by reducing a 256-bit transcript digest modulo `f`). Its relative excess over exact uniform `1/f` is `a f - 1 ≈ 3.944272 × 10^-31 ≈ 2^(-101.000012)`.
2. **`2a` (`basis` in `P7/Sampling.lean:39`, `P5/Basis.lean:79-83`, `ZK128.md:80, 111`):** In row 30, the verifier samples independent `G`-batching challenges `g[27], g[28] ∈ G = F[Y]/(Y^2 + 1)` (`bincu_gaff.py:946-955`). The simulation argument requires `(g[27], g[28])` to form an `F`-basis of `G` (`det ≠ 0`). Because the real prover (`bincu_gaff.py:2582-2585`) does not check `det(g[27], g[28]) ≠ 0`, `P5/Basis.lean:67-83` bounds `Pr[det = 0] ≤ Pr[g[27].lo = 0] + Pr[g[28].hi = …] ≤ 2a` (the exact probability for independent `F`-draws is `a + a^2`, so `2a` also includes a factor-2 slack).
3. **`270a` (`fresh` and `pencil` in `P7/Sampling.lean:40-60`, `ZK128.md:105-115`):** The real prover's guard `hiding_rank_f5` (`bincu_gaff.py:2108-2110, 2252-2399`) checks only `rank O[S, D'] = rank O[S] + 1` and `rank O[S, D', K] = rank O[S, D']` on the **joint** `520 × 3,072` matrix `O` over `(H₁, H₂, D)`. On a rare draw where `D`'s own 744 spare entries `S_D` fail to span `O_D(ker T)` alone (so `rank O_D[S_D] < 319`), the joint guard can still pass because spare entries of `H₁` and `H₂` help cancel `D'`. Changing helper padding then perturbs the payment sumcheck by `η · V`, where `η ∈ F` is the row-16 challenge and `V` is a `270 × 270` matrix over `F` that depends on the base trace completion (`ZK128.md:113`). The map from the 270 kernel directions to the 270 positive-degree sumcheck coefficients becomes `R + η V` (`R` invertible), whose determinant has at most `270` roots in `F`. Charging `Pr[det(R + η V) = 0] ≤ 270 a` unconditionally over all passing attempts avoids conditioning on `rank O_D[S_D] < 319`, even though whenever `S_D` cancels `ker T` alone, `V = 0` and `R + η V = R` is invertible for every `η`.
4. **`× 8` (`retry_bound` in `P7/Sampling.lean:82-84`):** Because `retry_bound` bounds the retry failure probability `r` loosely by `1` instead of summing the geometric weights `∑_{i=0}^7 r^i = (1 - r^8)/(1 - r) ≈ 1.065293` (with `r ≤ 612,911 / 10,000,000`), it multiplies `272 a` by `8` to obtain `2176 a`.

Thus `2176 a` is a **compound of implemented-guard structure (`hiding_rank_f5` not enforcing `D`-only cancellation or `det(g[27], g[28]) ≠ 0`) and proof slack (`8×` instead of `1.0653×`, unconditional `270a` instead of conditioning on `O_D` rank drop, and `2a` instead of `a + a^2`)**, evaluated at the field-size atom `a ≈ 1/f`.

### 2.2 Counterfactuals: 512-bit modular reduction and exact unbounded rejection sampling

Because `a = ⌈2^256 / f⌉ / 2^256`, `a_512 = ⌈2^512 / f⌉ / 2^512`, and exact uniform `1/f` agree to `30` significant decimal digits (`a f - 1 ≈ 2^(-101.000012)`), replacing 256-bit reduction modulo `f` by either 512-bit reduction (two domain-separated digests) or exact unbounded rejection sampling leaves `2176 a` and the combined campaign bound **completely unchanged** (zero bits gained). In [Referee/P10Probe.lean](lean/Referee/P10Probe.lean), `privacy_numerics_and_exact_uniform_counterfactual_probe` proves directly in Lean that `2^20 · (2176 / orderF) > 2^-124`.

| Modification / analysis option (at `n = k = p₀ = 2^20`, `q = 2^96`) | Per-proof publication term | `n · L` (`-log₂` bits) | Combined (`-log₂` bits) | Changes proof bytes / verifier / CU? |
|---|---:|---:|---:|---|
| Current Pass 10 bound (`8 × 272 a`) | `4.764415 × 10^-44` | `123.9125` | `123.9084` | None (baseline) |
| 512-bit digest mod `f` (`8 × 272 a_512`) | `4.764415 × 10^-44` | `123.9125` | `123.9084` | Private sampler: prover only; public challenges: breaks verifier/CU |
| Exact unbounded rejection (`8 × 272 / f`) | `4.764415 × 10^-44` | `123.9125` | `123.9084` | Private sampler: prover only; public challenges: breaks verifier/CU |
| Proof-only: geometric retry factor only (`1.0653 × 272 a`) | `6.344382 × 10^-45` | `126.8213` | `126.7905` | None (still below 128 bits) |
| Proof-only: `8 × (2a + δ_D · 270 a)` without geometric factor | `3.249123 × 10^-45` | `127.7868` | `127.7272` | None (still below 128 bits) |
| **Proof-only: geometric `1.0653 × (a + a^2 + δ_D · 270 a)`** | `4.094270 × 10^-46` | `130.7755` | **`130.3594`** | **None (0 bytes, 0 verifier/CU, 0 prover cost)** |
| Prover-only: 4-group `D`-guard only (keeps `8 × 2a = 16 a`) | `3.503246 × 10^-46` | `131.0000` | **`130.5243`** | **0 bytes, 0 verifier/CU, ~0 ms prover** |
| **Prover-only: 4-group `D`-guard + `det(g[27], g[28]) ≠ 0` (`0 a`)** | `0` (`L_rej` only) | `201.1565` | **`132.3561`** | **0 bytes, 0 verifier/CU, ~0 ms prover** |

### 2.3 Recommended cheapest change above 128 bits at `n = 2^20`

Note first one subtle trap to avoid: the prover must **not** test `det(R + η V) ≠ 0` directly and retry on failure, because `V` depends on the base trace completion (`ZK128.md:113`), which would make the retry decision witness-dependent.

Instead, two clean witness-independent paths cross `128` bits at `n = k = p₀ = 2^20, q = 2^96` with **zero proof bytes** (`65,372` B unchanged), **zero verifier or SBF changes**, and **zero CU change**:

1. **Cheapest protocol-preserving code change (recommended):** In `ranks_joint_g` (`bincu_gaff.py:2386-2398`, `f5w24_rank.rs`), split spare class `0` into two classes so `eliminate_groups_flat_f5` runs four column groups `[S_D, D', S_H, K_H]` on the exact same `520 × 3,072` matrix (group `0`: 744 spare `D` columns; group `1`: 280 selected `D'` columns; group `2`: 1,634 inactive `H₁, H₂` columns; group `3`: 414 active `H₁, H₂` columns), and check `r[1] == r[0] + 1 && r[3] == r[2]` together with the two-multiplication basis check `g[27].lo * g[28].hi != g[27].hi * g[28].lo`. Because the individual `W(H₁)` and `W(H₂)` rows vanish identically on `D`'s columns, `r[1] == r[0] + 1` enforces `rank O_D[S_D, D'] = rank O_D[S_D] + 1` on `D` alone for the actual batching scalar `g[29]`: every `ΔD' ∈ ker T` is cancelled by `S_D` alone with `ΔH₁ = ΔH₂ = 0`, forcing `V = 0` and eliminating `270a` completely, while `r[3] == r[2]` together with `r[1] == r[0] + 1` implies `O(K_H) ⊆ im(O[S])` because `T(D)` vanishes on `K_H ∪ S`, and the basis check eliminates `2a` completely. Both checks depend solely on public challenges, add roughly five lines of prover-only Rust with essentially zero extra runtime (same matrix elimination), and lift the combined bound at `n = 2^20` from `123.9084` bits to **`132.3561` bits** (staying below `2^-128` up to `n = 21,474,836 ≈ 2^24.36` payments at `q = 2^96`).
2. **Zero-code-change alternative (pure Lean proof tightening):** If no prover edit is wanted, replace the factor `8` in `retry_bound` with the geometric sum `(1 - r^8)/(1 - r) ≤ 1.065293`, replace `2a` with `a + a^2`, and condition `270a` on the `η`-independent public event `E_D = {rank O_D[S_D, D'] ≠ rank O_D[S_D] + 1}` (since `η` is drawn independently of `(x, t, g, κ, α, β, queries)` in `Trial.Pool`, `Pr[E_D ∧ det(R + η V) = 0] ≤ Pr[E_D] · 270 a ≤ 0.0612911 · 270 a`). This lifts the combined bound to **`130.3594` bits** (`130.2990` bits keeping `2a`) with zero code changes.

Both options require certifying the `319 × 319` `D`-minor (`ZK128.md:58`, degree `70,386`) in Lean to bound `Pr[E_D] ≤ δ_D` for the liveness or conditioning step, whereas Pass 9 and Pass 10 currently certify only the `91 × 91` `maskW` projection.

---

## 3. Audit of F5: Derived `Read` and `ordered`, Public Bytes, and Merkle/Hint Checks

### 3.1 Genuine derivation of `Read` and `ordered` from recorded transitions

Pass 10 genuinely removes `readsProof` (that is, `Read ∧ ordered`) as an assumption in `Online.wireFailure` (`P10/Sequential.lean:79-89`) and `Online.byteOracle` (`P10/Sequential.lean:91-100`):

1. `Run.Steps` (`P10/Clock.lean:25-31`) inductively records a list `l : List (Fin Q)` of original state producers (`producerAt e t a`) linked by `previousState (key t a) = l.head?.map (output t)` with a strictly increasing clock `tick i k = 10 * i.ctorIdx + k + 1` at active absorptions and non-decreasing clock on advances. `Run.Recorded` (`Clock.lean:83-86`) requires `Steps`, `l.length ≤ 246`, and completeness of `findSlot` at all active `(i, k)`.
2. `Run.schedule` (`Clock.lean:34-47`), `Run.ledger` (`Clock.lean:92-102`), `Run.frame` (`Path.lean:55-63`), and `Run.inOrder` (`Path.lean:81-91`) reconstruct the `Script Q` from `l` (taking each request's older suffix as its path) and prove `framedAt`, `ordered t b`, and `precedesZero`.
3. `Run.probe`, `Run.readStream`, `Run.whole`, `Run.semantic`, and `Run.finalRound` (`Draws.lean:17-111`), together with `Partial.outside_ok`, `Partial.scan_ok`, and `Partial.unpack_ok` (`Prefix.lean:15-78`), prove that any trace containing the issued squeeze reservations for fixed-length groups, early-stopping `.ood` streams, early-stopping `.queries` scan, and individual `.masked`/`.finalRounds` squeezes forces every consistent completion of unread blocks to yield the exact drawn coins (`draw`).
4. `Run.finalWords` (`Read.lean:16-46`) derives `Payload.parseFinal` from `parseProof`, and `Online.checked` (`Sequential.lean:63-67`) combines `Online.execution` (`Sequential.lean:43-61`) with `Run.read` (`Read.lean:57-81`) to derive `Read e D (inRounds e D packing) t (Sequential.claim ...) ∧ ordered t (script log)`. Here `inRounds` (`Wire.lean:18-24`) sets the round-challenge packings for `.masked` and `.finalRounds` to `Equiv.refl`, matching V2's identity coordinate order.

### 3.2 Public encoding and relational Merkle and geometry-hint checks

I compared `P10/Public.lean` and `P10/Merkle.lean`/`P10/Wire.lean` directly against the V2 Rust overlays:

- **Public bytes (`P10/Public.lean:10-55`):** `Run.sizes` proves `(payment u v).length = 316` and `(publicBytes u v).length = 2,037` for both transfers (`"ASP24PT1"`) and withdrawals (`"ASP24WD1"`). Every field, byte offset, `"ASF24V01"` prefix, output-lane byte `(u.nullifier 0).val.toUInt8 &&& 7`, and repeated `anchorSequence` matches `f5w24_statement.py:668-694, 1164-1182, 1348-1353` and `f5h_settlement.py:185` (which enforces `payment.anchor_sequence() == transition.checkpoint_sequence`).
- **Merkle multiproof and geometry hints (`P10/Merkle.lean:10-92`, `P10/Wire.lean:30-56`):** `Run.siblings` collects missing siblings in ascending index order across 21 levels, `Run.area` checks capacities `347`, `347`, and `307` at offsets `32,440`, `43,544`, and `54,648` with zero padding on unused slots, `Run.authenticate` proves `Checked` under MSB-first `Run.path` matching `P6/Paths.lean:61-63` and `bincu_gaff.py:1788-1910` (patched to `TREE_LEVELS = 21` in `domain2_scale.py:163-289`), and `Run.hints` / `Run.inverse` verify all five canonical inverse hints per query at `64,952 + 20j + 4k` against the exact five divisors `(circle_x, circle_y, line_x, line_y, 2 line_x^2 - 1)` of `checked_geometry_f5` (`bincu_gaff.py:1331-1364`).

### 3.3 What remains of verifier-execution correspondence in F5

Pass 10 closes the gap between a recorded producer execution and `Read ∧ ordered`, and connects relational Merkle layers to `opened`, but six verifier-correspondence and soundness obligations remain open:

1. **Standalone deterministic verifier function:** `Online.wireFailure` (`Sequential.lean:79-89`) still existentially quantifies over `(l, log, success, leaves, x, claims, stops, perm, c₁, c₂, v)` and takes `parseProof`, `Recorded`, `readCoins`, `Nodes`, `readG claims`, and `Accept` as parallel conjuncts. Lean does not yet define a single executable verifier `verify z p env x` that reads only `(p, env, x)` and proves that acceptance on a clean trace (outside `J(Q)`) produces those witnesses.
2. **Inverse public-bytes parser:** `Public.publicBytes` binds `p` and `env` in the forward direction only; no parser or injectivity theorem handles arbitrary `2,037`-byte strings.
3. **Concrete geometry and codes:** `hints` uses concrete `Trial.Domain.factored` and `Trial.Domain.node`, while `Online.byteOracle` remains parameterised over abstract `D : Geometry M F G`, `Codes D`, and `BCH25_Theorem_4_6 G` (whose ArkLib proof still lives in Lean 4.36 only, not unified with Lean 4.32).
4. **Spend semantics, collision margin, and Rust/SBF refinement:** Poseidon2 commitment/nullifier/membership/append semantics, the SHA-256 birthday collision term `J(2^128) > 1`, and source-to-model refinement against the compiled SBF v3 verifier and pool ELFs remain open.

---

## 4. Audit of F9: Four Polynomial Degree Bounds, Exchanged Allowances, and Remaining Minors

### 4.1 Verification of all four degree bounds and the exchanged degree allowances

Every algebraic step and degree bound in `P10/Circle.lean` through `P10/Products.lean` is sound and matches the underlying matrices:

| Polynomial | Module | Field and variables | Proved degree bound | Arithmetic breakdown |
|---|---|---|---:|---|
| Trace | `P10/Trace.lean` | `M`, `65` (`13 × 5` basis coords) | `15,870` | `5 × (10 + 55 + 10 + 27 + 3 · 1,024) = 5 × 3,174 = 15,870`; 84 leaf rows have degree `0` at `fixedNodes` (`P10/Degrees.lean`, `P10/Base.lean`, `P10/Transform.lean`) |
| Helper | `P10/Helper.lean` | `F`, `18` (`t, x, κ, α, β`) | `54,176` | `8 · 1,024 + 209 · 6 + 14 · 3,195 = 8,192 + 1,254 + 44,730 = 54,176` using common denominator `denom` on the 14 fold rows and dual projection `G →ₗ[F] F` (`P10/Lift.lean`, `P10/Fold.lean`, `P10/Clearing.lean`) |
| Mask | `P10/Mask.lean` | `F`, `18` (`t, x, κ, α, β`) | `8,192` | At most 8 positive-degree rows of degree `≤ 1,024` each (`8 × 1,024 = 8,192`); 84 leaf rows have degree `0` at `fixedNodes` |
| Line | `P10/Fibre.lean` | `M`, `21` (line nodes) | `106,845` | Product of three projected determinants of sizes `119`, `209`, `91` with entry degree `≤ 255` (`419 × 255 = 106,845 ≤ 128,520`) (`P10/Entries.lean`, `P10/Projection.lean`) |

**Soundness of the exchanged degree allowances (`P10/Tests.lean:9, 23-41`, `P10/Trace.lean:79-80`):** Yes, exchanging the `47,770` and `70,386` allowances is completely sound under the stated sampling law. In `P9/Publication.lean:27-57`, `fromPolynomials` evaluates both `helper` and `mask` on the exact same 18-variable vector `Sampling.draw e i`, charges both via the exact same prediction law `Sampling.predict18 e` with the same atom `c₀ = accepted` (`47,770 c₀ + 70,386 c₀`), and treats `H i` and `B i` symmetrically in `residual`. Passing the `8,192`-degree mask polynomial into the `47,770` slot and the `54,176`-degree helper polynomial into the `70,386` slot uses `62,368 ≤ 118,156` total degrees and preserves every hypothesis of `fromPolynomials` identically.

Likewise, `Circle.noPole` (`P10/Circle.lean:13-18`) validly proves `1 + z^2 ≠ 0` in `F` from irreducibility of `X^2 + 1` over `F`, `Base.identity` (`P10/Transform.lean:51-54`) correctly accounts for multiplying `F`-rows before projecting onto `M`-coordinates (`matrix p = transform p * traceMatrix p`), and `Lines.reorder` + `Fibre.transfer` (`P10/Permutation.lean:8-112`) prove invariance of `minors` under the permutation between reverse-first-occurrence order and any enumeration `IOP.order q` without assuming sorting.

### 4.2 Remaining F9 minor certificates

`Base.fromThree` (`P10/Trace.lean:73-81`) and `Base.products` (`P10/Products.lean:34-39`) reduce the entire publication bound (`> 9,387,089 / 10,000,000` per attempt, `< 1,992 / 10^13` over 8 attempts) to three unproved concrete finite-field minor certificates (totalling `119^2 + 209^2 + 91^2 = 66,123` scalar-product equations with nonzero diagonals):

1. **Trace minor (`119 × 119` over `M`):** one concrete vector `x : Fin 65 → M`, columns `Fin 119 → Fin 221` (with `rows = id`), right matrix, and nonzero diagonal certifying `((matrix (sample x)).submatrix id c).det ≠ 0` (`14,161` products). Notice that `zk128.py` verified nonvanishing via five Frobenius conjugates over `F` (`ZK128.md:70`) rather than printing a concrete `x ∈ M^65`, though any generic `x ∈ M^65` succeeds with probability at least `1 - 15,870 / p > 0.9999926`.
2. **Helper minor (`209 × 209` over `G`):** rows, columns, right matrix, and nonzero diagonal certifying `Minor (helperMatrix (artificial test)) 209` at `test` (`t = (7, 8, 9)`, `x_i = 17 + i^2`, `κ = 43`, `α = 23`, `β = 31`, `nodes = 101 + i`; `43,681` products, all entries lying in `M ⊂ G`).
3. **Mask minor (`91 × 91` over `F`):** rows, columns, right matrix, and nonzero diagonal certifying `Minor (maskW (artificial test)) 91` at the same `test` point (`8,281` products, all entries lying in `M ⊂ F`).

---

## 5. Before-and-After Comparison and Joint Satisfiability Probes

### 5.1 Before-and-after comparison of Pass 10 claimed discharges

| Area | Before (Pass 9) | After (Pass 10) | Independent referee assessment |
|---|---|---|---|
| **Campaign privacy: split, adaptivity, retained cache, numerics** (`P10/Groups`..`Retained`) | `Schedule.incompatible` blocked `Wiring` for `split = alloc`; `Stopped.repeated` dropped the private cache across calls and had `n ≤ 7` at `q = 2^96` (`2^28` cap). | `Schedule.batch` keeps all 200 seeds hidden; `Campaign.Seeded.many` proves an adaptive shared-cache comparison over `privatePart` (oracle `132.3561` bits, `n L` `123.9125` bits, combined `123.9084` bits at `n = k = p = 2^20, q = 2^96`; `n ≤ 61,504`); `Retained.groupedAfter` proves single-call `(B(B+h)+200s)/U`. | **Genuine discharge of `Split.incompatible`, adaptivity, and cross-call private-derivation cache.** Does not cover the `100,665,232` leaf/parent/transcript calls in `Campaign.Seeded.many`, still takes fixed pre-supplied `Payload`/`Frames`/`Family`, and leaves `2176 a` binding at `123.9084` bits (`< 128`). |
| **F5: `Read`, `ordered`, `publicBytes`, Merkle/hints** (`P10/Prefix`..`Sequential`) | `Sequential.wireFailure` retained `readsProof` (`Read ∧ ordered`) explicitly; `pubBytes` was unconstrained; the 32,032-byte Merkle area and 420-byte hint area were unparsed. | `Online.checked` derives `Read ∧ ordered` from `Recorded` transitions and `readCoins`; `Online.wireFailure` drops `readsProof`; `Public.publicBytes` encodes the 2,037-byte public input; `Merkle.lean`/`Wire.lean` relationally verify all three sibling areas (`347/347/307`), zero padding, `Checked`, and all 5 inverse hints per query. | **Genuine derivation of `Read ∧ ordered` from recorded transitions and exact match to V2's 2,037-byte public encoding, sibling areas, and 5 hints.** A standalone executable verifier producing `(Recorded, readCoins, Nodes)`, inverse public-bytes parsing, concrete `Geometry`/`Codes D`, Lean 4.36 BCH+25 unification, spend semantics, `J(2^128) > 1`, and Rust refinement remain open. |
| **F9: four polynomials, permutation bridge, `Products`** (`P10/Projection`..`Products`) | `Trial.fromPolynomials` took four unproved polynomials (`trace`, `helper`, `mask`, per-fibre `f`), denominator clearing, sorted-vs-reverse-order bridge, and three nonzero minors as open hypotheses. | Constructs all four polynomials with bounds `15,870`, `54,176`, `8,192`, `106,845`, proves permutation invariance (`Lines.reorder`, `Fibre.transfer`), exchanges `47,770`/`70,386` allowances cleanly, and reduces publication (`> 0.9387089`, `< 1992/10^13`) to three `Products` records (`66,123` scalar products). | **Genuine discharge of all four polynomial constructions, degree bounds, denominator clearing, and permutation bridge.** The three concrete finite-field minor certificates (`119`, `209`, `91`) remain unproved. |
| **F6 & ArkLib BCH+25** | F6 metering/computability open; `BCH25_Theorem_4_6` discharged in Lean 4.36 only. | Unchanged in Pass 10. | **Unchanged; all F6 and Lean 4.32/4.36 toolchain-split obligations remain open.** |

### 5.2 Joint satisfiability probes (`Referee/P10Probe.lean`)

I wrote 10 probes in [docs/v2-128/lean/Referee/P10Probe.lean](lean/Referee/P10Probe.lean) verifying joint satisfiability, non-degeneracy, and exact scope boundaries across Pass 10:

- `privacy_200_groups_and_privatePart_scope_probe` (`L162-L185`): verifies `Fintype.card Group = 200`, `concealed`, `Observer.unchanged`, and simultaneously proves `(privatePart ...).input leafPos w = none` on a concrete leaf slot (`savedSlot`).
- `privacy_adaptive_shared_cache_and_many_probe` (`L191-L216`): constructs a concrete 2-payment, 3-query adaptive `Calls` tree over a 2-element mixture `μ : PMF Bool` of background oracles and strategies, instantiating `Campaign.Seeded.many` with `< dy 128`.
- `privacy_numerics_and_exact_uniform_counterfactual_probe` (`L221-L250`): verifies `Seeded.evaluation`, `Seeded.largest` (`61,504` vs `61,505`), `Seeded.oracleOnly`, and proves directly in Lean that `2^20 · (2176 / orderF) > dy 124` while `2^20 · (16 / orderF) < dy 130`.
- `privacy_retained_groupedAfter_probe` (`L254-L260`): instantiates `Schedule.groupedAfter` on the full `151,520,064`-slot `Schedule.program` with `q = 5`.
- `f5_clock_recorded_derives_ordered_and_read_probe` (`L326-L337`): instantiates `Online.checked` deriving `Read ∧ ordered` from `Recorded`, `readCoins`, and `parseProof`.
- `f5_publicBytes_lengths_and_lane_probe` (`L341-L353`): verifies lengths `316` and `2,037` on both withdrawal and transfer inputs and checks the output-lane byte.
- `f5_merkle_authenticate_hints_and_online_byteOracle_probe` (`L358-L377`): builds a concrete `Paths`-satisfying `Layout` (proving `Run.path` length and injectivity) and jointly instantiates `Run.authenticate`, `Run.inverse`, and `Online.byteOracle` over `probeGeometry` and `probeCodes`.
- `f9_degree_bounds_and_transform_probe` (`L386-L413`): verifies `Circle.noPole`, `Base.traceCost = 15,870`, `Base.identity`, `Fibre.budget ≤ 8,192`, `Fibre.helperBudget ≤ 54,176`, `tracePolynomial`, and `twoTests`.
- `f9_permutation_fibre_and_exchanged_allowances_probe` (`L418-L435`): verifies `Fibre.transfer`, `Trial.polynomial` (`≤ 106,845`), and `Base.fromThree`.
- `f9_products_certificate_interface_and_count_probe` (`L451-L462`): witnesses non-vacuous satisfiability of `Base.Products` on an explicit `2 × 3` matrix over `M`, instantiates `Base.products`, and checks `119^2 + 209^2 + 91^2 = 66,123`.

All 10 probes compiled with exit `0`, zero warnings, zero swaps, and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 6. Independent Compile Receipts

I compiled all 262 targets from `docs/v2-128/lean/P10-dependencies.tsv` and `docs/v2-128/lean/P10-receipts.tsv` in topological order into a clean `.olean` cache, followed by `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, and `Referee/P10Probe.lean`, one file at a time under Lean 4.32.0 from `AspisFormal` using `/usr/bin/time -l lake env lean -j1 -M6144 --root=<lean-dir> -o <cache>/<mod>.olean <abs-file>` at base commit `08c850c26d8` (`v2-128-lean-ref8`). Every target exited `0` with `0` swaps and standard axioms only. Independently parsing the full `#print axioms` output of `P10/Audit.lean` confirmed all `313` declarations (`280` with `[Classical.choice, Quot.sound, propext]`, `13` with `[propext]`, `11` with no axioms, `9` with `[Quot.sound, propext]`, and `0` nonstandard axioms).

- **All 264 dependency + Pass 10 + support targets (measured):** `264/264` exit `0`, `0` swaps, sum of wall times `755.68 s`, highest peak RSS `3,847,569,408` bytes (`3.58 GiB` on `P6/Noise.lean`).
- **All 37 new `P10/*.lean` targets (measured):** `37/37` exit `0`, `0` swaps, sum of wall times `114.24 s`, highest peak RSS `3,122,511,872` bytes (`2.91 GiB` on `P10/Trace.lean`).
- **Referee probe (`Referee/P10Probe.lean`, measured):** exit `0`, wall `4.20 s`, peak RSS `3,099,066,368` bytes (`2.89 GiB`), `0` swaps, axioms `[propext, Classical.choice, Quot.sound]` on all 10 probes.

All 37 Pass 10 targets and the referee targets from this independent run:

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|
| `docs/v2-128/lean/P10/Adaptive.lean` | `0` | `2.71` | `2,697,248,768` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Base.lean` | `0` | `2.70` | `3,044,507,648` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Calls.lean` | `0` | `2.49` | `3,060,891,648` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Circle.lean` | `0` | `2.83` | `3,054,059,520` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Clearing.lean` | `0` | `2.63` | `3,045,867,520` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Clock.lean` | `0` | `2.67` | `3,057,336,320` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Degrees.lean` | `0` | `2.57` | `3,050,602,496` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Draws.lean` | `0` | `2.60` | `3,030,728,704` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Entries.lean` | `0` | `3.07` | `3,046,293,504` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Fibre.lean` | `0` | `2.83` | `3,075,112,960` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Fold.lean` | `0` | `2.86` | `3,051,601,920` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Groups.lean` | `0` | `2.63` | `3,072,770,048` | `0` | `Classical.choice, Quot.sound, propext` (via `P10/Audit.lean`) |
| `docs/v2-128/lean/P10/Helper.lean` | `0` | `2.63` | `3,049,570,304` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Lift.lean` | `0` | `2.89` | `3,059,433,472` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Mask.lean` | `0` | `2.61` | `3,046,178,816` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Merkle.lean` | `0` | `2.58` | `3,045,801,984` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Numerics.lean` | `0` | `2.62` | `3,040,460,800` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Path.lean` | `0` | `2.50` | `3,030,876,160` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Payment.lean` | `0` | `3.16` | `3,078,635,520` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Permutation.lean` | `0` | `2.89` | `3,053,961,216` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Prefix.lean` | `0` | `2.27` | `2,769,551,360` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Products.lean` | `0` | `2.49` | `3,037,855,744` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Projection.lean` | `0` | `2.57` | `3,035,807,744` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Public.lean` | `0` | `2.59` | `3,033,497,600` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Publication.lean` | `0` | `2.48` | `3,037,364,224` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Read.lean` | `0` | `2.53` | `3,034,218,496` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Retained.lean` | `0` | `2.59` | `3,061,022,720` | `0` | `Classical.choice, Quot.sound, propext` (via `P10/Audit.lean`) |
| `docs/v2-128/lean/P10/Secret.lean` | `0` | `2.30` | `2,666,364,928` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Sequential.lean` | `0` | `3.49` | `3,052,175,360` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Shared.lean` | `0` | `2.52` | `2,688,286,720` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Split.lean` | `0` | `2.69` | `3,066,560,512` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Tests.lean` | `0` | `2.40` | `3,031,367,680` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Trace.lean` | `0` | `17.94` | `3,122,511,872` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Transform.lean` | `0` | `2.73` | `3,052,601,344` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Weights.lean` | `0` | `2.82` | `3,050,078,208` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Wire.lean` | `0` | `2.72` | `3,047,276,544` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P10/Audit.lean` | `0` | `2.64` | `3,007,332,352` | `0` | `313/313` standard (`280`/`13`/`11`/`9`) |
| `docs/v2-128/lean/Sound/FreshCampaign.lean` | `0` | `1.92` | `1,804,484,608` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/SoundGeometry.lean` | `0` | `5.25` | `2,860,580,864` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P10Probe.lean` | `0` | `4.20` | `3,099,066,368` | `0` | `Classical.choice, Quot.sound, propext` (`10/10`) |

---

## 7. Classified Findings and Verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P10-CAMPa | **NOT AN ISSUE** | Campaign privacy (200 seed groups, adaptive shared-cache comparison, exact numerics and crossing) | `P10/Groups.lean:13-106`, `P10/Split.lean:23-85`, `P10/Secret.lean:13-93`, `P10/Adaptive.lean:12-86`, `P10/Shared.lean:14-75`, `P10/Payment.lean:43-81`, `P10/Calls.lean:16-53`, `P10/Numerics.lean:11-61` | `Campaign.Seeded.many` resolves `Split.incompatible`, is genuinely adaptive, retains the private derivation cache across payments, and matches exact rational recomputation (`132.356144`, `123.912537`, `123.908399` bits at `n = k = p = 2^20, q = 2^96`; `n ≤ 61,504`). |
| P10-CAMPb | **CONFIRMED** | Campaign privacy (omitted `100,665,232` leaf/parent/transcript calls, fixed pre-supplied inputs, uncomposed `Retained.groupedAfter`) | `P10/Groups.lean:76-78`, `P9/Visible.lean:14-15`, `P10/Calls.lean:16-21, 48-53`, `P10/Retained.lean:108-115` | `Campaign.Seeded.many` drops all `savedSlot` calls (`100,665,232` leaf, parent, and transcript hashes) from the oracle cache and takes pre-supplied `Payload`, `Frames`, and `Trial.Family` inputs; `Retained.groupedAfter` covers all `151,520,064` slots for one call only with no simulator and prior-history factor `B`. |
| P10-KEY2176 | **CONFIRMED** | Campaign privacy (binding `2176 a` term: public-challenge root bound + loose `8×` union, not private sampler bias) | `P7/Sampling.lean:38-88`, `P5/Basis.lean:67-98`, `ZK128.md:58-60, 80, 103-116, 187-198`, `v2_zkfix_reject.py:99-161`, `bincu_gaff.py:2108-2110, 2252-2399, 2582-2585` | `2176 a` comes from `8 × (2a + 270a)` on public `F`-challenges `(g[27], g[28], η)`, not from private `F` sampling (which already uses two-try exact rejection at `24,576 (r/U)^2 ≈ 2^-221.16`). Switching to 512-bit mod `f` or exact unbounded rejection gains `0` bits (`123.9084` unchanged). Pure proof tightening reaches `130.3594` bits; a 5-line prover-only 4-group `ranks_joint_g` + basis check reaches `132.3561` bits with `0` bytes, `0` verifier/CU changes, and negligible prover cost. |
| P10-F5a | **NOT AN ISSUE** | F5 (derivation of `Read ∧ ordered`, 2,037-byte `publicBytes`, relational Merkle/hint verification) | `P10/Clock.lean:25-102`, `P10/Path.lean:12-104`, `P10/Prefix.lean:15-78`, `P10/Draws.lean:17-111`, `P10/Read.lean:16-81`, `P10/Public.lean:10-55`, `P10/Merkle.lean:10-92`, `P10/Wire.lean:18-90`, `P10/Sequential.lean:15-100`, `f5w24_statement.py:668-694, 1164-1182`, `f5h_settlement.py:185`, `bincu_gaff.py:1331-1364, 1788-1910` | `Online.checked` derives `Read ∧ ordered` from recorded transitions and `readCoins` (removing `readsProof` from `Online.wireFailure`); `Public.publicBytes`, `Merkle.siblings`/`area` (`347/347/307`), and `Merkle.hints` (5 divisors at `64,952`) match V2 exactly. |
| P10-F5b | **CONFIRMED** | F5 (remaining verifier-execution correspondence and soundness obligations) | `P10/Sequential.lean:72-95`, `P10/Public.lean:42-45`, `P10/Wire.lean:30-46, 62-82` | No standalone executable verifier function derives `(Recorded, readCoins, Nodes, claims, stops)` from `(z, p, env, x)`; `publicBytes` has no inverse parser; `Geometry`, `Codes D`, and Lean 4.32 `BCH25_Theorem_4_6 G` remain abstract; Poseidon2 spend semantics, `J(2^128) > 1`, and Rust/SBF refinement remain open. |
| P10-F9a | **NOT AN ISSUE** | F9 (four degree bounds `15,870`/`54,176`/`8,192`/`106,845`, exchanged allowances, permutation bridge, `Products` reduction) | `P10/Circle.lean:13-124`, `P10/Degrees.lean:16-82`, `P10/Base.lean:9-83`, `P10/Transform.lean:9-89`, `P10/Lift.lean:71-137`, `P10/Fold.lean:13-80`, `P10/Helper.lean:9-66`, `P10/Mask.lean:9-78`, `P10/Permutation.lean:8-112`, `P10/Fibre.lean:12-80`, `P10/Tests.lean:9-41`, `P10/Trace.lean:9-81`, `P10/Products.lean:11-39`, `P9/Publication.lean:27-57` | All four polynomial constructions, denominator clearings, degree bounds, and row-permutation invariances are proved; exchanging `47,770` and `70,386` allowances between `mask` (`≤ 8,192`) and `helper` (`≤ 54,176`) is exact under `Sampling.predict18` and symmetric `residual`. |
| P10-F9b | **CONFIRMED** | F9 (three remaining concrete finite-field minor certificates) | `P10/Trace.lean:54-55, 73-81`, `P10/Tests.lean:14-21`, `P10/Products.lean:34-39` | The three concrete `Products` certificates (`119 × 119` trace minor over `M` at some `x : Fin 65 → M`, `209 × 209` helper minor over `G` at `test`, and `91 × 91` mask minor over `F` at `test`, totalling `66,123` scalar products) remain unproved, so the publication bound remains conditional. |
| P10-F6 | **CONFIRMED** | F6 (extraction cost unchanged) | `P6/Run.lean:39-48`, `P6/Data.lean:27-38`, `P6/Win.lean:5-19, 69-79` | Pass 10 made no changes to F6; single-unit arithmetic metering, linear-time Merkle trie lookup, computable extractor assembly, and byte-oracle wiring remain open. |

### 7.2 Verdict

**Now proved (kernel-checked in Lean 4.32.0 under `[propext, Classical.choice, Quot.sound]`):**

1. **Seed-grouped adaptive private-derivation campaign privacy (`P10/Groups`..`Retained`):** `Campaign.Seeded.many` resolves `Split.incompatible` with `200` hidden protecting groups, retains the private derivation cache across adaptive payments and oracle queries, and proves the exact bound `132.356144` bits (oracle) / `123.912537` bits (`n L`) / `123.908399` bits (combined) at `n = k = p = 2^20, q = 2^96` with exact crossing `n ≤ 61,504`; `Retained.groupedAfter` proves single-call full-schedule retention at `(B(B + h) + 200 s) / U`.
2. **Derived `Read ∧ ordered`, 2,037-byte `publicBytes`, and relational Merkle/hint checks (`P10/Prefix`..`Sequential`):** `Online.checked` and `Online.byteOracle` eliminate `readsProof` in favour of recorded producer transitions and issued reservation streams, encode the 2,037-byte public input, and derive `opened` and exact inverse hints from relational Merkle layers and sibling areas.
3. **All four F9 polynomial witnesses and `Products` reduction (`P10/Projection`..`Products`):** Proves degree bounds `15,870`, `54,176`, `8,192`, and `106,845`, row-permutation invariance, and `Base.fromThree` / `Base.products` reducing publication (`> 9,387,089 / 10,000,000` per attempt, `< 1,992 / 10^13` over 8 attempts) to three concrete minor certificates (`66,123` scalar products).

**Still remaining before >128-bit classical security for Aspis V2 is established:**

1. **Campaign privacy above 128 bits at `n = 2^20` and full oracle scope:** Eliminate `2176 a` via the recommended prover-only 4-group `ranks_joint_g` + basis check (`132.3561` bits) or pure proof tightening (`130.3594` bits) together with the `319 × 319` `D`-minor certificate; restore oracle consistency for the `100,665,232` leaf, parent, and transcript calls across repeated adaptive payments without a `B · h / U` prior-query blowup; generate payloads, frames, and `Trial.Family` online; and restrict post-call disclosure to published paths.
2. **F5 verifier-execution correspondence and soundness:** Define an executable verifier deriving `(Recorded, readCoins, Nodes, claims, stops)` from `(z, p, env, x)`; add inverse public-bytes parsing; construct concrete `Geometry` and `Codes D`; unify Lean 4.36 ArkLib BCH+25 with Lean 4.32; prove Poseidon2 spend semantics; and address the SHA-256 collision margin (`J(2^128) > 1`).
3. **F9 concrete minor certificates:** Supply and kernel-check the three `Products` records (`119 × 119` trace, `209 × 209` helper, `91 × 91` mask; `66,123` scalar products, plus the `319 × 319` `D`-minor if tightening or hardening `2176 a`).
4. **F6 extraction cost and source-to-model refinement:** Meter single-unit `M` operations, linear-time Merkle trie lookup, computable extractor assembly, and byte-oracle wiring, and connect the Lean models to the compiled SBF v3 verifier and pool settlement ELFs.
