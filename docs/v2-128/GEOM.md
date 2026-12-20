# Concrete Aspis V2 Circle Geometry in Lean 4.36.0-rc2

Status: **Target not yet established.** We have constructed a concrete Lean 4.36.0-rc2 instance `v2Geometry : V2.Sound.IOP.Geometry M F G` of the actual Aspis V2 circle domain, proved `v2Codes : Codes v2Geometry` without kernel enumeration, and instantiated every headline soundness theorem (`Record.bound`, `Concrete.exact_registered`, `Payment.interactive`, `Sequential.paymentBound`, `Sequential.byteOracle`, `Run.byteOracle`, and `Run.Online.byteOracle`) on V2-PIN-1 data. Overall classical security above 128 bits for the deployed verifier remains unestablished because several obligations outside geometry instantiation remain open (listed in Section 6).

## 1. Scope and Pin

All work targets `V2-PIN-1` (`docs/v2-128/V2-PIN.md`), whose verifier of record is the rewritten SBF ELF `86bd5702` with Charon/Aeneas emission `AspisV2/Funs.lean` (`d43f8547`) built from the pinned Rust base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and record overlays. Prior to this work, the soundness development in `docs/v2-128/lean436/` (`Sound/*`, `P4/*` to `P10/*`) quantified over an abstract `D : Geometry M F G` satisfying `Codes D`, and the only earlier Lean witness (`docs/v2-128/lean/Referee/SoundGeometry.lean`) was a synthetic construction (`probeGeometry`) that used plain monomials rather than V2's circle group, stereographic nodes, Chebyshev-product bases, or four-point fibre folds.

The new modules live under `docs/v2-128/lean436/Geom/` and depend only on the existing `lean436/` soundness library:

- `docs/v2-128/lean436/Geom/Group.lean`: circle group arithmetic on $C(M) = \{(x, y) \in M^2 : x^2 + y^2 = 1\}$ over $M = \mathbb{Z}/(2^{31}-1)\mathbb{Z}$, exact order $2^{31}$ of $g = (2, 1268011823)$ via 30 explicit squarings, 21-bit reversal, fibre points, stored points, stereographic map $t = y / (1 + x)$, injectivity of `tNode`, `yNode`, and `zNode`, and non-vanishing of all five `Run.divisor` entries on all $2^{21}$ fibres.
- `docs/v2-128/lean436/Geom/LineBasis.lean`: Chebyshev-product polynomials $D_b(X)$ and $N_j(X) = \prod_{b \in \mathrm{bits}(j)} D_b(X)$, concrete `lastBasis` ($N_0, \dots, N_{63}$) and `lineBasis` ($N_0, \dots, N_{255}$), exact second-fold inverse `inv₁Equiv`, and the local fibre identity `lineBasis_localEval`.
- `docs/v2-128/lean436/Geom/CircleBasis.lean`: degree-$d$ Möbius homogenisation `homog`, `homog255U`, stereographically cleared `circleBasis` (degree $\le 1024$), alternating even-coefficient parity map `parityMap`, exact first-fold inverse `inv₀Equiv`, `circleBasis_inj`, `circleBasis_spans`, `parityMap_circleBasis`, and `circleBasis_localEval`.
- `docs/v2-128/lean436/Geom/Codes.lean`: assembly of `v2Nodes`, `v2Inv₀`, `v2Inv₁`, `readCoeff`, and `v2Geometry : Geometry M F G`, the full proof `v2Codes : Codes v2Geometry`, and exact equality theorems linking `v2Geometry` to the pinned verifier's `Domain.node`, `queryWeight`, `oodWeight`, and `fold::phi`.
- `docs/v2-128/lean436/Geom/Soundness.lean`: concrete `v2Domain`, `v2Scan`, `v2EquivF`, `v2Packing`, exact V2 byte/Merkle layout `v2Layout` with `v2Paths : Run.Paths v2Layout`, instantiations of all seven headline soundness theorems with `v2Codes` and `v2Paths` discharged, and proved rational bit-level bounds.

## 2. Algebraic Construction and Group-Order Proof

Over the Mersenne prime $p = 2^{31} - 1 \equiv 3 \pmod 4$, the circle group $C(M)$ has order $p + 1 = 2^{31}$. In `Geom/Group.lean`, we define repeated squaring on $C(M)$ and compute $g^{2^k}$ for $k = 0, \dots, 30$ through 30 explicit `sqPoint_of_int` steps over $\mathbb{Z}$ reduced modulo $p$. This proves $g^{2^{29}} = (0, -1)$, $g^{2^{30}} = (-1, 0)$, and $g^{2^{31}} = (1, 0)$ without any kernel enumeration of $2^{21}$ or $2^{31}$ elements (`power_two_pow_29_30_31`). Because $2^{31}$ is a prime power and $g^{2^{30}} \ne (1, 0)$, `power_eq_one_iff` establishes that $g^e = (1, 0)$ if and only if $2^{31} \mid e$, and `power_1024_order` establishes that $g^{1024}$ has exact order $2^{21}$.

For a fibre $u = (v, k) \in \mathrm{Line}_1 = \mathrm{Fin}(2^{19}) \times \mathrm{Fin}\,4$ with linear index $\mathrm{fibreIdx}(u) = 4 v + k < 2^{21}$, the pinned domain places the fibre point at
$$
\mathrm{fibrePt}(u) = g^{128 + 512\,\mathrm{rev}_{21}(\mathrm{fibreIdx}(u))}.
$$
The four stored circle points in fibre $u$ are $(x_u, y_u)$, $(x_u, -y_u)$, $(-x_u, -y_u)$, and $(-x_u, y_u)$, which correspond to exponents $e$, $2^{31} - e$, $2^{30} + e$, and $2^{30} - e$ with $e = 128 + 512\,\mathrm{rev}_{21}(\mathrm{fibreIdx}(u)) \in [128, 2^{30})$. Since $e \equiv 128 \pmod{512}$ whereas $2^{30} - e$ and $2^{31} - e$ are congruent to $384 \pmod{512}$, the four quadrants are disjoint modulo $2^{31}$, giving injectivity of `storedPt`. Because $p \equiv 3 \pmod 4$, $-1$ is a non-square in $M$, so $1 + t^2 \ne 0$ for all $t \in M$ (`one_add_sq_ne_zero_M`), and the stereographic map $t = y / (1 + x)$ is injective on all stored points (`tNode_inj`).

The first-fold line node is $y_u = 2 x_u^2 - 1 = (g^{2e})_x$, and the second-fold node is $z_v = 2 (2 y_{(v,0)}^2 - 1)^2 - 1 = (g^{8 e_{(v,0)}})_x$. Using the half-order symmetry $(g^a)_x = (g^b)_x \iff a \equiv \pm b \pmod{2^{31}}$ (`power_fst_eq_iff`) together with bit-reversal injectivity (`rev_inj`), we prove `yNode_inj` across all $2^{21}$ fibres and `zNode_inj` across all $2^{19}$ folded groups. For each group $v \in \mathrm{Line}_2$, the four child line nodes are $\ell_x, -\ell_x, -\ell_y, \ell_y$ with $\ell_x^2 + \ell_y^2 = 1$, $2 \ell_x^2 - 1 = \ell_z$, $2 \ell_y^2 - 1 = -\ell_z$, and $8 y_{(v, k)}^4 - 8 y_{(v, k)}^2 + 1 = z_v$ (`phi_eval_yNode`). We also prove `run_divisor_ne_zero`, confirming that all five divisors inverted by the verifier's geometry hints (`Run.divisor i k` in `P10/Merkle.lean`) are nonzero on every fibre.

## 3. Bases, Parity Functional, and Local Fibre Inverses

In `Geom/LineBasis.lean` and `Geom/CircleBasis.lean`, we construct the exact three polynomial bases over any field $K$ of characteristic not equal to $2$:

1. `lastBasis K` maps $c : \mathrm{Tail} \to K$ to $\sum_{j=0}^{63} c_j N_j(X)$, where $D_0(X) = X$, $D_{b+1}(X) = 2 D_b(X)^2 - 1$, and $N_j(X) = \prod_{b \in \mathrm{bits}(j)} D_b(X)$. Since $\deg N_j = j$, the family spans $K[X]_{\le 63}$ injectively (`lastBasis_degree`, `lastBasis_inj`, `lastBasis_spans`).
2. `lineBasis K` maps $c : \mathrm{Mid} \to K$ to $\sum_{m} c_m N_{4 m_1 + m_2}(X)$ of degree $\le 255$, satisfying $N_{4t + a}(X) = L_a(X) N_t(D_2(X))$ with $L_0 = 1$, $L_1 = X$, $L_2 = 2 X^2 - 1$, and $L_3 = X(2 X^2 - 1)$ (`lineBasis_decomp`). Together with the four-point butterfly `inv₁Equiv` (`line_sums_half_g` + `projected_f5`), this yields `lineBasis_localEval`.
3. `circleBasis K` clears the stereographic denominator by $(1 + T^2)^{512}$, mapping $c : \mathrm{Row} \to K$ to
$$
\sum_{b=0}^{3} C_b(T)\,\bigl(\mathrm{homog}_{255, U}(f_b)\bigr)(T^2),
$$
where $f_b = (\mathrm{lineBasis}\,K).\mathrm{poly}(c(\cdot, b))$, $C = [(1+T^2)^2,\; 2T(1+T^2),\; (1-T^2)(1+T^2),\; 2T(1-T^2)]$, and $\mathrm{homog}_{255, U}(f)(U) = \sum_{k=0}^{255} f_k (1 - 6U + U^2)^k (1 + U)^{2(255-k)}$. Evaluating at any $t \in K$ with $1 + t^2 \ne 0$ gives $(1 + t^2)^{512}(h_0 + y h_1 + x h_2 + x y h_3)$ where $x = (1 - t^2)/(1 + t^2)$, $y = 2t/(1 + t^2)$, and $h_b = f_b(2x^2 - 1)$ (`circleBasis_eval`).
4. `parityMap K` is the linear functional $P \mapsto \sum_{m=0}^{512} (-1)^m [T^{2m}]P$. Writing $P(T) = E(T^2) + T O(T^2)$ with $\deg E \le 512$ and $\deg O \le 511$, we have `parityMap K P = E(-1)`. Because the even part of every `circleBasis` polynomial is divisible by $(1 + U)$, `parityMap_circleBasis` vanishes identically. Conversely, whenever $\deg P \le 1024$ and `parityMap K P = 0`, dividing $E$ by $(1 + U)$ and applying the involution `homog 511` (`homog (homog P) = 2^511 P`) reconstructs unique $f_0, f_1, f_2, f_3$ of degree $\le 255$, proving `circleBasis_inj` and `circleBasis_spans`.
5. `inv₀Equiv` removes the factor $(1 + t_{u,s}^2)^{512}$ on each fibre lane $s \in \mathrm{Fin}\,4$ and applies the four-point circle butterfly `fold::phi`, giving `circleBasis_localEval`.

In `Geom/Codes.lean`, `readCoeff K` inverts `circleBasis K` on its range and returns $0$ outside. Because `circleBasis_spans` holds over $M$, $F$, and $G$ and `parityMap` commutes with injective ring homomorphisms, `readCoeff_map` proves `readBase` for all $p \in M[X]$ and `v2Codes.inverse` proves reconstruction for all $p \in F[X]$ with $\deg p \le 1024$ and `parityMap G (p.map eHom) = 0`. All seven obligations of `V2.Sound.IOP.Codes v2Geometry` are proved in `v2Codes`.

## 4. Cross-Check Against Pinned Verifier Sources and `AspisV2/Funs.lean`

Every mathematical component of `v2Geometry` and `v2Layout` matches the pinned V2 Rust verifier and its Aeneas emission `AspisV2/Funs.lean` (`d43f8547`):

| Component | Lean definition / theorem | Pinned Rust source | Emitted `AspisV2/Funs.lean` (`d43f8547`) |
| --- | --- | --- | --- |
| Generator $g = (2, 1268011823)$ and order $2^{31}$ | `Geom/Group.lean`: `gen`, `power_two_pow_29_30_31`, `power_1024_order` | `domain.rs:48-92` | `fast_domain.TABLE_B` (L4234), `TABLE_A` (L4788) |
| Factored fibre point $g^{128 + 512\,\mathrm{rev}_{21}(u)}$ | `Geom/Group.lean`: `fibrePt`, `fibrePt_eq_factored` | `fast_domain.rs:19-36` | `fast_domain.fibre_point` (L5886) |
| First-fold line node $2 x_u^2 - 1$ | `Geom/Codes.lean`: `v2Geometry_yNode_eq_domain_node` | `domain.rs:97-99`, `fast_domain.rs` | `fast_domain.line_node` (L5913) |
| Five geometry divisors per query | `Geom/Group.lean`: `run_divisor_ne_zero`; `Geom/Soundness.lean`: `v2_all_divisors_ne_zero` | `f5w24_one_tx.rs:80-93` | `f5w24_one_tx.projected_f5` (L23937) |
| Circle four-point fold `inv₀` (`fold::phi`) | `Geom/Codes.lean`: `v2Geometry_inv₀_matches_phi` | `fold.rs:15-26`, `f5w24_one_tx.rs:84-90,118-125` | `f5w24_one_tx.lane_vals_f` (L24256) |
| Line four-point fold `inv₁` | `Geom/LineBasis.lean`: `inv₁Fun`, `lineBasis_localEval` | `f5w24_one_tx.rs:289-341` | `f5w24_one_tx.line_sums_half_g` (L25201) |
| OOD stereographic point weights | `Geom/Codes.lean`: `v2Geometry_oodWeight_eq` | `quintic.rs:594-607`, `f5w24_weights.rs:182-259` | `f5w24_weights.PointWeightsF5W24.new` (L27562), `at_table_g` (L27347) |
| Last-layer query weights $N_j(z_v)$ | `Geom/Codes.lean`: `v2Geometry_queryWeight_eq` | `basis.rs:8-49`, `f5w24_one_tx.rs:1029-1042` | `f5w24_one_tx.query_weight_mle_pairs_f5` (L26323) |
| Leaf byte layout and 21-level Merkle paths | `Geom/Soundness.lean`: `v2Layout`, `v2Paths` | `f5w24_format.rs:34-40` | `f5w24_one_tx.verify_parents_prefixed_f5` (L28250), `verify_parents_pair_prefixed_f5` (L29137) |

An independent Python check against `fast_domain.rs` also confirmed that all 2,048 entries of `TABLE_A` and all 1,024 entries of `TABLE_B` match $g^{128 + 512\,\mathrm{rev}_{21}(u)}$ identically.

## 5. Instantiated Headline Soundness Bounds

In `Geom/Soundness.lean`, we construct `v2Domain`, `v2Scan`, `v2EquivF`, `v2Packing`, and `v2Layout` (with `v2Paths`) and instantiate every headline soundness theorem at `v2Geometry` with `v2Codes` discharged. Only the external proximity-gap hypothesis `BCH25_Theorem_4_6 G`, the adversary/prover, the public payment statement, and the oracle budget $Q$ remain as parameters:

- `v2_record_bound`: instantiates `Record.bound` on `v2Domain`.
- `v2_exact_registered`: instantiates `Concrete.exact_registered` at `v2Geometry` and `v2Scan`.
- `v2_payment_interactive`: instantiates `IOP.Payment.interactive` at `v2Geometry` and `v2Scan`.
- `v2_sequential_paymentBound` and `v2_sequential_byteOracle`: instantiate `Sequential.paymentBound` and `Sequential.byteOracle` at `v2Geometry`, `v2Layout`, `v2Packing`, and `v2Scan`.
- `v2_run_byteOracle` and `v2_online_byteOracle`: instantiate `Run.byteOracle` and `Run.Online.byteOracle` at `v2Geometry`, `v2EquivF`, `v2Packing`, `v2Layout`, and `v2Scan` with both `v2Paths` and `v2Codes` discharged.

We distinguish **proved** rational inequalities in Lean from **computed** floating-point base-2 logarithms evaluated from the exact rational expressions in Python:

| Quantity | Proved in Lean (`Geom/Soundness.lean`) | Exact rational value in bits (computed in Python) |
| --- | --- | --- |
| Per-submission interactive bound $R$ (`v2_record_bound`, `v2_payment_interactive`, `v2_per_submission_bits`) | $R \le \mathrm{submitLimit} = \frac{7}{10}\cdot 2^{-133}$, $\mathrm{submitLimit}^2 < 2^{-267}$ ($R < 2^{-133.5}$) | $R \approx 6.2885 \times 10^{-41} \approx 2^{-133.5463}$ ($H \approx 2^{-133.6248}$, other 14 tests $\approx 2^{-137.7862}$) |
| Per-query read limit `readLimit` (`v2_per_query_bits`) | $\mathrm{readLimit}^5 < 2^{-668}$ ($\mathrm{readLimit} < 2^{-133.6}$) | $\mathrm{readLimit} = \frac{659}{1000}\cdot 2^{-133} \approx 2^{-133.6016}$ |
| Packing inflation `factor - 1` (`v2_per_query_bits`) | $\mathrm{factor} - 1 < 2^{-95}$ | $\mathrm{factor} - 1 \approx 2^{-95.1420}$ |
| Online per-query linear term `factor * readLimit` (`v2_per_query_bits`) | $\mathrm{factor} \cdot \mathrm{readLimit} < R$, $(\mathrm{factor} \cdot \mathrm{readLimit})^2 < 2^{-267}$ ($< 2^{-133.5}$) | $\mathrm{factor} \cdot \mathrm{readLimit} \approx 2^{-133.6016}$ |
| Online byte-oracle bound at $Q = 2^{96}$ (`v2_online_byteOracle_at_2_96`) | $\Pr[\mathrm{Online.wireFailure}] < 2^{-37}$ | $2^{96}\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) + J(2^{96}) \approx 2^{-37.6016}$ |
| Online byte-oracle bound at $Q = 2^{127}$ (`v2_online_byteOracle_at_2_127`) | $\Pr[\mathrm{Online.wireFailure}] < \frac{2}{5} < \frac{1}{2}$ | $\approx 0.3853 \approx 2^{-1.3760}$ (STARK term $\approx 0.0103$, SHA-256 term $J(2^{127}) = \frac{3}{8} + 2^{-130}$) |
| Linear STARK term alone at $Q = 2^{128}$ (`v2_stark_term_at_2_128`) | $2^{128}\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) \le \frac{7}{320} < 2^{-5}$ | $\approx 0.02059 \approx 2^{-5.6016}$ |

In `v2_online_byteOracle`, the failure probability for any $Q$-query byte-oracle adversary is bounded by $Q \cdot (\mathrm{factor} \cdot \mathrm{readLimit}) + J(Q)$, where $J(Q) = (3 Q^2 + Q) / 2^{257}$. The linear STARK soundness term contributes strictly less than $2^{-133.5}$ per query (and stays below $7/320$ even at $Q = 2^{128}$), while the quadratic SHA-256 collision and prefix-binding term $J(Q)$ reaches $3/8$ at $Q = 2^{127}$ and crosses $1/2$ near $Q \approx 2^{127.21}$.

## 6. Build Receipts, Axiom Audit, and Remaining Obligations

All five modules compiled cleanly with Lean 4.36.0-rc2 on `BUILD_HOST` via `docs/v2-128/lean436/check.sh`, each in an isolated cgroup scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`), against base git revision `100cf32024ea51f2f63e470e89edf14045136e26`. Full TSV records are stored in `docs/v2-128/lean436/Geom/runs.tsv` and `docs/v2-128/lean436/Geom/axioms.tsv`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 (prefix) | Axioms (all printed declarations) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `Geom/Group.lean` | 0 | 5.28 | 3,708,164 | 0 | 0 | `37c84fc3` | `[propext, Classical.choice, Quot.sound]` (8 decls) |
| `Geom/LineBasis.lean` | 0 | 7.13 | 3,702,180 | 0 | 0 | `b52a4ede` | `[propext, Classical.choice, Quot.sound]` (3 decls) |
| `Geom/CircleBasis.lean` | 0 | 9.82 | 3,829,932 | 0 | 0 | `dc0fc047` | `[propext, Classical.choice, Quot.sound]` (4 decls) |
| `Geom/Codes.lean` | 0 | 3.72 | 3,620,700 | 0 | 0 | `dbb235b2` | `[propext, Classical.choice, Quot.sound]` (7 decls) |
| `Geom/Soundness.lean` | 0 | 2.93 | 3,640,308 | 0 | 0 | `5fc69175` | `[propext, Classical.choice, Quot.sound]` (19 decls) |

Total measured compile time across all five modules is 28.88 s, maximum peak RSS is 3,829,932 KiB (3.65 GiB), swaps are 0, warnings are 0, and every checked declaration (41 in total) depends exclusively on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` with no `sorry`, no `native_decide`, and no custom axioms.

**Target not yet established.** Instantiating `v2Geometry` and proving `v2Codes` removes geometry vacuity from the soundness theorems, yet overall classical security above 128 bits for the deployed verifier still depends on the following unclosed obligations:

1. **External proximity-gap theorem.** `BCH25_Theorem_4_6 G` (BCH+25 Theorem 4.6, ECCC TR25-169) remains an explicit assumption of all instantiated soundness theorems.
2. **Code-to-model refinement.** The emitted verifier `AspisV2/Funs.lean` (`d43f8547`) has not yet been proved to refine `Run.Online.accepted` at `v2Geometry` and `v2Layout`, nor has the compiled SBF ELF `86bd5702` been linked to `AspisV2/Funs.lean`.
3. **Zero-knowledge prover refinement.** The prover-side privacy model (`P4`–`P6`) is not yet connected by a code-level refinement proof to the Rust prover binary.
4. **Random-oracle idealisation and SHA-256 birthday term.** The byte-oracle theorems idealise SHA-256 as a random oracle, and their quadratic hash-binding term $J(Q) = (3Q^2 + Q) / 2^{257}$ reaches $1/2$ near $Q \approx 2^{127.21}$ rather than strictly above $2^{128}$.
5. **On-chain settlement and runtime boundary.** Full end-to-end security of an on-chain transaction additionally rests on the Solana runtime, the SBF toolchain, and the ported settlement/pool checks outside the standalone verifier model.
