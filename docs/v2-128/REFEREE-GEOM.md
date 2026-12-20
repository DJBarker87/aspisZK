# Independent Referee Report: Concrete Aspis V2 Circle Geometry

**Verdict: ACCEPT-WITH-SCOPE.** The algebraic circle construction in `docs/v2-128/lean436/Geom/` (merged at `ce4155a76f7`) genuinely constructs V2's circle group of order $2^{31}$, proves `v2Codes : Codes v2Geometry` without kernel enumeration, sorry, or custom axioms, compiles cleanly from scratch under 3.6 GiB RSS, and discharges geometry vacuity for the interactive IOP soundness theorems (`v2_record_bound`, `v2_exact_registered`, and `v2_payment_interactive`). However, the byte-oracle instantiations (`v2_sequential_paymentBound`, `v2_sequential_byteOracle`, `v2_run_byteOracle`, and `v2_online_byteOracle`) cannot serve as the refinement target for the pinned verifier `AspisV2/Funs.lean` (`d43f8547`) because of a proved stereographic scaling mismatch between `v2Layout` and `v2Geometry.inv₀`, compounded by opaque `Classical.choice` challenge bijections (`v2EquivF` and `v2Packing`), and none of the claimed correspondence lemmas in `Geom/Codes.lean` targets `AspisV2/Funs.lean`.

Target not yet established for overall classical security above 128 bits without grinding for the pinned V2 verifier ELF `86bd5702`. Closing that target still requires fixing the `RO.Layout` stereographic rescaling seam and replacing `v2EquivF`/`v2Packing` with explicit computable decoders, proving accepted-run refinement from `AspisV2/Funs.lean` (`d43f8547`) to the corrected online byte-oracle predicate, unifying the ArkLib discharge of `BCH25_Theorem_4_6` into the same Lean build, completing prover privacy refinement, and addressing the SHA-256 birthday bound ($J(Q) = 1/2$ near $2^{127.21}$), Poseidon2 assumptions, and the SBF/Solana runtime boundary.

## Summary of Referee Checks

| Check | Status | Key evidence |
| --- | --- | --- |
| 1. `v2Geometry` matches V2's circle geometry and pinned verifier | **PARTIAL** | Group order $2^{31}$, domain $g^{128+512\,\mathrm{rev}_{21}(u)}$, `TABLE_A`/`TABLE_B` (all 2,048 + 1,024 entries verified in Python against both `fast_domain.rs` and `AspisV2/Funs.lean` `d43f8547`), stereographic nodes, bases, and `v2Inv₁` match V2 mathematically. None of the four lemmas in `Geom/Codes.lean` imports or references `AspisV2/Funs.lean`, and `v2Geometry.inv₀` divides by $(1+t^2)^{512} \ne 1$ while `v2Layout` supplies unscaled wire bytes. |
| 2. `v2Codes : Codes v2Geometry` complete and non-degenerate | **CONFIRMED** | Every field of `Codes` and both `Layer` instances is proved with zero hypotheses, zero `sorry`, and standard axioms only; `parityMap G 1 = 1 ≠ 0` proved; lengths, degrees, thresholds, and list caps match `PROOF128.md` identically. |
| 3. Instantiated soundness theorems, satisfiability, and ArkLib `BCH25_Theorem_4_6` match | **PARTIAL** | Interactive theorems are jointly satisfiable at `v2Geometry` with `BCH25_Theorem_4_6 G` as sole external premise; `Sound/Query.lean` is byte-identical to `docs/v2-128/lean-arklib/Sound/Query.lean` (archive `cd8103c049c`), though not yet linked in one Lean build due to the `v4.36.0-rc2` / `v4.36.0` Mathlib split. Byte-oracle instantiations are formally satisfiable only for a stereographically rescaled wire format with classical-choice challenge maps, incompatible with the pinned verifier. |
| 4. Exact arithmetic recomputation of bit figures | **CONFIRMED** | Every Lean-proved rational inequality and `PROOF128.md` bit figure matches exact `Fraction` / 100-digit `Decimal` arithmetic (`R = 2^-133.546341`, `J(Q)=1/2` at `2^127.207519`, `< 2^-37` at `2^96`). One minor 4th-decimal double-rounding slip in `GEOM.md`: `readLimit` is `2^-133.6016496...`, which rounds to `133.6016` rather than `133.6017`. |
| 5. Single-file recompilation in capped scopes and `#print axioms` | **CONFIRMED** | All five `Geom/*.lean` files compiled from scratch on `BUILD_HOST` in isolated `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (total 31.25 s, max RSS 3,750,244 KiB, 0 swaps, 0 warnings); all 41 printed declarations plus `v2EquivF` and `v2Packing` depend only on `[propext, Classical.choice, Quot.sound]`. |

Before auditing `Geom/`, we ran `bash docs/v2-128/pin_check.sh .` in the worktree at commit `ce4155a76f7`; all 28 checks passed with 0 failures.

## Ranked Findings

### Finding 1 (High, blocking byte-oracle refinement): Stereographic scaling mismatch between `v2Layout` and `v2Geometry.inv₀`

In `Geom/CircleBasis.lean` and `Geom/Codes.lean`, `circleBasis K` represents a circle codeword $A(x) + y B(x)$ as the degree-$\le 1024$ univariate polynomial $(1 + t^2)^{512} (h_0 + y h_1 + x h_2 + x y h_3)$ in the stereographic coordinate $t = y / (1 + x)$, so that Reed–Solomon proximity-gap results apply directly. Consequently, `v2Geometry.inv₀ u` (`Geom/Codes.lean:54-60`) divides each incoming circle lane $s \in \mathrm{Fin}\,4$ by the fibre-dependent factor $d_s(u) = (1 + \mathrm{tNode}(u, s)^2)^{512}$ before applying the four-point circle butterfly `fold::phi`. That scaling is mathematically consistent inside the interactive IOP (`Sound/Decision.lean`), where the prover transmits `Circle → ...` values in cleared coordinates and `Payment.oodWeight` (`P7/Air.lean:71-72`) divides by $(1 + t^2)^{512}$ to cancel the same factor.

At the wire boundary in `Geom/Soundness.lean:127-134`, however, `v2Layout.c1` and `v2Layout.c2` decode raw unscaled M31 and quintic limbs directly from the C1 and C2 leaf bytes without multiplying by $d_s(u)$. Moreover, the `RO.Layout` structure (`P4/Paths.lean:12-22`) types its leaf decoders as `c1 : P → Lane → (Fin 27 → B) × E` and `c2 : P → Lane → Fin 2 → E`, omitting the fibre index `u : Line₁`, so no value of `RO.Layout` can insert the fibre-dependent rescaling $d_s(u)$ when `fill` populates `Messages`.

Because $p = 2^{31} - 1$ satisfies $p - 1 = 2(2^{30} - 1)$ with $2^{30} - 1$ odd, $\gcd(512, p - 1) = 2$. On any stored circle point $(x, y)$, we have $1 + t^2 = 2 / (1 + x)$, so $(1 + t^2)^{512} = 1$ in $M$ holds if and only if $2 / (1 + x) = \pm 1$, meaning $x = 1$ or $x = -3$. Neither value occurs on the V2 domain, since $x = 1$ forces $y = 0$ (excluded by `fibrePt_snd_ne_zero`) and $x = -3$ forces $y^2 = -8$, which has no solution in $M$ because $2 = (2^{16})^2$ is a square and $-1$ is a non-square modulo $p$. In an independent Lean 4.36.0-rc2 probe compiled against `Geom.Soundness` (exit 0, 1.76 s, 3,574,200 KiB RSS, axioms `[propext, Classical.choice, Quot.sound]`), we proved both universal facts:

```lean
theorem ds_never_one (c : Circle) : (1 + tNode c ^ 2) ^ 512 ≠ (1 : M)
theorem v2Inv0_unscaled_ne_phi (u : Line₁) (w : Lane → G) (hw : ∃ s, w s ≠ 0) :
    v2Geometry.inv₀ u w ≠ fold_phi u w
```

Numerically at $u = 0$, $d_s(0) = [1056646027, 1056646027, 140877289, 140877289] \pmod p$. Meanwhile, inspecting the pinned verifier (`crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs:100-130` and `AspisV2/Funs.lean:24256`) confirms that `lane_vals_f` reads raw C1 and C2 leaf bytes and applies `fold::phi` directly without dividing by $d_s(u)$. As a result, `Run.Online.accepted` instantiated at `(v2Geometry, v2Layout)` accepts proofs whose C1/C2 leaves are pre-multiplied by $d_s(u)$ and rejects honest proofs accepted by the pinned V2 verifier. Any future refinement proof from `AspisV2/Funs.lean` (`d43f8547`) to `Run.Online.accepted` requires extending `RO.Layout.c1` and `RO.Layout.c2` (or `fill` in `P4/Paths.lean` and downstream `P4`–`P10`) to take `u : Line₁` and multiply raw wire leaves by $d_s(u)$.

### Finding 2 (High, blocking byte-oracle refinement): Opaque `Classical.choice` challenge decoders in `v2EquivF` and `v2Packing`

In `Geom/Soundness.lean:54-59`, the concrete byte-oracle instantiations define `v2EquivF := (Fintype.equivFin F).symm` and `v2Packing := (RO.encodable v2EquivF v2Geometry).some`. Both rely on non-constructive `Classical.choice` bijections (`Fintype.equivFin` and `Fintype.equivOfCardEq`) rather than the pinned verifier's little-endian base-$p$ quintic sampler (`quintic.rs:609-650`, `ordinary_sample_f`) and decic pairing (`decic.rs:226-231`). Inside `Run.Online.byteOracle`, `inRounds` (`P10/Wire.lean:18-21`) overrides `.masked` and `.finalRounds` to `Equiv.refl`, leaving all other 13 challenge stages mapped through `v2Packing` and every field draw mapped through `v2EquivF`. Although `Run.Online.byteOracle` holds for arbitrary bijections `e` and `packing`, these definitions witness only formal satisfiability of the abstract byte-oracle types and must be replaced by explicit computable equivalences matching `AspisV2/Funs.lean` before code refinement can connect to them.

### Finding 3 (Medium): Correspondence theorems in `Geom/Codes.lean` target restated model definitions rather than `AspisV2/Funs.lean` (`d43f8547`)

None of the five modules under `docs/v2-128/lean436/Geom/` imports `AspisV2` or references any declaration from `AspisV2/Funs.lean` (`d43f8547`). Each of the four correspondence lemmas in `Geom/Codes.lean:176-276` compares `v2Geometry` against either another abstract Lean model definition or a restated formula in `Geom/Codes.lean`:

1. `v2Geometry_yNode_eq_domain_node` equates `v2Geometry.nodes.y` with `V2.ZK.Honest.Trial.Domain.node` (`P9/Node.lean:67`), rather than `aspis_r1_cost_probe.fast_domain.line_node` (`AspisV2/Funs.lean:5913`).
2. `v2Geometry_queryWeight_eq` equates `(Payment.completeAir s v2Geometry).queryWeight v j` with `(NpolyK G 6 j.val).eval (toG (zNode v))`, rather than `query_weight_mle_pairs_f5` (`AspisV2/Funs.lean:26323`).
3. `v2Geometry_oodWeight_eq` equates `Payment.oodWeight v2Geometry t (m, b)` with `laneFactor x y b * (NpolyK G 8 (4 * m.1.val + m.2.val)).eval (2 * x ^ 2 - 1)`, rather than `PointWeightsF5W24.new` and `at_table_g` (`AspisV2/Funs.lean:27347,27562`).
4. `v2Geometry_inv₀_matches_phi` equates `v2Geometry.inv₀ u (fun s => ds s * w s)` with a restated `if/else` copy of `fold::phi`, rather than `lane_vals_f` (`AspisV2/Funs.lean:24256`), and holds only after pre-multiplying `w` by `ds s`.

Section 6 of `GEOM.md` acknowledges that `AspisV2/Funs.lean` has not yet been proved to refine `Run.Online.accepted`, while Section 4 presents the table as showing exact equality theorems linking `v2Geometry` to the pinned verifier's functions; readers should treat Section 4 as an informal manual cross-check corroborated by our Python table verification rather than a machine-checked theorem over `AspisV2/Funs.lean`.

### Finding 4 (Low): Toolchain split between `lean436` and `lean-arklib` for `BCH25_Theorem_4_6`

The `BCH25_Theorem_4_6` statement in `docs/v2-128/lean436/Sound/Query.lean` is byte-identical (`diff` empty) to `docs/v2-128/lean-arklib/Sound/Query.lean` (archive `cd8103c049c`), where `V2.Sound.bch25_theorem_4_6_proved` discharges it from ArkLib `08dd9464aa25` with zero custom axioms. Because `lean436` compiles under the Aeneas Lean `4.36.0-rc2` / Mathlib `9d581dfff2e4` cache while `lean-arklib` compiles under Lean `v4.36.0` / Mathlib `fc4f59e577fe`, `Geom/Soundness.lean` does not import `BCH.Bridge` and retains `(bch : BCH25_Theorem_4_6 G)` as an explicit parameter.

### Finding 5 (Low): Fourth-decimal double rounding of `readLimit` in `GEOM.md`

Exact arithmetic gives $-\log_2(\mathrm{readLimit}) = -\log_2((659/1000)\cdot 2^{-133}) = 133.6016496297\dots$, which rounds to `133.6016` at four decimal places rather than `133.6017` as printed in `GEOM.md` §5 (and similarly `37.6016` at $Q = 2^{96}$ and `5.6016` at $Q = 2^{128}$). Every Lean-proved rational bound in `Geom/Soundness.lean` (including `readLimit ^ 5 < 2 ^ (-668)`, i.e. `< 2 ^ (-133.6)`) is exact and unaffected.

## Detailed Evidence by Referee Check

### Check 1: Concrete V2 Circle Geometry (`PARTIAL`)

We inspected `Geom/Group.lean`, `Geom/LineBasis.lean`, `Geom/CircleBasis.lean`, and `Geom/Codes.lean` against the pinned V2 Rust sources (`domain.rs`, `fast_domain.rs`, `fold.rs`, `basis.rs`, `quintic.rs`, `f5w24_one_tx.rs`, `f5w24_weights.rs`, `f5w24_format.rs`) and `AspisV2/Funs.lean` (`d43f8547`).

The algebraic domain matches V2 accurately. Over $M = \mathbb{Z}/(2^{31}-1)\mathbb{Z}$, `Geom/Group.lean` proves $g = (2, 1268011823)$ satisfies $g^{2^{29}} = (0, -1)$, $g^{2^{30}} = (-1, 0)$, and $g^{2^{31}} = (1, 0)$ by 30 explicit squarings (`power_two_pow_29_30_31`), yielding exact order $2^{31}$ (`power_eq_one_iff`) and order $2^{21}$ for $g^{1024}$ (`power_1024_order`). For each fibre $u \in [0, 2^{21})$, `fibrePt` computes $g^{128 + 512\,\mathrm{rev}_{21}(u)}$, `storedPt` generates the four quadrant sign combinations, `tNode` applies $t = y / (1 + x)$, `yNode` computes $2 x_u^2 - 1$, `zNode` computes $2(2 y_{(v,0)}^2 - 1)^2 - 1$, and `run_divisor_ne_zero` proves that all five geometry divisors in `Run.divisor` (`P10/Merkle.lean:70-78`) are nonzero on every fibre.

An independent Python script parsed every entry of `TABLE_A` (2,048 pairs) and `TABLE_B` (1,024 pairs) from both the pinned `fast_domain.rs` and the pinned `AspisV2/Funs.lean` (`d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`), verified that the two tables are identical between Rust and Lean, verified every entry against $g^{128 + 512 \cdot 1024\,\mathrm{rev}_{11}(\mathrm{lo})}$ and $g^{512\,\mathrm{rev}_{10}(\mathrm{hi})}$, and cross-checked 200 factored products against $g^{128 + 512\,\mathrm{rev}_{21}(u)}$ with zero discrepancies. We also verified that `inv₁Fun` (`Geom/LineBasis.lean:411-415`) matches `line_sums_half_g` (`f5w24_one_tx.rs:289-341`), that `NpolyK 6` matches `f5w24_one_tx.rs:1029-1042`, and that `number` (`P6/Poseidon.lean:8-10`) matches the bit layout of `PointWeightsF5W24::raw` (`f5w24_weights.rs:240-250`). Check 1 is graded **PARTIAL** solely because of Findings 1 and 3.

### Check 2: Full `Codes` Structure and `v2Codes` Audit (`CONFIRMED`)

The full definitions printed directly by Lean 4.36.0-rc2 (`#print Codes`, `#print Layer`, `#print Geometry`) are:

```lean
structure V2.Sound.IOP.Geometry (B E K : Type) [Field B] [Field E] [Field K] : Type
fields:
  b : B →+* E
  e : E →+* K
  t : Circle → B
  nodes : Nodes K
  circle : Basis IOP.Row K
  line : Basis Mid K
  last : Basis Tail K
  inv₀ : Line₁ → (Lane → K) ≃ (Lane → K)
  inv₁ : Line₂ → (Lane → K) ≃ (Lane → K)
  read : Polynomial E → IOP.Row → E
  baseRead : Polynomial B → IOP.Row → B
  parity : Polynomial K →ₗ[K] K

structure V2.Sound.IOP.Layer {K I J : Type} [Field K] (x : I → K) (y : I × Lane → K)
    (d n : ℕ) (low : Basis J K) (high : Basis (J × Lane) K)
    (inv : I → (Lane → K) ≃ (Lane → K)) : Prop
fields:
  degree : ∀ (c : J → K), (low.poly c).natDegree ≤ d
  injective : Function.Injective ⇑low.poly
  spans : ∀ (p : Polynomial K), p.natDegree ≤ d → ∃ c, low.poly c = p
  upper : ∀ (c : J × Lane → K), (high.poly c).natDegree ≤ n
  localEval : ∀ (c : J × Lane → K) (i : I) (j : Lane),
      (inv i) (fun k => Polynomial.eval (y (i, k)) (high.poly c)) j =
        Polynomial.eval (x i) (low.poly fun t => c (t, j))

structure V2.Sound.IOP.Codes {B E K : Type} [Field B] [Field E] [Field K]
    (D : Geometry B E K) : Prop
fields:
  coord : ∀ (i : Circle), D.nodes.x i = D.e (D.b (D.t i))
  first : Layer D.nodes.y D.nodes.x 255 1024 D.line D.circle D.inv₀
  second : Layer D.nodes.z D.nodes.y 63 255 D.last D.line D.inv₁
  readBase : ∀ (p : Polynomial B) (i : IOP.Row),
      D.read (Polynomial.map D.b p) i = D.b (D.baseRead p i)
  parityZero : ∀ (c : IOP.Row → K), D.parity (D.circle.poly c) = 0
  inverse : ∀ (p : Polynomial E), p.natDegree ≤ 1024 →
      D.parity (Polynomial.map D.e p) = 0 →
      (D.circle.poly fun i => D.e (D.read p i)) = Polynomial.map D.e p
  four : 4 ≠ 0
```

In `Geom/Codes.lean:145-170`, `v2Codes : Codes v2Geometry` proves all seven fields (and all ten `Layer` fields) with zero external hypotheses, zero `sorry`, and standard axioms only. Nothing is degenerate: `v2Nodes.x`, `v2Nodes.y`, and `v2Nodes.z` are proved injective on domains of sizes $2^{23}$, $2^{21}$, and $2^{19}$; `lastBasis G`, `lineBasis G`, and `circleBasis G` are injective linear maps of dimensions 64, 256, and 1,024; and `parityMap G` is nonzero (we proved `parityMap_one_ne_zero : parityMap G 1 ≠ 0`), cutting out the exact codimension-1 subspace of dimension 1,024 inside $G[X]_{\le 1024}$.

Every code parameter matches `PROOF128.md` (`Sound/ListCaps.lean:11-18` and `Sound/Query.lean:37-40`):

| Layer | Index type & length $n$ | Message dim / max degree $d$ | Agreement threshold $T$ | Proved list cap $L$ |
| --- | --- | --- | --- | --- |
| Circle (`circleBasis`) | `Circle`, $8{,}388{,}608 = 2^{23}$ | $1{,}024$ / $d_0 = 1{,}024$ (codim 1 in $G[X]_{\le 1024}$) | $101{,}951$ | $469$ |
| First line (`lineBasis`) | `Line₁`, $2{,}097{,}152 = 2^{21}$ | $256$ / $d_1 = 255$ (full $G[X]_{\le 255}$) | $25{,}488$ | $460$ |
| Second line (`lastBasis`) | `Line₂`, $524{,}288 = 2^{19}$ | $64$ / $d_2 = 63$ (full $G[X]_{\le 63}$) | $6{,}372$ | $436$ |

### Check 3: Instantiated Soundness Theorems, Hypotheses, and ArkLib Comparison (`PARTIAL`)

Lean 4.36.0-rc2 printed the exact elaborated statements of all headline theorems:

```lean
v2_record_bound : ∀ (P : Record.Prover v2Domain), BCH25_Theorem_4_6 G →
  prob (V2.Sound.failure Record.excluded (⇑eHom) (Record.nodes v2Domain)
        (Record.strategy v2Domain P)) ≤ R ∧
    R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / 2 ^ 267

v2_exact_registered : ∀ (A : Air F G) (s : Strategy (Game v2Geometry Record.excluded))
  (P : Prover v2Geometry Record.excluded) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F)
  {bits : Bits ≃ IOP.Row} {layout : (Fin 27 → IOP.Row → F) → Links F},
  RowLayout v2Geometry A perm air →
  (∀ r, Tables v2Geometry A Record.excluded (run v2Geometry Record.excluded P r) r s bits layout) →
  BCH25_Theorem_4_6 G →
    prob (event fun r => Unexplained v2Geometry A Record.excluded
          (run v2Geometry Record.excluded P r) r v2Scan perm air) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / 2 ^ 267

v2_payment_interactive : ∀ (s : Payment.Statement) (P : Prover v2Geometry Record.excluded),
  BCH25_Theorem_4_6 G →
    prob (event fun w => Unexplained v2Geometry (Payment.completeAir s v2Geometry)
          Record.excluded (run v2Geometry Record.excluded P w) w v2Scan Payment.perm
          (Payment.relation s v2Geometry)) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / 2 ^ 267

v2_sequential_paymentBound : ∀ (u : RO.Exchange.User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Sequential.failure v2EquivF v2Geometry v2Layout v2Packing p v2Scan Q
          (RO.Exchange.byteRun u Q [] y)) ≤ ↑Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / 2 ^ 95 ∧ RO.factor * readLimit < R

v2_sequential_byteOracle : ∀ (u : RO.Exchange.User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Sequential.wireFailure v2EquivF v2Geometry v2Layout v2Packing p v2Scan Q
          (RO.Exchange.byteRun u Q [] y)) ≤ ↑Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / 2 ^ 95 ∧ RO.factor * readLimit < R

v2_run_byteOracle : ∀ (p : Payment.Public) (env : Run.Envelope) (u : RO.Exchange.User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Run.wireFailure v2EquivF v2Geometry v2Packing v2Layout p env v2Scan Q
          (RO.Exchange.byteRun u Q [] y)) ≤ ↑Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / 2 ^ 95 ∧ RO.factor * readLimit < R

v2_online_byteOracle : ∀ (p : Payment.Public) (env : Run.Envelope) (u : RO.Exchange.User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Run.Online.wireFailure v2EquivF v2Geometry v2Packing v2Layout p env v2Scan Q
          (RO.Exchange.byteRun u Q [] y)) ≤ ↑Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / 2 ^ 95 ∧ RO.factor * readLimit < R

Run.Online.byteOracle : ∀ (e : Fin RO.orderF ≃ F) (D : Geometry M F G)
  (packing : RO.Packing (RO.v2 e) (Game D Record.excluded))
  (layout : RO.Layout M F G RO.Exchange.Bytes) (p : Payment.Public) (env : Run.Envelope)
  (scan : Scan) (u : RO.Exchange.User),
  Run.Paths layout → Codes D → BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Run.Online.wireFailure e D packing layout p env scan Q
          (RO.Exchange.byteRun u Q [] y)) ≤ ↑Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / 2 ^ 95 ∧ RO.factor * readLimit < R
```

`v2_online_byteOracle_at_2_96` and `v2_online_byteOracle_at_2_127` specialise `v2_online_byteOracle` at $Q = 2^{96}$ (bound `< 1 / 2 ^ 37`) and $Q = 2^{127}$ (bound `< 2 / 5`).

Every remaining hypothesis across the payment-level theorems is an adversary/statement/budget input (`P`, `s`, `p`, `env`, `u`, `Q`) plus the single external proposition `BCH25_Theorem_4_6 G`. For the interactive theorems (`v2_record_bound`, `v2_exact_registered`, `v2_payment_interactive`), all hypotheses are jointly satisfiable at `v2Geometry` (with `P8/Interactive.lean` witnessing `rows` and `tables` for `v2_exact_registered`). For the four byte-oracle theorems, the hypotheses are formally satisfiable, yet the concrete predicate `Run.Online.accepted` at `(v2EquivF, v2Geometry, v2Packing, v2Layout)` does not accept the pinned V2 verifier's wire format (Findings 1 and 2).

Comparing `BCH25_Theorem_4_6` against the ArkLib discharge in `docs/v2-128/lean-arklib/` (archive commit `cd8103c049c`): `diff -u docs/v2-128/lean436/Sound/Query.lean docs/v2-128/lean-arklib/Sound/Query.lean` exits 0 with zero lines of difference. Across all 33 shared files in `Sound/`, only `Sound/Field.lean` differs (a five-line proof-body edit in `card_f`, identical statement). Thus `V2.Sound.bch25_theorem_4_6_proved` (`lean-arklib/BCH/Bridge.lean:87-126`) proves the verbatim proposition `BCH25_Theorem_4_6 K` for every finite field `K` (hence `G`), on the exact same `Row` inductive (`(8388608, 1024, 101951, 1, k0)`, `(2097152, 255, 25488, 3, k1)`, `(524288, 63, 6372, 3, k2)`), the exact same Reed–Solomon degree bounds (`natDegree ≤ d`), the exact same agreement thresholds `T`, and strictly tighter ArkLib closed exception counts (`30,488,541,178,538`, `22,956,078,063,840`, and `5,807,341,176,864`, each more than $17{,}357\times$ below `k0`, `k1`, and `k2`). The sole difference is that `lean-arklib` builds against Lean `v4.36.0` / Mathlib `fc4f59e577fe`, whereas `lean436` builds against Lean `4.36.0-rc2` / Mathlib `9d581dfff2e4` without ArkLib linked (Finding 4).

### Check 4: Exact Arithmetic Recomputation (`CONFIRMED`)

Using Python `fractions.Fraction` and 100-digit `decimal.Decimal` directly from the Lean definitions in `Sound/Numbers.lean`, `Sound/Query.lean`, `Sound/Charges.lean`, and `P4/Schedule.lean`:

| Quantity | Lean-proved bound (`Geom/Soundness.lean`) | Exact recomputed value (computed) | `GEOM.md` §5 |
| --- | --- | --- | --- |
| $R$ (per submission) | $R \le \frac{7}{10}\cdot 2^{-133}$, $\mathrm{submitLimit}^2 < 2^{-267}$ | $6.2884781534 \times 10^{-41} = 2^{-133.54634097}$ | `133.5463` (match) |
| $H$ (21-query term) | $H \le \mathrm{readLimit}$ | $5.9556500616 \times 10^{-41} = 2^{-133.62479290}$ | `133.6248` (match) |
| Other 14 tests ($R - H$) | $\le \frac{4}{100}\cdot 2^{-133}$ | $3.3282809181 \times 10^{-42} = 2^{-137.78620278}$ | `137.7862` (match) |
| `readLimit` | $\mathrm{readLimit}^5 < 2^{-668}$ ($< 2^{-133.6}$) | $6.0519591968 \times 10^{-41} = 2^{-133.60164963}$ | `133.6017` (rounds to `133.6016`) |
| `factor - 1` | $< 2^{-95}$ | $2.2876775298 \times 10^{-29} = 2^{-95.14203105}$ | `95.1420` (match) |
| `factor * readLimit` | $< R$, $(\mathrm{factor}\cdot\mathrm{readLimit})^2 < 2^{-267}$ | $6.0519591968 \times 10^{-41} = 2^{-133.60164963}$ | `133.6017` (rounds to `133.6016`) |
| Online bound at $Q = 2^{96}$ | $< 2^{-37}$ | $4.7948561491 \times 10^{-12} = 2^{-37.60164961}$ | `37.6017` (rounds to `37.6016`) |
| Online bound at $Q = 2^{127}$ | $< 2/5 < 1/2$ | $0.3852968750 = 2^{-1.37595761}$ (STARK $0.010297$, $J = 3/8 + 2^{-130}$) | `0.3853 ≈ 2^-1.3760` (match) |
| Linear STARK term at $Q = 2^{128}$ | $\le 7/320 = 0.021875 < 2^{-5}$ | $0.0205937500 = 2^{-5.60164963}$ | `0.02059 ≈ 2^-5.6017` (rounds to `5.6016`) |
| $J(Q) = (3Q^2+Q)/2^{257} = 1/2$ | n/a | $\log_2 Q = 127.20751875$ | `127.21` (match) |
| Full bound $Q\cdot\mathrm{fr} + J(Q) = 1/2$ | n/a | $\log_2 Q = 127.19036579$ | Not stated separately |

### Check 5: Build Receipts and Axiom Audit (`CONFIRMED`)

In a new sibling directory on `BUILD_HOST` reusing compiled non-`Geom` `.olean` objects (verified against our worktree sources, with `lib/Geom` absent), we compiled all five `Geom/*.lean` modules one file at a time via `docs/v2-128/lean436/check.sh` inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes (`-j1 -M7000 -DElab.async=false`), using pinned Lean `4.36.0-rc2` (`b35cb10cf2ce`), `Aeneas.olean` (`1847435c`), and Mathlib (`9d581dfff2e4`), at source revision `ce4155a76f7`:

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 (prefix) | `#print axioms` |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `Geom/Group.lean` | 0 | 6.56 | 3,627,328 | 0 | 0 | `37c84fc3` | `[propext, Classical.choice, Quot.sound]` (8 decls) |
| `Geom/LineBasis.lean` | 0 | 6.61 | 3,635,236 | 0 | 0 | `b52a4ede` | `[propext, Classical.choice, Quot.sound]` (3 decls) |
| `Geom/CircleBasis.lean` | 0 | 11.22 | 3,750,244 | 0 | 0 | `dc0fc047` | `[propext, Classical.choice, Quot.sound]` (4 decls) |
| `Geom/Codes.lean` | 0 | 3.74 | 3,554,164 | 0 | 0 | `dbb235b2` | `[propext, Classical.choice, Quot.sound]` (7 decls) |
| `Geom/Soundness.lean` | 0 | 3.12 | 3,566,728 | 0 | 0 | `5fc69175` | `[propext, Classical.choice, Quot.sound]` (19 decls) |

Total measured wall time was 31.25 s, maximum peak RSS was 3,750,244 KiB (3.58 GiB), swaps were 0, and warnings were 0. An independent audit probe additionally verified `#print axioms` on `v2EquivF` and `v2Packing` (both `[propext, Classical.choice, Quot.sound]`), `parityMap_one_ne_zero`, `ds_never_one`, and `v2Inv0_unscaled_ne_phi` (exit 0, 1.76 s, 3,574,200 KiB RSS, 0 swaps).

## Precise Surviving Claim

Subject to `BCH25_Theorem_4_6 G` (whose verbatim `Sound/Query.lean` statement is discharged in `docs/v2-128/lean-arklib/` at Lean `v4.36.0`, though not yet linked into the Lean `4.36.0-rc2` build), the repository establishes in Lean 4.36.0-rc2 with standard axioms only:

1. A concrete, non-degenerate `Geometry M F G` (`v2Geometry`) realising the exact Aspis V2 circle group of order $2^{31}$ generated by $(2, 1268011823)$ over $M = \mathbb{Z}/(2^{31}-1)\mathbb{Z}$, the $2^{21}$-fibre domain $g^{128+512\,\mathrm{rev}_{21}(u)}$ (verified against all 2,048 `TABLE_A` and 1,024 `TABLE_B` entries in `fast_domain.rs` and `AspisV2/Funs.lean`), injective stereographic and line nodes, non-vanishing of all five `Run.divisor` entries, Chebyshev-product and stereographically cleared circle bases, and a complete hypothesis-free proof `v2Codes : Codes v2Geometry` matching every code parameter in `PROOF128.md`.
2. Non-vacuous instantiation of the interactive exact-field soundness theorems (`v2_record_bound`, `v2_exact_registered`, and `v2_payment_interactive`) at `v2Geometry`, bounding unexplained interactive acceptance by $R \le \frac{7}{10}\cdot 2^{-133} < 2^{-133.5}$ ($R \approx 2^{-133.546341}$) without grinding.
3. Formal instantiation of the byte-oracle theorems (`v2_sequential_paymentBound`, `v2_sequential_byteOracle`, `v2_run_byteOracle`, and `v2_online_byteOracle`) at `(v2EquivF, v2Geometry, v2Packing, v2Layout)`, bounding wire failure by $Q \cdot (\mathrm{factor}\cdot\mathrm{readLimit}) + J(Q)$ (`< 2^-37` at $Q = 2^{96}$, `< 2/5` at $Q = 2^{127}$), **scoped to a stereographically scaled leaf convention (`ds(u, s) * w`) and opaque classical challenge maps (`v2EquivF`, `v2Packing`) rather than the pinned V2 verifier's raw leaf wire format and deterministic samplers**.

Target not yet established for the pinned V2 verifier ELF `86bd5702`.

## Where This Comes From

Branch `v2-128-geomref` from merged commit `ce4155a76f7` (`V2-PIN-1`, verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Audited files: `docs/v2-128/GEOM.md`, `docs/v2-128/lean436/Geom/*.lean`, `docs/v2-128/lean436/Sound/*.lean`, `docs/v2-128/lean436/P4/Paths.lean`, `docs/v2-128/lean436/P7/Air.lean`, `docs/v2-128/lean436/P8/Interactive.lean`, `docs/v2-128/lean436/P9/*.lean`, `docs/v2-128/lean436/P10/*.lean`, and `docs/v2-128/lean-arklib/` (archive `cd8103c049c`). Single-file Lean compilations ran on `BUILD_HOST` under `BUILD_USER` in isolated `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes.
