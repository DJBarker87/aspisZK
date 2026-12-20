# Discharging BCH+25 Theorem 4.6 from ArkLib

I proved `V2.Sound.BCH25_Theorem_4_6` verbatim in Lean 4.36.0 for every finite field `K` by bridging to `Verified-zkEVM/ArkLib` at commit `08dd9464aa25b80202f3877103676d59f24aa013`, removing the single external coding-theory hypothesis from the V2 finite probability model. The standalone package under [lean-arklib](lean-arklib/lakefile.toml) leaves `AspisFormal` and its Lean 4.32.0 toolchain untouched, copies the 34 V2 soundness modules needed for `Registered.registered_bound` and `P4.Exact.exact_registered` with `Query.lean` and 28 further files byte-identical, proves `V2.Sound.bch25_theorem_4_6_proved` in [Bridge.lean](lean-arklib/BCH/Bridge.lean), and restates all five top-level V2 soundness theorems in [Discharged.lean](lean-arklib/BCH/Discharged.lean) without the `BCH25_Theorem_4_6` premise. Every discharged theorem depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and a static audit of all 414 non-Mathlib modules in the transitive import cone of `BCH.Discharged` found zero code-level occurrences of `sorry`, `admit`, `axiom`, or `native_decide`.

Target not yet established for overall V2 classical security above 128 bits without grinding. Discharging `BCH25_Theorem_4_6` closes the sole external coding-theory premise in the abstract single-transcript probability model, while instantiating the concrete payment AIR and copy layout, transporting the fresh-tape bound to the shared SHA-256 random oracle, proving source-to-model correspondence for compiled verification and settlement in one transaction, and justifying the Poseidon2 and SHA-256 assumptions remain open as recorded in [PROOF128.md](PROOF128.md) and [LEAN-SOUND.md](LEAN-SOUND.md).

## Exact ArkLib theorems used

I built only the `ReedSolomon.MutualCorrelatedAgreement.Johnson.Curves` and `ProximityGap.BCIKS20.CurveBridge` import cone of `Verified-zkEVM/ArkLib` (`08dd9464aa25b80202f3877103676d59f24aa013`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The bridge consumes three ArkLib declarations whose exact signatures are reproduced below.

First, `ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype` in `ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/CurveBridge.lean` transports `ReedSolomon.exists_johnson_curve_exactPowerAgreement` from `Fin n` to any finite evaluation index type `ι` via `Fintype.equivFin ι`:

```lean
theorem exists_johnson_curve_exactPowerAgreement_of_fintype
    {ι F : Type} [Fintype ι] [Field F] [decF : DecidableEq F]
    {D A ℓ : ℕ} {eta : ℝ}
    (domain : ι ↪ F) (values : Fin (ℓ + 1) → ι → F)
    (hD : 1 ≤ D) (hDn : D ≤ Fintype.card ι - 2) (heta : 0 < eta)
    (hthreshold : johnsonAgreement (Fintype.card ι) D eta * Fintype.card ι ≤ A) :
    ∃ exceptional : Finset F,
      (exceptional.card : ℝ) ≤ ℓ *
        johnsonSuccExceptionCount (Fintype.card ι) D A eta ∧
      ∀ z ∉ exceptional, ∀ P : F[X], P.degree < D + 1 →
        A ≤ (polynomialAgreementSet domain (powerBatchedWord values z) P).card →
        HasExactPowerAgreement domain values (RingHom.id F) (D + 1) z P
```

Second, `ReedSolomon.HasExactPowerAgreement` in `ArkLib/Data/CodingTheory/ReedSolomon/PowerAgreement.lean` (specialised at `RingHom.id F` by `hasExactPowerAgreement_id_iff`) asserts exact set equality between the agreement set of the candidate polynomial `Q` on the power-batched word and the common agreement set of constituent polynomials `P t`:

```lean
theorem hasExactPowerAgreement_id_iff (domain : ι ↪ F) (w : Fin (ℓ + 1) → ι → F) (k : ℕ) (z : F)
    (Q : F[X]) :
    HasExactPowerAgreement domain w (RingHom.id F) k z Q ↔
      ∃ P : Fin (ℓ + 1) → F[X], (∀ t, (P t).degree < k) ∧ Q = Polynomial.powerBatch P z ∧
        polynomialAgreementSet domain (powerBatchedWord w z) Q =
          commonCurveAgreementSet domain w P
```

Here `powerBatchedWord w z` is `fun i ↦ ∑ t, z ^ t.val * w t i`, which is definitionally equal to `V2.Sound.mix w z` in [Query.lean](lean-arklib/Sound/Query.lean#L59-L60).

Third, `ReedSolomon.HiddenDerivative.johnsonSuccExceptionCount_lt_closed` in `ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/Johnson/FiniteBounds.lean` upper-bounds the raw exception count by a closed rational formula in `n`, `D`, and `johnsonT`:

```lean
theorem johnsonSuccExceptionCount_lt_closed {n D A : ℕ} {eta : ℝ}
    (hD : 1 ≤ D) (hDn : D ≤ n - 2) (heta : 0 < eta)
    (hthreshold : johnsonAgreement n D eta * n ≤ A) :
    johnsonSuccExceptionCount n D A eta <
      (8 / 3 : ℝ) * n * johnsonT n D eta ^ 3 / johnsonRhoMinus n D
```

Here `johnsonRhoMinus n D = (D : ℝ) / n`, `johnsonAgreement n D eta = √(johnsonRhoMinus n D) + eta`, `johnsonM n D eta = max ⌈√(johnsonRhoMinus n D) / (2 * eta)⌉₊ 3`, and `johnsonT n D eta = johnsonM n D eta + 1 / 2`.

## Bridge to `V2.Sound.BCH25_Theorem_4_6`

The copied [Query.lean](lean-arklib/Sound/Query.lean#L56-L73) has the same SHA-256 digest (`b15d54d52bbeba010a3869d3b339f82fd050096c386bf2bd16104528b3e6fe47`) as [docs/v2-128/lean/Sound/Query.lean](lean/Sound/Query.lean), so `Row`, `k0`, `k1`, `k2`, `fits`, `mix`, `lifts`, and `BCH25_Theorem_4_6` are byte-identical:

```lean
def BCH25_Theorem_4_6 (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ {I : Type} [Fintype I] {n d T D cap : ℕ}, Row n d T D cap →
    Nat.card K = (2^31-1)^10 → Fintype.card I = n → ∀ x : I → K, Function.Injective x →
    ∀ u : Fin (D+1) → I → K, ({z | ¬ lifts x d T u z} : Finset K).card ≤ cap
```

The quantifier order matches without weakening. For a fixed `Row n d T D cap`, injective `x : I → K`, and received word tuple `u : Fin (D + 1) → I → K`, we set `eta := (1 / 10 : ℝ) * √(johnsonRhoMinus n d)` in [Bridge.lean](lean-arklib/BCH/Bridge.lean). Because `121 * d * n ≤ 100 * T^2` holds in all three V2 rows (proved by `decide` in `row_params`), squaring gives `(11 / 10 : ℝ) * √(d / n) * n ≤ T`, which is the exact Johnson threshold hypothesis of ArkLib. In the ratio `√(d / n) / (2 * eta)`, the square root cancels algebraically to leave `5`, so `johnsonM n d eta = max 5 3 = 5` and `johnsonT n d eta = 11 / 2`. Substituting these values into `johnsonSuccExceptionCount_lt_closed` yields the rational bound `D * (1331 / 3) * n^2 / d`, which `norm_num` proves strictly smaller than `k0`, `k1`, and `k2` by more than a factor of 17,357 in every row.

| Row | `n` | `d` | `T` | `D` | `121 d n ≤ 100 T²` (proved) | ArkLib closed cap `⌊D (1331/3) n² / d⌋` | `Query.lean` cap (proved `≥` closed) | Margin factor |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| `Row.circle` | `8,388,608` | `1,024` | `101,951` | `1` | `1,039,382,085,632 ≤ 1,039,400,640,100` | `30,488,541,178,538` | `529,212,457,110,552,515` (`k0`) | `17,357.7×` |
| `Row.first` | `2,097,152` | `255` | `25,488` | `3` | `64,707,624,960 ≤ 64,963,814,400` | `22,956,078,063,840` | `399,246,391,137,247,107` (`k1`) | `17,391.8×` |
| `Row.second` | `524,288` | `63` | `6,372` | `3` | `3,996,647,424 ≤ 4,060,238,400` | `5,807,341,176,864` | `101,599,241,861,691,146` (`k2`) | `17,495.0×` |

ArkLib returns one finite set `ex : Finset K` before `z` is chosen, with `ex.card ≤ cap`. For any `z ∉ ex` and any `A : Finset I` with `T ≤ A.card` on which some polynomial `P` of `natDegree ≤ d` agrees with `mix u z`, the lemma `degree_lt_succ_iff_natDegree_le` gives `P.degree < (d + 1 : ℕ)` and `A` is a subset of `polynomialAgreementSet ⟨x, hx⟩ (powerBatchedWord u z) P`, so that agreement set has size at least `T`. Applying ArkLib's exact power agreement theorem produces constituent polynomials `Q : Fin (D + 1) → K[X]` of degree below `d + 1` whose common agreement set equals the full agreement set of `P`, hence contains `A`. Every `u j` therefore satisfies `fits x d A (u j)`, which establishes `lifts x d T u z`. Consequently `{z : K | ¬ lifts x d T u z} ⊆ ex`, so its cardinality is at most `ex.card ≤ cap`. The resulting theorem `V2.Sound.bch25_theorem_4_6_proved` holds for every finite field `K`, ignoring the cardinality premise `Nat.card K = (2^31 - 1)^10`.

## Before and after of the V2 soundness statements

In [Discharged.lean](lean-arklib/BCH/Discharged.lean) I restated the five downstream V2 soundness theorems with `bch25_theorem_4_6` removed and supplied internally by `bch25_theorem_4_6_proved`. All other parameters, carriers, failure events, and conclusions (`prob (...) ≤ R ∧ R < unit133`) are identical.

Before, in [Registered.lean](lean-arklib/Sound/Registered.lean#L63-L69) and [Exact.lean](lean-arklib/P4/Exact.lean#L27-L35):

```lean
theorem registered_bound (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A m (run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133

theorem exact_registered (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout)
    (bch : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133
```

After, in [Discharged.lean](lean-arklib/BCH/Discharged.lean#L40-L83):

```lean
theorem registered_bound_discharged (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links E)
    (P : Prover D m) (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A m (run D m P r) r p bits layout)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133

theorem exact_registered_discharged (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133
```

The file also discharges `V2.Sound.Record.bound_discharged`, `V2.Sound.IOP.guarantee_discharged`, and `V2.Sound.IOP.exact_fields_discharged` in the same way.

### Recomputed soundness bits

In exact rational arithmetic (verified with `fractions.Fraction` and [proof128.py](proof128.py)), the per-submission STARK/IOP error sum `R` is unchanged to six decimal places whether evaluated with the discharged `Query.lean` caps `k0, k1, k2` or with the tighter ArkLib closed caps `⌊D (1331/3) n² / d⌋`, because the 21-query sampling term `H = C(25487, 21) / C(2097152, 21)` (`133.624793` bits) and the F-field sumcheck term (`138.049740` bits) dominate the G-field MCA terms by more than 112 bits.

| Cap set | `MCA + subspace` (`−log₂`, exact rational) | Per-submission `R` (`−log₂`, exact rational) | Lean formal bound (proved) |
|---|---:|---:|---|
| Discharged `Query.lean` (`k0, k1, k2`) | `246.219065` | `133.546341` | `R ≤ (7/10) · 2⁻¹³³ < 2⁻¹³³` |
| ArkLib closed (`30.5T`, `23.0T`, `5.8T`) | `260.302501` | `133.546341` | Strictly below `k0, k1, k2` in `Bridge.lean` |

## Minimal Lean 4.32 to 4.36 migration diff and file hashes

Of the 34 copied files in `docs/v2-128/lean-arklib/` (33 under `Sound/` and `P4/Exact.lean`), 29 compiled byte-identical on Lean `v4.36.0`, including `Sound/Query.lean`, `Sound/Record.lean`, `Sound/Guarantee.lean`, `Sound/Registered.lean`, and `P4/Exact.lean`. Five files required minimal proof-body edits (+10/−5 lines total) for Lean `v4.36.0` / Mathlib `v4.36.0` tactic drift, with zero changes to any definition, structure, or theorem statement:

* `Sound/Copy.lean` (line 108), `Sound/Extraction.lean` (line 79), and `Sound/Reconstruction.lean` (line 133): replaced deprecated `dif_pos j.isLt` inside `simp only` with `j.isLt, ↓reduceDIte`.
* `Sound/Field.lean` (lines 32–37): in `card_f`, replaced `Nat.card_eq_fintype_card, ZMod.card` with `Nat.card_zmod` (and avoided `simpa [h] using degree_f`) so Lean `v4.36.0` does not unfold `ZMod (2^31 - 1)` during `Fintype` synthesis.
* `Sound/Semantic.lean` (lines 145–146): bound `let η : E := w .eta; change (totalError D A m T w bits v).eval η = 0` before `simp only [totalError, eval_add, eval_C, eval_mul, eval_X]` so `simp` sees the target type `E` at implicit transparency.

| File (relative to `docs/v2-128/`) | Before SHA-256 (`lean/`) | After SHA-256 (`lean-arklib/`) | Status |
|---|---|---|---|
| `Sound/Query.lean` | `b15d54d52bbeba010a3869d3b339f82fd050096c386bf2bd16104528b3e6fe47` | `b15d54d52bbeba010a3869d3b339f82fd050096c386bf2bd16104528b3e6fe47` | Byte-identical |
| `Sound/Record.lean` | `48aa35b68734fe0ba65f014a79226de14c275ab35436d1b188503bb1e12ce8c0` | `48aa35b68734fe0ba65f014a79226de14c275ab35436d1b188503bb1e12ce8c0` | Byte-identical |
| `Sound/Guarantee.lean` | `bb6e09d9d37456826f859390b3590c894e7ce1a88308955b7a940a2b95b25eed` | `bb6e09d9d37456826f859390b3590c894e7ce1a88308955b7a940a2b95b25eed` | Byte-identical |
| `Sound/Registered.lean` | `556b5c753b3a9387e6ce5f7f736c5b793cee0259be4b642282f6ebe69e03d0dc` | `556b5c753b3a9387e6ce5f7f736c5b793cee0259be4b642282f6ebe69e03d0dc` | Byte-identical |
| `P4/Exact.lean` | `2b8018b23ab7a26d5645ed564bdff851edb386a6e17c7cc471ae7831cc08d8ee` | `2b8018b23ab7a26d5645ed564bdff851edb386a6e17c7cc471ae7831cc08d8ee` | Byte-identical |
| `Sound/Copy.lean` | `d65ee574c00ef99cfed643a17bdf4624b543d8acc85509f92248b298b2171e06` | `9f838660c89b9e95001ae464fd455464d0a8571067d72637c88add925dea0d50` | 1-line proof edit |
| `Sound/Extraction.lean` | `e1441b59c38e4af767fb2cf4cf8efa077d946ade408b1cb625338816f2460db7` | `2947eebcf26fa79bc60b131c8de0a629f957ba81faae90a0b59a008e61c17d41` | 1-line proof edit |
| `Sound/Field.lean` | `d12f7d973e95a5b78ec5994b6c5f33ce96f5053183da10fc05304dde931019c1` | `88f9dc70b94a378bdc096e87757f42e9c898616dc45da1100bbab276f7ab2c3b` | `Nat.card_zmod` in `card_f` |
| `Sound/Reconstruction.lean` | `73bf8a58a306ac75b5c2588df9f1711cc734bf529dc591d0477891f64065c4bc` | `aa5fe68546e02341db264a12aaf692922da3a842c06236a7142e175992f3c0c2` | 1-line proof edit |
| `Sound/Semantic.lean` | `9bbd62d85e856ab1a42c3f2881a540fdea488f966d08b00f0d2eaf7019d67268` | `46c4d6d74a322d85982c51083d829cea65dab0e196bc6d40b374566724fbfe1c` | 2-line `change` in `constraints` |
| `BCH/Bridge.lean` | None | `f868b9213adcf7b257fe59cfafb490027a8cb5a724b7bc8f6276eb2956b4b357` | New bridge |
| `BCH/Discharged.lean` | None | `4a7fbc858834a7249e2b5cbce2ac6faa3c146d8719498b9bfa3267748e5b2ed8` | New restated theorems |

## Axiom and import-cone audit

Both `BCH/Bridge.lean` and `BCH/Discharged.lean` are elaborated as classic (non-`module`) Lean files so that `#print axioms` loads full proof bodies across the imported ArkLib `module` cone. Every discharged theorem printed the exact three standard axioms:

* `V2.Sound.bch25_theorem_4_6_proved`: `[propext, Classical.choice, Quot.sound]`
* `V2.Sound.Record.bound_discharged`: `[propext, Classical.choice, Quot.sound]`
* `V2.Sound.IOP.guarantee_discharged`: `[propext, Classical.choice, Quot.sound]`
* `V2.Sound.IOP.registered_bound_discharged`: `[propext, Classical.choice, Quot.sound]`
* `V2.Sound.IOP.exact_fields_discharged`: `[propext, Classical.choice, Quot.sound]`
* `V2.Sound.Concrete.exact_registered_discharged`: `[propext, Classical.choice, Quot.sound]`

Tracing the transitive import graph starting from `BCH.Discharged` reaches 414 non-Mathlib/Core modules (`228` in `ArkLib`, `38` in `VCVio`, `33` in `Sound`, `32` in `PolyFun`, `29` in `CompPoly`, `28` in `ToMathlib`, `12` in `ToCslib`, `11` in `Cslib`, `2` in `BCH`, and `1` in `P4`, plus standard/Mathlib roots `Aesop`, `Batteries`, `Init`, `Lean`, `Mathlib`, and `Std`). Scanning every non-comment code line across all 414 modules (excluding `#print axioms` directives) found `0` occurrences of `sorry`, `admit`, `axiom`, or `native_decide`.

## Build receipts and reproduction

All builds ran on `BUILD_HOST` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with CPU affinity restricted to two cores (`taskset -c 0-1`) and `/usr/bin/time -v` recording wall time, peak RSS, and swaps. Mathlib `v4.36.0` (9,117 `.olean` cache files) was fetched via `lake exe cache get` rather than compiled from source.

| Target | Exit | Wall time | Peak RSS (KiB) | Swaps | `#print axioms` |
|---|---:|---:|---:|---:|---|
| `ArkLib...Johnson.Curves` + `ArkLib...BCIKS20.CurveBridge` | `0` | `5:56.22` | `1,735,096` | `0` | Audited via `BCH.Bridge` |
| Clean rebuild of `Sound` (33) + `P4.Exact` (1) + `BCH` (2) via `lake build BCH` | `0` | `0:33.75` | `3,909,092` | `0` | All `[propext, Classical.choice, Quot.sound]` |
| Focused `lake build BCH.Bridge` | `0` | `0:04.46` | `3,839,664` | `0` | `[propext, Classical.choice, Quot.sound]` |
| Focused `lake build BCH.Discharged` | `0` | `0:03.36` | `3,909,948` | `0` | `[propext, Classical.choice, Quot.sound]` |

To reproduce from `docs/v2-128/lean-arklib/` on a Linux build host with `elan` installed:

```sh
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  lake exe cache get
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -v taskset -c 0-1 lake build \
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Curves \
  ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveBridge
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -v taskset -c 0-1 lake build BCH
```

## Where this comes from

* Branch `v2-128-bch`, based on commit `d7ea832e65121c3a42861d19bf277c37b44de570`.
* Standalone Lean package: [docs/v2-128/lean-arklib/lakefile.toml](lean-arklib/lakefile.toml), [lean-toolchain](lean-arklib/lean-toolchain) (`leanprover/lean4:v4.36.0`), and [lake-manifest.json](lean-arklib/lake-manifest.json).
* Pinned dependencies: `Verified-zkEVM/ArkLib` at `08dd9464aa25b80202f3877103676d59f24aa013`, `leanprover-community/mathlib4` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Verified-zkEVM/CompPoly` at `ab99722d732540d50314d07589c202266ed0b845`, `Verified-zkEVM/VCVio` at `a67dc14a18c8fb0327b8d23d7207652d5f318c29`.
* Bridge and discharged theorems: [docs/v2-128/lean-arklib/BCH/Bridge.lean](lean-arklib/BCH/Bridge.lean) and [docs/v2-128/lean-arklib/BCH/Discharged.lean](lean-arklib/BCH/Discharged.lean).
