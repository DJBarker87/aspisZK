# Independent referee report on the V2 proximity link (`BCHLINK`)

Verdict: **ACCEPT**

Target not yet established. Overall classical security above 128 bits without grinding within the one-transaction `1,300,000`-CU budget after proof staging still requires a concrete multi-submission campaign bound covering shared SHA-256 calls and adaptive statement choice, justification of the Poseidon2 assumptions, alignment of the forward and reverse verifier acceptance predicates, correspondence across the translated verifier, Solana SBF compiler, runtime syscalls, adapter and pool settlement boundary, and a worst-case compute-unit proof. This report audits the narrower mathematical discharge in [BCHLINK.md](BCHLINK.md) and [docs/v2-128/bchlink/](bchlink/) at merge revision `686d29159f51` on `V2-PIN-1`.

Every claim in [BCHLINK.md](BCHLINK.md) was independently verified. The port of `Verified-zkEVM/ArkLib` and `Verified-zkEVM/CompPoly` to Lean `4.36.0-rc2` contains zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque` or `partial` declarations anywhere in the transitive import cone of [Proximity.lean](bchlink/BCHLink/Proximity.lean), and every upstream licence and modification notice is present. The proved theorem `V2.Sound.Geom.v2_proximity` has the exact type `V2.Sound.BCH25_Theorem_4_6 G` consumed by all 36 soundness, extractor-cost and refinement bounds, operates at the exact `v2Geometry` code and Johnson parameter regime of the 133-bit bound, and removes the coding-theory premise from every restated theorem without relocating it into any structure or typeclass. Recompiling all 201 targets from an empty object directory on `BUILD_HOST` in capped scopes succeeded with zero errors, zero swaps, identical `pp.all` statement dumps and identical `#print axioms` reports.

## Summary of checks

| Item | Question | Finding |
|---|---|---|
| 1 | Ported files: zero `sorry` / `admit` / new axioms / `native_decide`; upstream diff; licence and provenance | **CONFIRMED** |
| 2 | Exact `BCH25_Theorem_4_6 G` consumed by soundness (`pp.all` diff), `v2Geometry` code match, and Johnson parameter regime | **CONFIRMED** |
| 3 | Three headline bounds (`0.7 × 2^-133` interactive, `< 2^-37` at `2^96`, `< 2/5` at `2^127`): unchanged conclusions and genuine premise removal | **CONFIRMED** |
| 4 | Clean recompilation of `Proximity.lean` and a 20-file random sample (plus all 201 targets) from an empty object directory in capped scopes | **CONFIRMED** |

## 1. Ported files, upstream diff, axioms and provenance (CONFIRMED)

Tracing the transitive import graph of [Proximity.lean](bchlink/BCHLink/Proximity.lean) under the pinned `lean436` resolution reaches 330 local modules (`180` vendored `ArkLib` files, `1` vendored `CompPoly` file, `1` bridge file in `lean-arklib/BCH/Bridge.lean`, `BCHLink/Proximity.lean`, and `147` modules under `docs/v2-128/lean436/`) plus `149` Mathlib/Lean standard imports. Scanning every non-comment code line of all 330 modules, together with the remaining four files under `bchlink/BCHLink/` and all 14 recompiled files under `refine/rev/`, returned zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, `partial` or `sorryAx` (excluding `#print axioms` commands).

The independent `#print axioms` output from our clean-room build on `BUILD_HOST` lists only `[propext, Classical.choice, Quot.sound]` for `V2.Sound.bch25_theorem_4_6_proved`, `V2.Sound.Geom.v2_proximity`, `V2.Sound.Geom.v2_node_bounds`, and 31 of the 36 restated `_proved` theorems. The remaining five declarations are the forward verifier refinement bounds in [Refinement.lean](bchlink/BCHLink/Refinement.lean) (`forward_failure_bound_proved`, `forward_failure_bound_at_2_96_proved`, `adaptive_failure_bound_proved`, `interleaved_failure_bound_proved` and `withdrawal_failure_bound_proved`), which additionally list the same five pinned Aeneas external host declarations (`solana_hash.Hash`, `solana_sha256_hasher.hashv`, `solana_hash.Hash.to_bytes`, `alloc.collections.TryReserveError` and `alloc.vec.Vec.try_reserve_exact`) present on the original `fwd8` theorems.

Comparing all 181 vendored `.lean` files byte-for-byte against clean upstream checkouts of `Verified-zkEVM/ArkLib` at commit `08dd9464aa25b80202f3877103676d59f24aa013` and `Verified-zkEVM/CompPoly` at commit `ab99722d732540d50314d07589c202266ed0b845` gave 158 byte-identical files and 23 modified files. Every modified file carries the Apache 2.0 modification notice `-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.` above its original copyright header, and [vendor/ArkLib/LICENSE](bchlink/vendor/ArkLib/LICENSE), [vendor/CompPoly/LICENSE](bchlink/vendor/CompPoly/LICENSE) and [vendor/CompPoly/NOTICE](bchlink/vendor/CompPoly/NOTICE) match upstream byte-for-byte. [UPSTREAM.md](bchlink/UPSTREAM.md) records both repository URLs, both commits and the Apache 2.0 licences.

Inspecting all 23 unified diffs line-by-line confirms that no proof was weakened and no exported coding-theory statement was changed:

- **Eight files with import and dead-code trimming only.** `AffineLines/JohnsonBridge.lean`, `BCIKS20/CurveBridge.lean`, `ReedSolomon/Agreement.lean`, `Johnson/Curves.lean`, `PowerToLine.lean`, `PowerAgreement.lean`, `Polynomial/GeneratorBatch.lean` and `CompPoly/ToMathlib/Polynomial/BivariateDegree.lean` drop unused probability, code-level, constant-code and executable-polynomial sections so the port avoids `VCVio`, `ProbabilityTheory` and `CPolynomial`. Every retained definition and theorem statement, including `ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype`, `ReedSolomon.exists_johnson_curve_exactPowerAgreement`, `ReedSolomon.hasExactPowerAgreement_id_iff` and `Polynomial.Bivariate.degreeX`, is verbatim identical to upstream.
- **Fourteen files with Lean `4.36.0-rc2` / Mathlib `9d581dff` proof-body edits only.** `GraphLineComponent.lean`, `PowerBatchedAdmissibility.lean`, `TupleSpecialization.lean`, `JointDegree.lean` and `HasseTaylor/Shift.lean` replace `AddMonoidAlgebra.coeff_smul_apply` with `Polynomial.coeff_smul`; `TaylorPrefix.lean` and `OptionWeightedDegree.lean` adjust `coeff_monomial` rewrites; `MonomialCount.lean` inserts `Finset.inf_eq_inter`; `PowerBatchedIncidence.lean` uses `hfinite.toFinset` under `classical`; and `RationalTaylor.lean`, `RationalTaylorAlgebra.lean`, `RationalTaylorDerivativeDegree.lean`, `RationalTaylorJointDegree.lean` and `FrobeniusContraction.lean` rename `Nat.strong_induction_on`'s case label from `ind` to `h`. None of these edits alters a statement.
- **One file with an internal typeclass adjustment.** `ArkLib/ToMathlib/Polynomial/EventualGrowth.lean` adds `[OrderTopology K]` to the `Order` section `variable` declaration (line 199) because Mathlib `9d581dff`'s `Polynomial.tendsto_atBot_of_leadingCoeff_nonpos` requires that instance. All three downstream callers (`PowerMomentGeometry.lean`, `AffineHilbertPolynomial.lean` and `RectangleDifference.lean`, each byte-identical to upstream) instantiate `K` with ordered fields that supply `[OrderTopology]` automatically, so zero extra hypotheses propagate to `CurveBridge.lean`, `Bridge.lean` or `BCH25_Theorem_4_6`.

## 2. Statement identity, `v2Geometry` code match and parameter regime (CONFIRMED)

In our clean-room build we regenerated all `pp.all` statement dumps and ran `diff -u` directly across all 36 pairs. The unfolded `pp.all` type of `V2.Sound.Geom.v2_proximity` (`4,781` bytes, SHA-256 `8f8b1362266f79e3882e4134ac72a9ebc0c7e3bb3fa0ad339301c8cae9f8f750`) produced an empty diff against all 36 `*.used` binder types and matched the committed [BCH.proved](bchlink/BCH.proved) and [V2.Sound.Geom.v2_online_byteOracle.used](bchlink/V2.Sound.Geom.v2_online_byteOracle.used) byte-for-byte. The type instantiates `V2.Sound.BCH25_Theorem_4_6` at `@V2.Sound.G V2.Sound.quinticFact` with the exact `AdjoinRoot.instField` (`V2.Sound.Concrete.instFactIrreduciblePolynomialFQuadratic_p4`) and `V2.Sound.Concrete.instFintypeG_p4` instances used by `v2Geometry : Geometry M F G` in [Geom/Codes.lean](lean436/Geom/Codes.lean).

Checking [Sound/Field.lean](lean436/Sound/Field.lean), [Sound/Quintic.lean](lean436/Sound/Quintic.lean), [Sound/Query.lean](lean436/Sound/Query.lean), [Sound/ListCaps.lean](lean436/Sound/ListCaps.lean), [Geom/Group.lean](lean436/Geom/Group.lean), [Geom/Codes.lean](lean436/Geom/Codes.lean) and [PROOF128.md](PROOF128.md) confirms exact agreement across the field tower (`M = ZMod (2^31 - 1)`, `F = M[X]/(X^5 - X - 6)`, `G = F[Y]/(Y^2 + 1)` with `Nat.card G = (2^31 - 1)^10` proved without axioms), the three injective domain maps (`v2Geometry.nodes.x`, `v2Geometry.nodes.y`, `v2Geometry.nodes.z` built from `g = (2, 1268011823)` of proved order `2^31`), the degree bounds (`d = 1024, 255, 63`, ambient Reed–Solomon dimensions `1025, 256, 64` and circle subspace dimension `1024`), the Johnson list-size caps (`L = 469, 460, 436`), the agreement thresholds `T` and the exceptional-set caps `k0, k1, k2`. In [Proximity.lean](bchlink/BCHLink/Proximity.lean), `v2_node_bounds` directly applies `v2_proximity` to `v2Geometry.nodes.{x, y, z}` at those exact three rows.

The instantiated parameter regime matches the exact Johnson regime of the 133-bit soundness bound (`-log₂ H = 133.624793`, `-log₂ R = 133.546341`, exact rational). For each row, the 133-bit bound uses agreement threshold `T` satisfying `T / n ≥ 1.1 √(d / n)`, i.e. slack `η = 0.1 √(d / n)` strictly above the Johnson radius `√(d / n)`. In [Bridge.lean](lean-arklib/BCH/Bridge.lean), `bch25_theorem_4_6_proved` sets `eta := (1 / 10) * √(johnsonRhoMinus n d)`, proves `121 * d * n ≤ 100 * T^2` in every row (exact integer ratios `T / √(n d)` are `1.100010`, `1.102175` and `1.108717`), obtains `johnsonM = 5` and `johnsonT = 11 / 2`, and applies `johnsonSuccExceptionCount_lt_closed` to bound the exceptional set by `⌊D · (1331 / 3) · n² / d⌋`. Because `degree_lt_succ_iff_natDegree_le` equates `P.degree < d + 1` with `P.natDegree ≤ d`, `powerBatchedWord` is definitionally equal to `V2.Sound.mix`, and ArkLib returns a single exceptional set `ex` before `z` is drawn whose exact power agreement holds simultaneously for every subset `A` of size at least `T`, the bridge proves `BCH25_Theorem_4_6 K` with strict margin over `k0, k1, k2` in every row.

| Row (`Sound/Query.lean`) | `n` | `d` | `T` | `L` | `D` | `T / √(n d)` (computed) | ArkLib closed cap (proved) | `Query.lean` cap (proved) | Margin |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Row.circle` | `8,388,608` | `1,024` | `101,951` | `469` | `1` | `1.100010` | `30,488,541,178,538` | `529,212,457,110,552,515` (`k0`) | `17,357.7×` |
| `Row.first` | `2,097,152` | `255` | `25,488` | `460` | `3` | `1.102175` | `22,956,078,063,840` | `399,246,391,137,247,107` (`k1`) | `17,391.8×` |
| `Row.second` | `524,288` | `63` | `6,372` | `436` | `3` | `1.108717` | `5,807,341,176,864` | `101,599,241,861,691,146` (`k2`) | `17,495.0×` |

## 3. Restated headline bounds and genuine premise removal (CONFIRMED)

Across all 36 original-versus-`_proved` pairs, every `*.before` and `*.after` `pp.all` file produced an empty `diff -u`, and [statements.tsv](bchlink/statements.tsv) matched our clean-room output byte-for-byte. In addition, an independent Lean metaprogramming probe (`RefereeIndependent.lean`, run in a capped scope on `BUILD_HOST`, `1.72` s, `4,434,444` KiB peak RSS, `0` swaps) verified directly on the compiled environment that every one of the 36 `_proved` types has strictly one fewer binder than its original declaration and contains zero occurrences of `V2.Sound.BCH25_Theorem_4_6` anywhere in its syntax tree. None of the five files in `bchlink/BCHLink/` defines any new `structure`, `inductive` or `class`; every `_proved` theorem is a direct one-line application of the unchanged original theorem from the pinned `lean436`, `Cost2`, `fwd8` or `rev` module to `v2_proximity`.

For the three headline bounds specifically:

1. **Interactive payment bound (`R ≤ 0.7 × 2⁻¹³³`).** `V2.Sound.Geom.v2_payment_interactive_proved` ([Soundness.lean](bchlink/BCHLink/Soundness.lean), lines 32–39) takes only `(s : Payment.Statement)` and `(P : IOP.Prover v2Geometry Record.excluded)` and proves the unchanged conclusion `prob (event ...) ≤ R ∧ R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267`, where `submitLimit = (7 / 10) * (1 / 2^133)` in [Sound/Charges.lean](lean436/Sound/Charges.lean). Its `pp.all` before/after representation (`12,450` bytes) is identical after dropping `bch : BCH25_Theorem_4_6 G`.
2. **Online byte-oracle bound at `Q = 2⁹⁶` (`< 2⁻³⁷`).** `V2.Sound.Geom.v2_online_byteOracle_at_2_96_proved` (`6,378` bytes `pp.all`), `V2.Sound.GeomDec.v2_scaled_online_byteOracle_at_2_96_proved` (`6,389` bytes), `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_96_proved` (`6,394` bytes) and `V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_96_proved` (`6,247` bytes) each take only `(p : Payment.Public)`, `(env : Envelope)` and `(u : Exchange.User)` and conclude `< 1 / (2 : ℚ) ^ 37` with standard axioms only. (`forward_failure_bound_at_2_96_proved` likewise drops `bch` while retaining its original verifier, input-match and `ExactReservations` hypotheses.)
3. **Online byte-oracle bound at `Q = 2¹²⁷` (`< 2 / 5`).** `V2.Sound.Geom.v2_online_byteOracle_at_2_127_proved` (`6,200` bytes `pp.all`), `V2.Sound.GeomDec.v2_scaled_online_byteOracle_at_2_127_proved` (`6,211` bytes), `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_127_proved` (`6,216` bytes) and `V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_127_proved` (`6,069` bytes) each take only `(p : Payment.Public)`, `(env : Envelope)` and `(u : Exchange.User)` and conclude `< 2 / 5` with standard axioms only.

In [Cost.lean](bchlink/BCHLink/Cost.lean) and [Refinement.lean](bchlink/BCHLink/Refinement.lean), the remaining non-proximity hypotheses (sampling, restoration and Poseidon2 semantic error in `Cost2`; `ExactReservations` in `fwd8`; and the caller, history, library and allocation premises of the reverse implication in `TopReverse`, though not in `wire_bound_proved`) remain unchanged and are disclosed accurately in [BCHLINK.md](BCHLINK.md).

## 4. Clean recompilation from an empty object directory (CONFIRMED)

On `BUILD_HOST`, we copied `docs/v2-128/{bchlink,lean-arklib/BCH,refine/rev}` from revision `686d29159f51` into a new sibling directory and executed [check.py](bchlink/check.py) from a completely empty `lib/` object directory against the verified pinned caches (`FORWARD`, `COST`, `COST2`, Aeneas `0d21a9ec`, Mathlib `9d581dff`, verifier `Funs.lean` `d43f8547`, nine-definition `FunsExternal.lean` `85c5228c`, all 581 source and `.olean` hashes in [cache.tsv](bchlink/cache.tsv)). Every invocation ran sequentially inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` using Lean `4.36.0-rc2` (`b35cb10cf2ce`) with `lake env lean -j1 -M7000 -DElab.async=false`.

All **201 targets** compiled with exit status `0`, `0` swaps, `0` errors and `0` `sorry` (measured total wall time `394.02` s across individual invocations; overall peak RSS `5,249,428` KiB on `rev/RevSemantic.lean`). All 181 vendored files compiled in `298.52` s summed wall time with peak RSS `1,690,096` KiB (`Johnson/Curves.lean`). Regenerated `statements.tsv`, `axioms.tsv`, `BCH.proved` and `V2.Sound.Geom.v2_online_byteOracle.used` were byte-identical to the committed files.

### Key bridge, proximity and audit targets (measured, empty `lib/`)

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix | `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `BCH/Bridge.lean` | 0 | 1.68 | 3,148,920 | 0 | `f868b9213adc` | Standard 3 only |
| `BCHLink/Proximity.lean` | 0 | 1.35 | 3,726,704 | 0 | `810879d534c5` | Standard 3 only |
| `BCHLink/Soundness.lean` | 0 | 1.57 | 3,739,236 | 0 | `388c0fc60428` | Standard 3 only (19/19) |
| `BCHLink/Cost.lean` | 0 | 1.44 | 3,755,512 | 0 | `6865e2d02560` | Standard 3 only (5/5) |
| `BCHLink/Refinement.lean` | 0 | 2.06 | 4,419,392 | 0 | `67655a26d217` | Standard 3 (7) / +5 host (5) |
| `BCHLink/Audit.lean` | 0 | 3.29 | 4,451,000 | 0 | `2e79d0e99b94` | 36/36 `pp.all` diffs empty |

### Deterministic 20-file random sample of the 181 vendored files (`seed = 20261220`, measured, empty `lib/`)

Every one of the 181 vendored files compiled cleanly from empty `lib/`; the table below records the 20 sampled modules from `random.Random(20261220).sample(vendor_files, 20)`.

| Vendored file (`docs/v2-128/bchlink/vendor/...`) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| `ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/ConstraintMap.lean` | 0 | 2.11 | 1,321,484 | 0 | `6e033596fe99` |
| `ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/Identity.lean` | 0 | 1.50 | 1,327,492 | 0 | `d226d5822f85` |
| `ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/SourceColumn.lean` | 0 | 1.55 | 1,338,444 | 0 | `50d4944a8373` |
| `ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/WeightedSupport/Basic.lean` | 0 | 1.03 | 1,359,140 | 0 | `421bb17ddb57` |
| `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Ordinary/FactorAssembly.lean` | 0 | 0.88 | 1,254,508 | 0 | `5db8f41efc8f` |
| `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedAdmissibility.lean` | 0 | 2.38 | 1,581,192 | 0 | `fd19961747b6` |
| `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerTupleIncidence.lean` | 0 | 1.79 | 1,604,072 | 0 | `ace4d291afb8` |
| `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/TaylorChart/PointRecognition.lean` | 0 | 1.76 | 1,539,332 | 0 | `565b0b4d9540` |
| `ArkLib/Data/Polynomial/Differential/FrobeniusEquation.lean` | 0 | 5.11 | 1,585,636 | 0 | `626e0e78c111` |
| `ArkLib/Data/Polynomial/Differential/FrobeniusTaylorWitness.lean` | 0 | 1.35 | 1,540,288 | 0 | `cd5af17d4a3c` |
| `ArkLib/Data/Polynomial/Differential/JetPrefixPresentation.lean` | 0 | 1.09 | 1,330,560 | 0 | `45e3cfac7338` |
| `ArkLib/Data/Polynomial/Differential/TaylorChart.lean` | 0 | 2.25 | 1,558,696 | 0 | `5a7178942bc0` |
| `ArkLib/Data/Polynomial/GeneratorBatch.lean` | 0 | 0.83 | 1,298,900 | 0 | `eeeed30895ea` |
| `ArkLib/ToMathlib/MvPolynomial/ClearedSubstitution.lean` | 0 | 1.71 | 1,271,992 | 0 | `ab167060e714` |
| `ArkLib/ToMathlib/Polynomial/HasseTaylor/FiniteJet.lean` | 0 | 1.44 | 1,318,788 | 0 | `1ee94c620ff2` |
| `ArkLib/ToMathlib/Polynomial/HasseTaylor/Lifting.lean` | 0 | 1.02 | 1,333,832 | 0 | `895a42287be6` |
| `ArkLib/ToMathlib/Polynomial/SparseContraction.lean` | 0 | 0.84 | 1,216,708 | 0 | `ae01df5bcb06` |
| `ArkLib/ToMathlib/RingTheory/Ideal/HeightUnder.lean` | 0 | 0.86 | 1,418,008 | 0 | `bb42d4bf7de2` |
| `ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertComap.lean` | 0 | 1.68 | 1,562,652 | 0 | `a409c79b20f3` |
| `ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertComponents.lean` | 0 | 3.48 | 1,473,532 | 0 | `ef9ba820f25f` |

## Ranked findings

1. **Low (build scope, already disclosed): focused build over 581 cached `.olean` objects.** [check.py](bchlink/check.py) recompiles all 181 vendored modules, `BCH/Bridge.lean`, all five `BCHLink/*.lean` modules and all 14 `rev/*.lean` modules from an empty `lib/` directory while verifying and reusing 581 cached `.olean` files from `FORWARD`, `COST` and `COST2` plus the pinned Aeneas/Mathlib cache. A final release replay will still need one coherent rebuild of the full dependency closure once the remaining open V2 proof obligations close.
2. **Low (pin-checker coverage): `pin_check.sh` does not yet hash `bchlink/` manifests.** Running `bash docs/v2-128/pin_check.sh .` passed `28/28` checks on `V2-PIN-1`, verifying the base commit, overlays, verifier ELF `86bd5702`, `Funs.lean` `d43f8547`, `lean436` manifests and `refine` runs, whereas `docs/v2-128/bchlink/{runs.tsv,statements.tsv,axioms.tsv}` are not yet wired into `pin_check.sh`. Adding them to any future pin check will keep the discharged bounds locked against drift.
3. **Informational (internal typeclass delta in `EventualGrowth.lean`).** One of the 23 modified vendored files (`ArkLib/ToMathlib/Polynomial/EventualGrowth.lean`, line 199) adds `[OrderTopology K]` to an internal section header for Mathlib `9d581dff` compatibility, which is already documented in [UPSTREAM.md](bchlink/UPSTREAM.md) and introduces zero extra assumptions into `CurveBridge.lean`, `Bridge.lean` or `BCH25_Theorem_4_6`.

## Where this comes from

All checks ran against `V2-PIN-1` (`bash docs/v2-128/pin_check.sh .` passed `28/28`) on branch `v2-128-bchref` at merge commit `686d29159f510cc63ef79b45f7e91b1f7968759f`. Clean-room Lean `4.36.0-rc2` (`b35cb10cf2ce`) compilations, `pp.all` comparisons and independent axiom probes ran on `BUILD_USER@BUILD_HOST` in a newly created sibling directory under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `0` swaps and without altering any prepared workspace or running job.
