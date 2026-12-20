# Unifying the V2 soundness models and verifier refinement on Lean 4.36.0-rc2

I ported the 175 Lean soundness model modules covering `Sound/*` and `P4`–`P10` from Lean 4.32.0 (`docs/v2-128/lean/`) to Lean 4.36.0-rc2 with Mathlib `9d581dff` in [docs/v2-128/lean436/](lean436/), verified byte-identical definitions and theorem statements across all 175 ported modules, and rewired the verifier refinement in [docs/v2-128/refine/](refine/) to import those ported modules directly in place of its duplicated model excerpts. All 177 targets in `lean436/` (the 175 ported modules, one five-line compatibility module for `PMF.uniformOfFintype`, and the combined audit [SoundAudit.lean](lean436/SoundAudit.lean)) and all 279 refinement modules against the pinned Aeneas verifier emission compiled on `BUILD_HOST` with exit status `0`, zero swaps, and zero unexpected axioms. I also tested rebuilding the `ArkLib` BCH+25 discharge cone (`CurveBridge`, 381 non-Mathlib modules) on Lean 4.36.0-rc2 with Mathlib `9d581dff`; 193 modules compiled untouched and 14 direct root-cause failures across four upstream packages blocked the remaining 174 modules.

Target not yet established for overall V2 classical security above 128 bits without grinding within 1,300,000 CU for verification and settlement in one transaction. Unifying the soundness models and verifier refinement onto one Lean toolchain removes the duplicated model boundary between `docs/v2-128/lean/` and `docs/v2-128/refine/`, while whole-verifier equivalence to `Online.checked` and `byteOracle`, concrete payment AIR and copy-layout instantiation, shared-oracle campaign transport, prover privacy on Lean 4.36, SBF execution correspondence, and BCH+25 discharge inside the same toolchain remain open as recorded in [REFINE.md](REFINE.md), [LEAN-BCH.md](LEAN-BCH.md), and [V2-RECORD.md](V2-RECORD.md).

## What moved to `docs/v2-128/lean436/`

The original `docs/v2-128/lean/` directory holds 429 Lean files compiled under `AspisFormal`'s Lean 4.32.0 toolchain and remains untouched. I computed the transitive import closure of the thirteen top-level soundness targets (`Sound.Model`, `Sound.FreshCampaign`, `P4.Exact`, `P4.Schedule`, `P5.Extract`, `P6.CopyReader`, `P6.Win`, `P7.Spend`, `P8.Interactive`, `P8.ReaderGap`, `P9.Binding`, `P9.Wire`, and `P10.Sequential`), which together cover `V2.Sound.Record.bound`, `V2.Sound.IOP.guarantee`, `V2.Sound.IOP.registered_bound`, `V2.Sound.IOP.exact_fields`, `V2.Sound.Concrete.exact_registered`, `V2.Sound.fresh_campaign`, `V2.Sound.RO.scheduled`, `V2.Dense.extract_solution`, `V2.Sound.RO.Metered.transform`, `V2.Sound.IOP.Payment.spend`, `V2.Sound.IOP.Payment.interactive`, `V2.Sound.RO.Exchange.Strict.incompatible`, `V2.Sound.RO.Exchange.Strict.Sequential.boundBody`, `V2.Sound.RO.Exchange.Strict.Sequential.byteOracle`, `V2.Sound.RO.Exchange.Strict.Run.Online.checked`, and `V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle`, as well as every model file referenced by `docs/v2-128/refine/`.

That soundness closure consists of 175 modules from `docs/v2-128/lean/`, partitioned by folder below, plus two new helper files in `docs/v2-128/lean436/`. The 254 excluded files belong to the four-group prover privacy development (`P11`–`P13`, 121 files), privacy-only branches of `P4`–`P10` (121 files), and the 12 probe scripts in `Referee/`. A static grep over `P11/` and `P12/` confirmed zero references to `Unexplained`, `Online.checked`, `byteOracle`, `P10.Sequential`, `P9.Binding`, `P8.Interactive`, or `P7.Spend`.

| Directory | Ported files | Byte-identical to `lean/` | Proof-only edits | Purpose in soundness closure |
| --- | ---: | ---: | ---: | --- |
| `Sound/` | 35 | 30 | 5 | Abstract IOP, query, field tower, concrete payment bounds, fresh campaign |
| `ZK/` | 7 | 6 | 1 | Linear-algebraic uniformity lemmas imported via `P4/Honest` and `P5/Matrices` |
| `P4/` | 16 | 13 | 3 | Concrete exact fields, schedule, blocks, draws, minors |
| `P5/` | 26 | 23 | 3 | Dense extraction, packing, exchange, byte-oracle bookkeeping |
| `P6/` | 36 | 32 | 4 | Copy reader, payload grammar, scan bounds, noise and terminal forms |
| `P7/` | 14 | 14 | 0 | Payment spend soundness |
| `P8/` | 21 | 18 | 3 | Interactive payment soundness, reader gap, adaptive transcripts |
| `P9/` | 11 | 9 | 2 | Wire format, packet decoders, binding, sequential steps, guide |
| `P10/` | 9 | 7 | 2 | Prefix scan, draws, Merkle merges, clock, `Online.checked`, `byteOracle` |
| `Compat/` | 1 (new) | — | — | `Compat/PMFUniform.lean`, restoring the v4.32.0 `PMF` uniform distribution |
| Root (`SoundAudit.lean`) | 1 (new) | — | — | Combined import and `#print axioms` audit of all 16 headline theorems |
| **Total** | **177** | **152** | **23** | **175 ported + 2 new** |

## Statement-identity evidence and proof-only edits

I ran [check_statements.py](lean436/check_statements.py) across all 175 ported pairs between `docs/v2-128/lean/` and `docs/v2-128/lean436/`. The script parses every top-level declaration (`def`, `abbrev`, `structure`, `inductive`, `class`, `theorem`, `lemma`, and `instance`), compares every definition in full and every theorem, lemma, or instance signature up to `:=` or `by`, and requires zero mismatches. Across all 175 ported modules, 152 files are byte-identical to `docs/v2-128/lean/`, and every one of the **965** definitions, **1,071** theorem or lemma statements, and **21** instance signatures is byte-identical.

One semantic resolution detail requires explicit documentation. Between Mathlib `v4.32.0` and `9d581dff` (on 4 October 2026), Mathlib deprecated `PMF.uniformOfFintype` and aliased it to `MeasureTheory.Measure.uniformOfFinset`, which returns a `Measure` rather than a `PMF`. In [Compat/PMFUniform.lean](lean436/Compat/PMFUniform.lean) (SHA-256 `3af0e49f1bf6404ffbe96bf0a4e48a1ccfb21887aca6e44f309b193895f6b967`), I restored the exact v4.32.0 `PMF` definition as `V2.ZK.uniformOfFintype` (`fun _ => (Fintype.card α : ℝ≥0∞)⁻¹`) together with `uniformOfFintype_apply` and `mem_support_uniformOfFintype`. Adding `import Compat.PMFUniform` at line 1 of `ZK/Uniform.lean` lets the existing unqualified `uniformOfFintype` calls inside `namespace V2.ZK` resolve to `V2.ZK.uniformOfFintype` without altering a single byte of any definition or theorem statement in `ZK/*` or `P4`–`P7`, and updating line 74 of `P4/Minors.lean` from `PMF.mem_support_uniformOfFintype` to `mem_support_uniformOfFintype` keeps every statement byte-identical while preserving the exact v4.32.0 mathematical meaning.

The 23 proof-only edits total `+297 / -55` lines and fall into six mechanical categories of Lean 4.32 to 4.36.0-rc2 / Mathlib `9d581dff` drift.

| Ported file | Diff lines | Reason for proof-only change |
| --- | ---: | --- |
| `ZK/Uniform.lean`, `P4/Minors.lean` | `+2 / -1` | Import `Compat.PMFUniform` for `PMF.uniformOfFintype` removal; drop `PMF.` prefix in one proof line |
| `P4/Blocks.lean` | `+1 / -1` | Mathlib rename `Finset.prod_le_prod` to `Finset.prod_le_prod₀` |
| `Sound/Copy.lean`, `Sound/Extraction.lean`, `Sound/Reconstruction.lean`, `P5/Extract.lean`, `P6/CopyList.lean` | `+6 / -6` | Deprecated `dif_pos` inside `simp only` replaced by `j.isLt, ↓reduceDIte` or explicit `have e := dif_pos h` |
| `Sound/Field.lean`, `P6/Scan.lean`, `P6/Noise.lean` | `+39 / -14` | Avoid kernel reduction of `ZMod (2^31-1)` and `Fin 524288 × Fin 4` via polymorphic `cardM` / `cardProd` and symbolic exponent arithmetic; `set_option maxRecDepth 2048` on two `Free` lemmas in `P6/Noise.lean` |
| `Sound/Semantic.lean`, `P8/Opening.lean`, `P8/Total.lean`, `P10/Prefix.lean`, `P10/Draws.lean` | `+49 / -16` | Implicit-transparency type annotations (`let` / `change`) on `Coins D m`, `Digest`, and `(v2 e _).Y` projections |
| `P4/Draw.lean`, `P5/Book.lean`, `P5/Privacy.lean`, `P6/Terminal.lean`, `P8/Adaptive.lean`, `P9/Agreement.lean`, `P9/Guide.lean` | `+200 / -17` | Tactic and heartbeat fixes: explicit empty-event step, explicit `uniform` instantiation, case-split `sameStage` and `endGuide` without unfolding `fixedStrategy` in `simp`, and extracting `prev_single` before `obtain` |

### Recorded memory-limit failure in `P6/Scan.lean`

During the port, the original `P6/Scan.lean` (SHA-256 `a284ca9ee5975ed052b0c9c79794309cd1e802dd32acce2e542416c98a2bd2e9`) hit Lean's kernel memory ceiling inside `scan_abort` (`(kernel) excessive memory consumption detected`), exiting with status `1` after `29.61 s` at `7,168,876 KiB` peak RSS and `0` swaps under the 6 GiB / 8 GiB systemd scope. A focused isolation probe traced the blow-up to `rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]` reducing `Fin.fintype 524288` in the kernel together with a large-exponent `norm_num` step. I replaced both steps with a polymorphic helper `cardProd (a b : ℕ) : Fintype.card (Fin a × Fin b) = a * b` and a symbolic exponent derivation (`(5 : ℚ)^64 ≤ 2^177`, `856 = 177 + 679`). At the same cap, the replacement (SHA-256 `f9a00ba36a900fef9ee862e81f14615f2d0c9e4a988ce916f3567c854bdb123e`) compiled with exit status `0` in `1.97 s` at `3,139,408 KiB` peak RSS and `0` swaps, leaving the statement of `scan_abort` byte-identical.

## Removing duplicated model excerpts from `docs/v2-128/refine/`

Previously, [refine/port.py](refine/port.py) copied four field modules from `Sound/` and spliced selected declarations from `P5`–`P10` into generated `Model.lean` and `ScanModel.lean` files, while nine further refinement files contained inline `namespace V2.Sound` copies. I removed all of those duplicates so `docs/v2-128/refine/` imports `docs/v2-128/lean436/` directly, keeping the refinement proofs unchanged apart from imports and ten one-word identifier disambiguations where importing the full model brought `Exchange.pieces`, `Sequential.step`, or `Sequential.restore` into scope alongside an existing `open`.

* **Updated generator and runner**: [refine/port.py](refine/port.py) now emits only `Cells.lean` (reusing the three symbolic square cells `h31`, `h32`, `h62` from `lean436/Sound/Powers.lean`) and asserts that zero files in `refine/*.lean` contain `import Model`, `import ScanModel`, or `namespace V2.Sound`. [refine/check.sh](refine/check.sh) adds `LEAN436_LIB` to `LEAN_PATH`.
* **Replaced generated model imports (2 files)**: `Word.lean` (`import Model` → `import P10.Merkle`) and `Query.lean` (`import ScanModel` → `import P10.Prefix`).
* **Deleted inline `V2.Sound` excerpts and imported ported models (9 files)**: `CircleDraw.lean` (`Sound.Record`), `FoldPolynomial.lean` (`P9.Packet`), `Leaves.lean` (`P9.Wire`), `Line.lean` (`P10.Prefix`), `Polynomial.lean` (`P9.Packet`), `Reduction.lean` (`P4.Blocks`), `Replay.lean` (`P5.Packing`), `RetryLoop.lean` (`P10.Prefix`), and `WireFormat.lean` (`P9.Wire`).
* **One-word identifier disambiguations (10 files, 11 lines total)**: `Polynomial.lean` (`IOP.Sequential.restore`), `Reader.lean`, `Queries.lean`, `Read27.lean`, `ReadSpecial.lean`, `OrdinaryPosition.lean`, `TaggedStep.lean` (`Sequential.step`), `TaggedFrame.lean` (`Strict.Sequential.pieces`), `RoundFrames.lean` (`Sequential.pieces`), and `QueryPosition.lean` (`Sequential.pieces`, `Sequential.step`).

The standalone file `refine/StdSemantics.lean` (which targets the separate four-function `library4.py` overlay described in [REFINE.md](REFINE.md)) imports only `AspisV2.Funs` and references no soundness model definitions, so it required no changes and was not recompiled against the five-function `library.py` emission.

## Measured build receipts and `#print axioms` audits

Every Lean compilation ran on `BUILD_HOST` as a single-file invocation (`lean -j1 -M7000 -DElab.async=false`) inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, reusing the pinned Aeneas `0d21a9ec` Mathlib `9d581dff` cache and the pinned five-function instantiated verifier emission (`AspisV2/Funs.olean` SHA-256 `26c7791428059d948d7bb9709cd37b7cacca27737d5325528f008483d6923c0d`). No Mathlib build ran on the Mac, and no Rust or SBF build ran. Total added disk across the two isolated workspaces on `BUILD_HOST` was `231 MiB` (`143 MiB` for `lean436` + ArkLib probe and `88 MiB` for `refine`), below the 10 GiB limit.

| Verification suite | Targets | Exit `0` | Sum of wall times | Peak RSS (target) | Swaps | Axiom lines | Unexpected axioms |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| `docs/v2-128/lean436/` ([runs.tsv](lean436/runs.tsv), [axioms.tsv](lean436/axioms.tsv)) | 177 | 177 | `381.12 s` | `4,401,552 KiB` (`P6/Noise.lean`) | 0 | 684 | 0 |
| `docs/v2-128/refine/` against `lean436/` ([port436-runs.tsv](refine/port436-runs.tsv), [port436-axioms.tsv](refine/port436-axioms.tsv)) | 279 | 279 | `647.21 s` | `5,444,300 KiB` (`HostVerifier.lean`) | 0 | 874 | 0 |
| ArkLib `CurveBridge` probe on `4.36.0-rc2` / `9d581dff` | 381 (207 attempted) | 193 | `240.90 s` | `1,904,216 KiB` (`InterleavedCode`) | 0 | — | 14 failures, 174 blocked |

In [SoundAudit.lean](lean436/SoundAudit.lean), all 16 headline soundness theorems (`Record.bound`, `IOP.guarantee`, `IOP.registered_bound`, `IOP.exact_fields`, `Concrete.exact_registered`, `fresh_campaign`, `RO.scheduled`, `Dense.extract_solution`, `Metered.transform`, `Payment.spend`, `Payment.interactive`, `Strict.incompatible`, `Sequential.boundBody`, `Sequential.byteOracle`, `Online.checked`, and `Online.byteOracle`) printed `[propext, Classical.choice, Quot.sound]`, and every one of the 684 `#print axioms` lines across all 177 modules used only subsets of those three axioms.

Across all 279 compiled refinement modules (`Cells`, `Observe1`–`Observe48`, and 230 `refine/*.lean` files, including `Audit`, `LibraryAudit`, `ScanAudit`, `PreparationAudit`, `OpeningAudit`, `Operational`, `FinalPositions`, `LastComparison`, `Allocation`, `PoseidonLoop`, and `TreeSuffix`), all 874 unwrapped `#print axioms` entries depended solely on `[propext, Classical.choice, Quot.sound]` plus the nine expected emitted external declarations of the five-function `library.py` emission recorded in [REFINE.md](REFINE.md) (`solana_hash.Hash`, `solana_hash.Hash.to_bytes`, `solana_sha256_hasher.hashv`, `alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`, `alloc.vec.Vec.as_slice`, `core.array.Array.map`, `core.mem.drop`, and `core.slice.Slice.as_chunks`), with zero `sorryAx` and zero new axioms. Every one of the 230 committed `refine/*.lean` files matches its recorded `source_sha256` in [port436-runs.tsv](refine/port436-runs.tsv).

## ArkLib BCH+25 compatibility probe on Lean 4.36.0-rc2 and Mathlib `9d581dff`

The standalone BCH+25 discharge in [docs/v2-128/lean-arklib/](lean-arklib/) targets Lean `v4.36.0` and Mathlib `fc4f59e5` (16 November 2026), which lies 20 days and 478 Mathlib commits ahead of Aeneas's pinned Lean `v4.36.0-rc2` and Mathlib `9d581dff` (27 October 2026). Static inspection of the 381 non-Mathlib modules in the transitive import cone of `ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveBridge` (`ArkLib`: 228, `VCVio`: 39, `PolyFun`: 33, `CompPoly`: 29, `ToMathlib`: 29, `ToCslib`: 13, `Cslib`: 10) found zero missing Mathlib `.olean` files in `9d581dff` (all 259 directly imported Mathlib modules exist, and 8,498 of Mathlib's files already use Lean's `module` system in `9d581dff` vs 8,572 in `fc4f59e5`), while 176 of those 259 Mathlib files changed between `9d581dff` and `fc4f59e5`.

I compiled the 381-module `CurveBridge` cone topologically on `BUILD_HOST` against Lean `4.36.0-rc2` and Mathlib `9d581dff` in single-file capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`), matching each upstream package's `lakefile` options (`autoImplicit = false` on `ArkLib`, `VCVio`, `PolyFun`; default `autoImplicit` on `Cslib` and `CompPoly`) and skipping modules with a failed dependency. Of the 381 modules, **193** compiled with exit status `0` (including all 10 `Cslib` modules), **14** failed directly on `4.36.0-rc2` / `9d581dff`, and **174** downstream modules (including `CurveBridge`) were skipped behind those 14 failures.

| Root-cause failing module (package) | Line | Wall / Peak RSS | Observed error and upstream delta (`9d581dff` vs `fc4f59e5`) |
| --- | ---: | --- | --- |
| `ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift` (`ArkLib`) | 618 | `2.62 s` / `1,334,144 KiB` | Unsolved goal; `AddMonoidAlgebra.coeff_smul_apply` unused in `simp` |
| `ArkLib.Data.MvPolynomial.JointDegree` (`ArkLib`) | 59 | `0.99 s` / `1,140,524 KiB` | `rw` failed on `(r • P.coeff e).coeff n`; `AddMonoidAlgebra` smul-coeff simp drift |
| `ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree` (`ArkLib`) | 118 | `1.22 s` / `1,242,048 KiB` | Unknown constant `Polynomial.coeff_monomial_apply` (added after `9d581dff`) |
| `ArkLib.ToMathlib.Combinatorics.Enumerative.MonomialCount` (`ArkLib`) | 139 | `1.27 s` / `1,180,288 KiB` | `rw` pattern `?a ∈ ?s ∩ ?t` failed on `e ∈ cone b ⊓ T.inf cone` |
| `ArkLib.ToMathlib.Polynomial.EventualGrowth` (`ArkLib`) | 211 | `1.53 s` / `1,405,904 KiB` | Failed to synthesise `OrderTopology K` |
| `ArkLib.Data.Polynomial.Interface` (`ArkLib`) | 76 | `1.23 s` / `1,211,212 KiB` | `Finsupp.coe_mk` / `dite_eq_right_iff` unused on `AddMonoidAlgebra.ofCoeff` |
| `ArkLib.Data.Polynomial.TaylorPrefix` (`ArkLib`) | 67 | `0.80 s` / `1,302,512 KiB` | `rw` failed to find `Finsupp.single` pattern after earlier `simp` |
| `ArkLib.Data.Polynomial.FrobeniusContraction` (`ArkLib`) | 57 | `1.03 s` / `1,331,360 KiB` | Lean `4.36.0-rc2` → `4.36.0` `induction` alternative name (`Expected h`, got `ind`) |
| `CompPoly.ToMathlib.MvPolynomial.Equiv` (`CompPoly`) | 104 | `1.60 s` / `1,153,060 KiB` | Unsolved `case add` goal; `AddMonoidAlgebra.coeff_add` / `Finsupp.add_apply` drift |
| `CompPoly.Univariate.Basic` (`CompPoly`) | 696 | `5.01 s` / `1,272,860 KiB` | Lean `4.36.0-rc2` → `4.36.0` eliminator elaboration (`expected type is not available`) |
| `ToMathlib.Data.List.Count` (`VCVio`) | 29 | `0.63 s` / `921,620 KiB` | Unknown constant `List.countP_ofFn` (added after `9d581dff`) |
| `ToMathlib.MeasureTheory.Measure.Coupling.Maximal` (`VCVio`) | 191 | `1.06 s` / `1,297,260 KiB` | `rw` failed on `(∑ a ∈ F, ...) (Prod.fst ⁻¹' s)` (`Measure` sum-application simp drift) |
| `PolyFun.PFunctor.Free.Measure` (`PolyFun`) | 115 | `1.10 s` / `1,308,636 KiB` | Unsolved goal `0 Set.univ ≤ 1`; `FunLike.coe_zero` unused on `Measure` |
| `PolyFun.Control.Monad.Measure.Event` (`PolyFun`) | 169, 465 | `1.23 s` / `1,311,568 KiB` | `propext` mismatch on set membership; missing `IsSMulApply ℝ≥0∞ (Measure Prop)` |

The 14 root-cause failures (26 error lines total across `ArkLib` with 8 files, `CompPoly` with 2, `VCVio` with 2, and `PolyFun` with 2) fall into four narrow upstream deltas between `4.36.0-rc2` (`9d581dff`) and `4.36.0` (`fc4f59e5`). Six files fail from Mathlib's `Polynomial`, `AddMonoidAlgebra`, and `Finsupp` refactor (including the newly added `Polynomial.coeff_monomial_apply`), three files fail from Mathlib's `Measure` `FunLike` and `IsSMulApply` refactor, three files fail from other Mathlib additions or rewriting changes (`List.countP_ofFn`, `OrderTopology`, and `Finset.inf` intersection rewriting), and two files fail from Lean core `4.36.0-rc2` to `4.36.0` `induction` and eliminator changes (`CompPoly.Univariate.Basic` and `FrobeniusContraction`).

Two repair paths can bring the BCH+25 discharge and verifier refinement onto one Lean toolchain.

* **Patch the four upstream packages on Lean `4.36.0-rc2` / Mathlib `9d581dff` (estimated 1 to 3 job-days, not recommended)**: repairing the 14 direct root-cause files (26 error sites) unblocks the 174 skipped downstream modules, which are expected to expose an estimated 10 to 25 further sites of the same four upstream deltas (mostly `AddMonoidAlgebra` and `Measure` `simp` calls) before `CurveBridge` and `BCH/Bridge.lean` compile. This path requires carrying patched forks of four upstream packages (`ArkLib`, `CompPoly`, `VCVio`, `PolyFun`).
* **Bump Aeneas's Lean backend from `4.36.0-rc2` (`9d581dff`) to `4.36.0` (`fc4f59e5`) (estimated 0.5 to 1.5 job-days, recommended)**: `ArkLib`, `CompPoly`, `VCVio`, `PolyFun`, `Cslib`, and [docs/v2-128/lean-arklib/BCH/](lean-arklib/BCH/) already compile unmodified on `4.36.0` with Mathlib `fc4f59e5`, so unifying on `4.36.0` avoids maintaining any upstream forks and requires only rebuilding the pinned `Aeneas` Lean support library (`0d21a9ec`) and replaying `lean436/` and `refine/` across a 20-day Mathlib delta.

## Where this comes from

| Component | Revision or SHA-256 |
| --- | --- |
| Base commit on `128-bit` | `497c9cda3069890af481001ec35ed1ce8ea345dd` |
| Branch `v2-128-port436` (`lean436` port commit) | `c1b8828c11fc43a4c0a18c945c940c4244000eb1` |
| Branch `v2-128-port436` (`refine` migration commit) | `733e46a07b1cc5af00b17ac199dea5a3584f4263` |
| Lean toolchain (`BUILD_HOST`) | `leanprover/lean4:v4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) |
| Mathlib (`AENEAS_LEAN`) | `9d581dfff2e41de989072ea63abf3daf69311520` |
| Aeneas Lean library | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) |
| Instantiated verifier object (`AspisV2/Funs.olean`) | `26c7791428059d948d7bb9709cd37b7cacca27737d5325528f008483d6923c0d` |
| ArkLib probed packages (`lean-arklib`) | `ArkLib` `08dd9464aa25`, `CompPoly` `ab99722d7325`, `VCVio` `a67dc14a18c8`, `PolyFun` `ecbda703308f`, `cslib` `22b39634cb3d` |
| `docs/v2-128/lean436/runs.tsv` | `8a63eafea0bfae1cd58f08c5b8e83e41f31298c309a8faeb34854fde211e7bf2` |
| `docs/v2-128/lean436/axioms.tsv` | `1760f332c9c00e1c92013ccbae0e8bfd04631d7afed9342a6fb3577186b32462` |
| `docs/v2-128/lean436/check_statements.py` | `b7e4614373a8623aaaedccc4f5eeacbd00dae1c0dfb2b5bbf27db1d28d71965b` |
| `docs/v2-128/lean436/SoundAudit.lean` | `9a28e823bfe7734ac1f9d29812685ef9b25de4b0aaffeb9700e41e755b0ab153` |
| `docs/v2-128/refine/port436-runs.tsv` | `4ebb1e7c76f27417b2dc00a666ab0192d82f7e11b49496edbad8b3d452a96fc0` |
| `docs/v2-128/refine/port436-axioms.tsv` | `c0e187de131afee3061cedbfb2697475b96303f6b6cd9347c038fd0f0a4d8c67` |

To verify statement identity locally and reproduce a focused build on `BUILD_HOST` under the same single-worker 6 GiB / 8 GiB cgroup cap:

```sh
python3 docs/v2-128/lean436/check_statements.py
AENEAS_LEAN=... LEAN_BIN_DIR=... docs/v2-128/lean436/check.sh SoundAudit
AENEAS_LEAN=... LEAN_BIN_DIR=... LEAN436_LIB=... docs/v2-128/refine/check.sh OpeningAudit LibraryAudit
```
