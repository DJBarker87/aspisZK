# Porting the V2 privacy and simulation-soundness proofs to Lean 4.36.0-rc2

We ported the 248 Lean modules forming the privacy and simulation-soundness closure of `docs/v2-128/lean/P15` and `docs/v2-128/lean/P16` from Lean 4.32.0 to Lean 4.36.0-rc2 with Mathlib `9d581dff` in [docs/v2-128/lean436/Priv/](lean436/Priv/), reusing the 156 already-ported soundness modules in [docs/v2-128/lean436/](lean436/) without modifying any file outside `lean436/Priv/`. Using [check_priv_statements.py](lean436/Priv/check_priv_statements.py), we verified 1,083 definitions, 1,860 theorem or lemma statements, and 93 instance signatures across all 248 ported modules against `docs/v2-128/lean/`, confirming 209 import-only files (body byte-identical) and 39 proof- or namespace-edited files with zero unplanned statement differences. We added [V2GeomLink.lean](lean436/Priv/V2GeomLink.lean) to link both the privacy witnesses and every geometry-parametric `P16` simulation-soundness and redirect-resistance theorem directly to the concrete V2 circle geometry `v2Geometry` and `v2Codes` ([Geom/Codes.lean](lean436/Geom/Codes.lean)) together with the byte-accurate Merkle layout `v2Layout` ([Geom/Soundness.lean](lean436/Geom/Soundness.lean)), and we added [PrivAudit.lean](lean436/Priv/PrivAudit.lean) to check types and `#print axioms` on all 57 headline and linkage declarations. All 250 targets compiled single-file on `BUILD_HOST` under 6 GiB / 8 GiB memory-capped scopes with exit status `0`, zero swaps, and only standard Lean axioms matching the Lean 4.32 originals.

Target not yet established for overall V2 classical security above 128 bits without grinding within 1,300,000 CU for verification and settlement in one transaction. Bringing the `P15` privacy and `P16` simulation-soundness developments onto the same Lean 4.36.0-rc2 / Mathlib `9d581dff` toolchain as `lean436/`, `Geom/`, and `refine/` closes the toolchain split between privacy and soundness, while the remaining mathematical, modelling, and code-refinement hypotheses listed in Section 6 remain open.

## Scope and module layout in `docs/v2-128/lean436/Priv/`

The transitive import closure of `docs/v2-128/lean/P15/*` and `docs/v2-128/lean/P16/*` comprises 404 Lean modules. Of those 404 modules, 156 already reside in `docs/v2-128/lean436/` (`Sound/*`, `ZK/*`, and the soundness branches of `P4`–`P10`, including Pass 15's repaired `P6/Free.lean` and `P6/Noise.lean`). We placed the remaining 248 modules in `docs/v2-128/lean436/Priv/`, leaving `docs/v2-128/lean/`, `docs/v2-128/lean436/{Sound,ZK,P4..P10,Compat,Cost,Geom}/`, `docs/v2-128/refine/`, and `docs/v2-128/funds/` untouched. Because every `Priv/` module imports the shared 156 soundness modules directly from `lean436/`, `Priv/` and `Geom/` share the exact same `Geometry`, `Codes`, `Payment.relation`, `Packing`, `Layout`, `Run.Paths`, `Online.checked`, and `BCH25_Theorem_4_6` definitions.

| Directory | Ported files | Import-only (body byte-identical) | Proof or namespace edits | Body diff lines | Role in closure |
| --- | ---: | ---: | ---: | ---: | --- |
| `Priv/P5/` | 1 | 0 | 1 | `+6 / -4` | Raw row distributions (`RawRows`) |
| `Priv/P6/` | 8 | 7 | 1 | `+4 / -1` | Masking algebra and Merkle forest indexing |
| `Priv/P7/` | 12 | 10 | 2 | `+7 / -5` | Mask sampling, pencils, linear projections |
| `Priv/P8/` | 18 | 13 | 5 | `+27 / -14` | Coordinates, observers, slot allocation, tree inputs |
| `Priv/P9/` | 39 | 35 | 4 | `+12 / -8` | Tagged queries, domains, trace and line probabilities |
| `Priv/P10/` | 26 | 22 | 4 | `+3 / -4` | Clearing, circle and base polynomials, trace conditioning |
| `Priv/P11/` | 27 | 24 | 3 | `+7 / -2` | Single-payment masked observation, stopping, helper rows |
| `Priv/P12/` | 58 | 55 | 3 | `+9 / -6` | Polynomial bases, probes, opening guards, direct/low/high bounds |
| `Priv/P13/` | 27 | 23 | 4 | `+13 / -7` | Hash-tree disclosure, saved slots, payment privacy cost |
| `Priv/P14/` | 20 | 14 | 6 | `+36 / -17` | Adaptive campaign hybrid, replay, measure bounds, `Owner` |
| `Priv/P15/` | 2 | 2 | 0 | `+0 / -0` | Trailing free-column disjointness and real withdrawal witness |
| `Priv/P16/` | 9 | 4 | 5 | `+60 / -50` | Public-byte binding, adaptive soundness, simulator coupling, `SimSound`, `Numerics`, `NonVacuity`, `Audit` |
| `Priv/Referee/` | 1 | 0 | 1 | `+31 / -19` | `SoundGeometry` (`probeGeometry`, `probeCodes`, imported by `P15/NonVacuity`) |
| `Priv/V2GeomLink.lean` | 1 (new) | — | — | — | Linkage of privacy and `P16` headline theorems to `v2Geometry`, `v2Codes`, `v2Layout` |
| `Priv/PrivAudit.lean` | 1 (new) | — | — | — | Combined `#check` and `#print axioms` audit of 57 declarations |
| **Total** | **250** | **209** | **39** | **`+215 / -137`** | **248 ported + 2 new** |

## Complete list of import, namespace, and proof-only changes

All 248 ported modules keep their internal Lean namespaces (`V2.ZK.*`, `V2.SimSound.*`, `V2.Referee.Sound`) unchanged so that every fully qualified theorem name matches `docs/v2-128/lean/`. Only two systematic mechanical adjustments affect imports or namespaces.

1. **Module import prefixing (248 files)**: every `import X.Y` whose target module lives in `docs/v2-128/lean436/Priv/` was rewritten to `import Priv.X.Y`. Imports pointing to the 156 shared soundness modules in `docs/v2-128/lean436/` remain unprefixed (`import Sound.*`, `import ZK.*`, `import P4.*` through `import P10.*`).
2. **Removed `PMF.uniformOfFintype` alias (4 files, 1 statement-level)**: as recorded in [PORT436.md](PORT436.md), Mathlib `9d581dff` removed the `PMF`-valued `PMF.uniformOfFintype`, which [Compat/PMFUniform.lean](lean436/Compat/PMFUniform.lean) restores as `V2.ZK.uniformOfFintype` (already imported through `ZK/Uniform.lean`). Dropping the `PMF.` prefix resolved four sites without altering mathematical meaning:
   * `Priv/P8/Coordinates.lean` (lines 38 and 41): the sole statement-level namespace adjustment across all 248 modules, replacing `PMF.uniformOfFintype` with `uniformOfFintype` in the signature of `helperPairOnto`.
   * `Priv/P7/Pencil.lean` (line 13) and `Priv/P8/Computation.lean` (line 66): `local notation "μ" => PMF.uniformOfFintype Pool` changed to `local notation "μ" => uniformOfFintype Pool`.
   * `Priv/P10/Trace.lean` (line 75): `let μ := PMF.uniformOfFintype Pool` changed to `let μ := uniformOfFintype Pool` inside the proof of `fromThree`.

Running `python3 docs/v2-128/lean436/Priv/check_priv_statements.py` confirmed zero other statement or definition changes across all 1,083 definitions, 1,860 theorem or lemma statements, and 93 instance signatures. In particular, every headline theorem in `P14/Owner`, `P15/FreeDisjoint`, `P15/NonVacuity`, `P16/Binding`, `P16/AdaptiveSound`, `P16/SimSound`, `P16/Numerics`, and `P16/NonVacuity` is byte-identical to its Lean 4.32 original.

The 39 non-identical files contain `+215 / -137` body diff lines across seven recurring categories of Lean 4.32 to Lean 4.36.0-rc2 / Mathlib `9d581dff` drift.

| Category | Files | Body diff | Summary of proof-only changes |
| --- | --- | ---: | --- |
| `PMF.uniformOfFintype` namespace | `P7/Pencil`, `P8/Coordinates`, `P8/Computation`, `P10/Trace` | `+5 / -5` | Drop `PMF.` prefix so `uniformOfFintype` resolves to `V2.ZK.uniformOfFintype` |
| Kernel reduction avoidance (`ZMod`, `Fin`, `Nat.pow`, `replaySlots`, `Fintype`) | `Referee/SoundGeometry`, `P8/Allocation`, `P9/Trace`, `P9/Lines`, `P13/Saved`, `P13/Cost`, `P14/Measure` | `+68 / -45` | Polymorphic cardinality helpers (`cardZ`, `cardProd`, `cardProd5`), polymorphic `quad_irred_of_card`, `generalize (2 : ℕ) = b` before exponent rewrites, explicit `let` alignment before `keptAt`, avoiding `let d` inside `Fintype (Future ...)` |
| `List.ofFn` / `width` unfolding drift | `P6/Forest`, `P8/TreeInputs`, `P9/Tagged`, `P9/Domains`, `P13/HashTree`, `P14/Step`, `P14/ReplayDeep` | `+14 / -11` | Omit `width` / `Forest.width` from `simp only [..., List.length_ofFn]`, then `unfold width; split` |
| Implicit-transparency annotations and `unfold` before `rw` | `P7/Sampling`, `P8/Observer`, `P11/Observation`, `P11/Stopped`, `P12/BaseOpen`, `P12/Leaves`, `P14/Attempted` | `+52 / -17` | Explicit `let` / `change` type annotations on projections, `unfold` before `rw [dif_pos ...]` or `rw [hit]` |
| Tactic and heartbeat fixes | `P5/RawRows`, `P12/Guard`, `P16/Binding`, `P16/AdaptiveSound`, `P16/SimSound` | `+68 / -55` | `by_cases` instead of lambda-bound `split`; explicit `cases operation ...`; `; rfl` on `atSlot_normStmt`; `by_cases` + `congrArg` in `AdaptiveSound`; direct `ENNReal.tsum_le_tsum` union bound (`yes_union4`) in `simSoundExtractable` avoiding `Decidable` `whnf` timeouts |
| Mathlib name or redundancy drift | `P10/Clearing`, `P10/Circle`, `P10/Base`, `P11/Payment` | `+3 / -4` | `MvPolynomial.coeff s P` to `P.coeff s`; remove redundant `decide` after `convert`; qualify `LinearMap.prod_apply` |
| Recursion-depth option only | `P13/Disclosure`, `P14/Match`, `P14/Hybrid`, `P16/SimCore`, `P16/SimOracle` | `+5 / -3` | Set `set_option maxRecDepth 4096` (up from default or `2048`) |

### Recorded memory-limit failures and replacements

Under the single-file 6 GiB / 8 GiB cgroup cap (`-M7000 -j1`), six ported modules initially tripped Lean 4.36's interpreter or kernel memory ceiling without swapping. In each case we isolated the offending declaration, inspected its reduction shape, and replaced the proof step symbolically rather than raising the memory cap.

| Module | Failed SHA-256 (prefix) | Failed exit / wall / peak RSS / swaps | Root cause and symbolic replacement | Passing SHA-256 (prefix) | Passing wall / peak RSS / swaps |
| --- | --- | --- | --- | --- | --- |
| `Priv/Referee/SoundGeometry.lean` | `e7266a19d154` | `134` / `29.43 s` / `7,239,584 KiB` / `0` | Interpreter reduced `ZMod (2^31 - 1)` inside `quadM_irred` and `ZMod.card`; replaced with polymorphic `quad_irred_of_card` and `pow_card_zmod` plus explicit typing on `AdjoinRoot.eval₂_root` | `8c4bc76f0dbc` | `5.33 s` / `3,272,056 KiB` / `0` |
| `Priv/P9/Trace.lean` | `b6e51deba438` | `1` / `25.02 s` / `7,168,540 KiB` / `0` | Kernel reduced `ZMod p` via `ZMod.card` inside `guessBase`; replaced with polymorphic `cardZ (n : ℕ) [NeZero n]` | `3e36a27c2273` | `2.65 s` / `3,598,928 KiB` / `0` |
| `Priv/P9/Lines.lean` | `927fc2149f21` | `1` / `29.69 s` / `7,168,692 KiB` / `0` | Kernel reduced `Fin 524288 × Fin 4` in `predict21`; replaced with polymorphic `cardProd (a b : ℕ)` | `09c4e29111c9` | `1.42 s` / `3,612,528 KiB` / `0` |
| `Priv/P13/Saved.lean` | `781a08e05113` | `1` / `24.10 s` / `7,168,624 KiB` / `0` | Differing implicit `@Function.comp` types on `x ∘ reserve` forced kernel unfolding of `wholeAt` (`8 * widthAttempt = 100,665,232` slots) in `stored`; aligned via explicit `let y`, `let p`, and `hwhole : ... = wholeAt ... := rfl` before applying `keptAt` | `5089568ad6fb` | `1.51 s` / `3,666,236 KiB` / `0` |
| `Priv/P13/Cost.lean` | `b83aad9d0b11` | `1` / `22.83 s` / `7,168,588 KiB` / `0` | Local `let d := x (saltSlot i j)` triggered kernel comparison of `Fintype (Future (R ...) n)` instances in `paymentCost`; passed `x (saltSlot i j)` directly | `f781c1194d13` | `1.82 s` / `3,693,760 KiB` / `0` |
| `Priv/P14/Measure.lean` | `0d430371b6db` | `1` / `245.30 s` / `7,168,196 KiB` / `0` | Kernel reduced `Parent = Fin 2097151` in `prob_B4c` alongside deep recursion at lines 442 and 838; replaced with polymorphic `cardProd5` and `set_option maxRecDepth 4096` | `cb27e0ef8a62` | `208.06 s` / `4,878,560 KiB` / `0` |

## Linking ported privacy and simulation soundness with `v2Geometry`

In `P14` and `P15`, the headline privacy theorems (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`) do not quantify over an external `Geometry` argument in their conclusion, because each honest payment witness `V2.ZK.Campaign.Seeded.Online.Witness` packages its own `Geometry` and `Valid (Payment.relation s D)` trace. By contrast, every `P16` simulation-soundness and redirect-resistance theorem (`simSoundExtractable`, `simSoundUnforgeable`, `simSoundExtractable_owner`, `simSoundUnforgeable_owner`, and the nine `redirect_*` corollaries) is explicitly parametric over `(D : Geometry M F G)` with `C₀ : Codes D`, `packing`, `layout`, `hp : Run.Paths layout`, and `scan`. In `P15/NonVacuity.lean` and `P16/NonVacuity.lean`, the Lean 4.32 originals instantiated those theorems on the synthetic `probeGeometry` and a zero-decoder `p16Layout`.

In [V2GeomLink.lean](lean436/Priv/V2GeomLink.lean), we linked both theorem families directly to the concrete V2 circle geometry `v2Geometry` and its code-existence witness `v2Codes` ([Geom/Codes.lean](lean436/Geom/Codes.lean)), together with `v2EquivF`, `v2Packing`, the byte-accurate little-endian Merkle layout `v2Layout` (`v2Paths : Run.Paths v2Layout`), and `v2Scan` ([Geom/Soundness.lean](lean436/Geom/Soundness.lean)).

* **Exact relation agreement (proved)**: because `v2Geometry.b = algebraMap M F = probeGeometry.b` definitionally (`v2Geometry_b_eq`), `Payment.relation s v2Geometry` equals `Payment.relation s probeGeometry` by `rfl` (`payment_relation_v2Geometry`). Hence `P15`'s concrete masked withdrawal trace `wTraceLog` satisfies `Valid (Payment.relation wStmt v2Geometry) wTraceLog` (`wTraceLog_valid_v2`).
* **Real-V2 witness and privacy instantiations (proved)**: `wWitness_v2` constructs the honest payment witness directly over `v2Geometry` and `v2EquivF`, `wRealWitnesses_v2` proves `RealWitnesses v2EquivF wFamily wWitness_v2 wActOf`, and `v2_campaignPrivacy_one`, `v2_ownerPrivacy130`, `v2_ownerPrivacy`, and `v2_ownerPrivacyMaxN` instantiate all four headline privacy theorems on `wWitness_v2` (giving total variation distance at most `2^-130` at `n = k = p = 2^20`, `q = 2^96`, and at most `2^-128` up to `n = 4,962,934`).
* **Real-V2 simulation soundness and redirect resistance (proved)**: `v2_simSoundExtractable` and `v2_simSoundUnforgeable` discharge all seven geometry and wire-layout parameters `(v2EquivF, v2Geometry, v2Packing, v2Layout, v2Paths, v2Codes, v2Scan)` for any client, leaving only `bch : BCH25_Theorem_4_6 G` on the soundness branch. We instantiated `simSoundExtractable`, `simSoundExtractable_owner`, `simSoundUnforgeable_owner` (against `v2WitnessFreePred`), and all nine redirect-resistance corollaries (`recipient`, `destination`, `delivery`, `amount`, `fee`, `nullifier`, `payout`, `asset`, and `transfer`) non-vacuously on `wWitness_v2`, and closed the combined summary `v2_geom_priv_summary` with zero open hypotheses (raw failure bound `< (6591 / 10000) * 2^-37` at `q = 2^96, n = k = p = 2^20`, work-normalised `> 133.60` classical bits).

## Measured build receipts and `#print axioms` comparison

Every module compiled on `BUILD_HOST` under `BUILD_USER` as a single-file invocation (`lean -j1 -M7000 -DElab.async=false`) inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, reusing the pinned Aeneas `0d21a9ec` / Mathlib `9d581dff` cache and the precompiled `lean436/` and `Geom/` `.olean` libraries. Total isolated workspace disk usage on `BUILD_HOST` was `171.7 MiB` (measured). No Mathlib, Rust, or SBF build ran, and `bash docs/v2-128/pin_check.sh .` passed all `28 / 28` V2-PIN-1 checks.

| Metric (measured) | Value |
| --- | --- |
| Total compiled targets ([runs.tsv](lean436/Priv/runs.tsv)) | `250` (`248` ported + `V2GeomLink` + `PrivAudit`) |
| Targets with exit status `0` | `250 / 250` |
| Sum of wall times | `1,611.46 s` (longest: `Priv/P14/Measure.lean`, `208.06 s`) |
| Maximum peak RSS | `5,708,260 KiB` (`Priv/P12/Direct.lean`, below `6 GiB` `MemoryHigh`) |
| Maximum swap across all 250 runs | `0` |
| Source SHA-256 mismatches vs committed files | `0 / 250` |
| Total `#print axioms` lines ([axioms.tsv](lean436/Priv/axioms.tsv)) | `952` (`931` `[propext, Classical.choice, Quot.sound]`, `13` `[propext, Quot.sound]`, `7` `[propext]`, `1` none) |
| Unexpected axioms (`sorryAx`, `Lean.ofReduceBool`, custom) | `0` |

Selected single-file measured receipts for the headline and linkage modules:

| Target | Exit | Wall (s, measured) | Peak RSS (KiB, measured) | Swaps | Axioms |
| --- | ---: | ---: | ---: | ---: | --- |
| `Priv/P14/Measure.lean` | `0` | `208.06` | `4,878,560` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P14/Owner.lean` | `0` | `5.45` | `3,727,280` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P15/FreeDisjoint.lean` | `0` | `15.37` | `4,007,604` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P15/NonVacuity.lean` | `0` | `40.51` | `4,015,024` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P16/SimSound.lean` | `0` | `27.59` | `4,275,420` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P16/Numerics.lean` | `0` | `4.03` | `3,765,968` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P16/NonVacuity.lean` | `0` | `2.85` | `3,747,200` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/P16/Audit.lean` | `0` | `1.79` | `3,724,100` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/V2GeomLink.lean` | `0` | `3.19` | `3,700,520` | `0` | `propext, Classical.choice, Quot.sound` |
| `Priv/PrivAudit.lean` | `0` | `2.43` | `3,724,684` | `0` | `propext, Classical.choice, Quot.sound` (57 / 57 declarations) |

Comparing [axioms.tsv](lean436/Priv/axioms.tsv) directly against the Lean 4.32 originals confirms identical axiom sets across every audited headline theorem and witness:

* **P14 headline theorems**: all five headline declarations in `docs/v2-128/lean/P14-statements.txt` (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`, `owner_campaignBound_enclosure`) print `[propext, Classical.choice, Quot.sound]` in both Lean 4.32 and Lean 4.36.0-rc2.
* **P15 non-vacuity witnesses**: all nine declarations printed in `P15/NonVacuity.lean` (`wData_validPublic`, `wTraceLog_valid`, `wTraceCoeff_normal`, `wRealWitnesses`, `nonvacuous_campaignPrivacy_one`, `nonvacuous_ownerPrivacy130`, `nonvacuous_ownerPrivacy`, `nonvacuous_ownerPrivacyMaxN`, `nonvacuous_summary`) plus `freeMap_eq_zero_of_constrained` and `validPayment_of_valid` print `[propext, Classical.choice, Quot.sound]` in both Lean 4.32 and Lean 4.36.0-rc2.
* **P16 full audit**: every one of the 65 declarations recorded in `docs/v2-128/lean/P16-statements.txt` matches its Lean 4.32 axiom set identically in Lean 4.36.0-rc2 (`65 / 65` matched, `0` mismatches, `0` missing).
* **V2GeomLink**: all 23 declarations in `Priv/V2GeomLink.lean` print `[propext, Classical.choice, Quot.sound]`.

## Remaining hypotheses and open obligations

Every theorem in `Priv/` and `V2GeomLink.lean` is proved without assuming its conclusion as a hypothesis. The explicit hypotheses and external boundaries that remain before overall V2 security is established are:

1. **External proximity theorem (`BCH25_Theorem_4_6 G`)**: carried as an explicit parameter on `simSoundExtractable`, `simSoundUnforgeable`, `v2_simSoundExtractable`, `v2_simSoundUnforgeable`, and all redirect-resistance corollaries; discharging it inside the same Lean 4.36.0-rc2 toolchain remains open as analysed in [PORT436.md](PORT436.md).
2. **Prover-to-model assumptions A1–A5 ([LEAN-P15.md](LEAN-P15.md))**: uniform sampling of field masks and nonces without rejection bias (A1), uniform random-oracle salt draws and Merkle tree blinding (A2), eager vs lazy retry-attempt derivation without timing leakage (A3), fresh per-payment CSPRNG `master_seed` discipline under non-durable per-attempt nonce storage (A4), and single-oracle modelling versus SIMD SHA-256 kernels and LogUp denominator pole handling (A5).
3. **Prover and verifier code refinement for V2-PIN-1**: proving that the pinned prover (`AspisV2Prover/Funs.lean`, `4dced9af`) refines `Wire.real` and connecting the full rewritten verifier ELF (`86bd5702`, `AspisV2/Funs.lean` `d43f8547`) and pool settlement ELF (`a0f5175f`) end-to-end to `Online.checked` and `acceptsOnTrace`.
4. **Random oracle versus concrete SHA-256**: both `Wire.real` and `P16`'s byte oracle model SHA-256 as a 256-bit random oracle; concrete SHA-256 security rests on the random-oracle heuristic rather than a standard-model reduction.
5. **Runtime and settlement boundary**: SBF compilation, Solana VM semantics, and production wallet entropy lie outside the Lean model.

## Where this comes from

| Component | Revision or SHA-256 |
| --- | --- |
| Base commit on `v2-128-zk436` | `2053c51eeef5da2c95d37d0c45ffb9b76f3e4adf` |
| Lean toolchain (`BUILD_HOST`) | `leanprover/lean4:v4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) |
| Mathlib (`AENEAS_LEAN`) | `9d581dfff2e41de989072ea63abf3daf69311520` |
| Aeneas Lean library | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) |
| `docs/v2-128/lean436/Geom/Codes.lean` | `dbb235b20b0358143f3c159f1e9f9f42a7f2662414e3ec68364098bf5fd6fd04` |
| `docs/v2-128/lean436/Geom/Soundness.lean` | `5fc6917566339fb29e3267e28416a96d3f2d70d5b1121ee217b2f71465850d0a` |
| `docs/v2-128/lean436/Priv/modules.txt` | `8e9299de6be12a57b4b5adc107c0a7c2516a66241418a5b3e933c04868289b9a` |
| `docs/v2-128/lean436/Priv/check_priv.sh` | `0316537b0cdc8347e624ed3390d99e698cbc597ffe654a19ae222db3508816d5` |
| `docs/v2-128/lean436/Priv/check_priv_statements.py` | `587704a1d604748664dd3060d4236e4d738f8ec72ef99243a56d73603758c491` |
| `docs/v2-128/lean436/Priv/V2GeomLink.lean` | `1001d28c678017ed629a6fca06fc3e6863dd773409347efb0b53ff1e957f9316` |
| `docs/v2-128/lean436/Priv/PrivAudit.lean` | `8cc59d94b6b08a11fb788605f15f5b47700333bf47e0b74c7aa475bf65a8af8c` |
| `docs/v2-128/lean436/Priv/runs.tsv` | `c9243672c49c389eea3767d767c2d7cb2451a3370b89362e0c3da1a04a8aa705` |
| `docs/v2-128/lean436/Priv/axioms.tsv` | `2f2c7c0a239c6b4a3858f16115208a19865de6630ad4483d99c5d580d2c5b254` |
| `docs/v2-128/lean436/Priv/priv.sha256` | `7ef39d82dec44c67b059904b0deb804935d9f21d7b11dd65c9d8d616105d4989` |

To verify statement identity, V2-PIN-1 compliance, and checksum integrity locally, and to replay the audit target on `BUILD_HOST` under the same single-worker 6 GiB / 8 GiB cgroup cap:

```sh
bash docs/v2-128/pin_check.sh .
python3 docs/v2-128/lean436/Priv/check_priv_statements.py
(cd docs/v2-128 && shasum -a 256 -c lean436/Priv/priv.sha256)
AENEAS_LEAN=... LEAN_BIN_DIR=... LEAN436_LIB=... PRIV_SRC=... PRIV_LIB=... PRIV_LOG=... \
  bash docs/v2-128/lean436/Priv/check_priv.sh Priv/V2GeomLink Priv/PrivAudit
```
