# Independent Referee Report: Lean 4.36.0-rc2 Privacy and Simulation-Soundness Port

**Verdict: ACCEPT-WITH-SCOPE.** The 248 ported Lean modules, [V2GeomLink.lean](lean436/Priv/V2GeomLink.lean), and [PrivAudit.lean](lean436/Priv/PrivAudit.lean) in `docs/v2-128/lean436/Priv/` (merged at commit `de08c00bbc9` on branch `v2-128-zk436ref`) preserve the mathematical definitions, theorem statements, and axiom dependencies of the refereed Lean 4.32 privacy (`P14`, `P15`) and simulation-soundness (`P16`) proofs. Every one of the 250 modules compiled from a completely empty `Priv` object directory on `BUILD_HOST` under individual `6 GiB / 8 GiB` memory-capped scopes (`MemorySwapMax=0`) with exit status `0`, zero swaps, peak RSS `5,718,848 KiB`, zero `sorry`, and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]` or subsets thereof). Independent line-by-line diffing across all 248 ported files, combined with live `set_option pp.all true` comparison across 59 headline, replaced, notation-affected, and core declarations in Lean 4.32 and Lean 4.36.0-rc2, confirms zero unplanned semantic statement changes and zero new hypotheses across all six memory-limit proof replacements. Scope conditions remain because `V2GeomLink.lean` instantiates simulation soundness against `Geom/Soundness.lean`'s unscaled `v2Layout` and opaque `v2EquivF` / `v2Packing` bijections rather than `GeomDec`'s stereographically scaled layout and explicit challenge decoders, `check_priv_statements.py` truncates statements at `let ... :=` (causing `PORT436-PRIV.md` to misclassify `P10/Trace.lean:75` as a proof edit), the 11 concrete owner-budget and redirect instantiations in `V2GeomLink.lean` inherit `P16/NonVacuity.lean`'s `r = 0` client, and `PORT436-PRIV.md` mis-paraphrases Pass 15 assumptions A1 and A2.

Target not yet established for more than 128 bits of classical security without grinding within `1,300,000` compute units for verification and pool settlement in one Solana transaction on the pinned `V2-PIN-1` verifier ELF `86bd5702` (`AspisV2/Funs.lean`, `d43f8547`). Establishing that contract still requires extending simulation soundness to `GeomDec`'s stereographically scaled wire layout and explicit decoders, proving accepted-run verifier refinement (`AspisV2/Funs.lean` `d43f8547`) and prover privacy refinement (`AspisV2Prover/Funs.lean` `4dced9af`) under Pass 15 assumptions A1 to A5, linking the ArkLib proof of `BCH25_Theorem_4_6 G` into the same Lean 4.36 build, accounting for the SHA-256 birthday collision ceiling and Poseidon2 semantic assumptions, and covering the SBF compiler, Solana runtime, wallet entropy, and pool settlement boundary.

## Summary of Referee Checks

Before auditing `docs/v2-128/lean436/Priv/`, I ran `bash docs/v2-128/pin_check.sh .` in the worktree at commit `de08c00bbc9`. All 28 `V2-PIN-1` checks passed with 0 failures (base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, rewritten verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, `AspisV2Prover/Funs.lean` `4dced9af`, superseded ELF `26413556` excluded), and `(cd docs/v2-128 && shasum -a 256 -c lean436/Priv/priv.sha256)` verified all 255 entries.

| Check | Status | Key evidence |
| --- | --- | --- |
| 1. Independent statement diff across all 248 ported modules and `pp.all` comparison | **CONFIRMED** (with Finding 2 on script/doc) | Independent diffing confirms `209` body-identical files, `39` modified files (`+215 / -137` body lines), `0` import anomalies beyond `Priv.` prefixing, and `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. Live `pp.all` comparison across `59` declarations (`5,989` output lines each in Lean 4.32 and 4.36.0-rc2) matches byte for byte (`46/59` raw, `59/59` after normalising Mathlib's `Semifield` diamond, `_referee`/`_priv` instance suffix, and `@PMF.uniformOfFintype` → `@V2.ZK.uniformOfFintype`). One statement-level edit (`Priv/P10/Trace.lean:75`, `fromThree`) was missed by `check_priv_statements.py` due to `let ... :=` truncation. |
| 2. Six memory-limit proof replacements | **CONFIRMED** | Line-by-line diffing and `pp.all` comparison confirm all six modules (`Referee/SoundGeometry`, `P9/Trace`, `P9/Lines`, `P13/Saved`, `P13/Cost`, `P14/Measure`) contain proof-only symbolic replacements (plus `set_option maxRecDepth 4096` in `Measure.lean`), prove the identical statements with zero new hypotheses, and recompile cleanly under `4.88 GiB` RSS. |
| 3. `V2GeomLink.lean`: `Payment.relation` geometry independence and carried hypotheses (A1 to A5) | **PARTIAL** (Findings 1, 3, 4) | `Payment.relation` independence from `Geometry` is genuine: an independent Lean probe proves universal geometry independence via prime-field uniqueness of `M →+* F` and proves that corrupting cell `(0, 0)` invalidates `Valid (Payment.relation s v2Geometry)` for every statement `s` and valid witness `t`, while proof acceptance in `acceptsOnTrace` and `IOP.Accept D` genuinely uses the full geometry `D`. The general wrappers `v2_simSoundExtractable` and `v2_simSoundUnforgeable` carry the exact refereed hypotheses and nothing weaker, and the privacy theorems inherit `Wire.real` and A1 to A5 verbatim. Scope limits remain because `V2GeomLink.lean` targets `Geom/Soundness.lean`'s unscaled `v2Layout` and opaque `v2EquivF`/`v2Packing` rather than `GeomDec`, its 11 owner/redirect instantiations use `repeatPayClient (2^20)` (`r = 0`, vacuous LHS), and `PORT436-PRIV.md:119` mis-paraphrases A1 and A2. |
| 4. Headline `#print axioms` equality with Lean 4.32 | **CONFIRMED** | Every audited declaration matches Lean 4.32 identically: `59/59` in live `pp432` vs `pp436`, `65/65` in `P16-statements.txt`, `5/5` `P14` headlines, `88/88` `P11`, `207/207` `P12`, `106/106` `P13`, `57/57` in fresh `PrivAudit.lean`, and `23/23` in fresh `V2GeomLink.lean`. Zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms. |
| 5. Empty-object-dir recompilation in capped scopes (30+ sample; full 250 rebuilt) | **CONFIRMED** | All `250 / 250` targets in `Priv/modules.txt` (including all headlines and all six replaced modules) compiled from a completely empty `lib/` directory on `BUILD_HOST` in individual `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (`exit 0`, sum wall `1,655.06 s`, elapsed `989.3 s` at 2 workers, max peak RSS `5,718,848 KiB`, `0` swaps). |

## Ranked Findings

### Finding 1 (Medium, scope boundary): `V2GeomLink.lean` binds to `Geom`'s unscaled `v2Layout` and opaque challenge bijections rather than `GeomDec`

`Priv/V2GeomLink.lean` imports `Geom.Soundness` rather than `GeomDec.Soundness` and specialises `wWitness_v2`, `v2_simSoundExtractable`, and `v2_simSoundUnforgeable` to `v2EquivF`, `v2Packing`, and `v2Layout` (`Geom/Soundness.lean:55-58,127-146`). As established in [REFEREE-GEOM.md](REFEREE-GEOM.md) (Findings 1 and 2) and resolved for standalone soundness in [REFEREE-GEOMDEC.md](REFEREE-GEOMDEC.md), `v2Layout` decodes raw C1 and C2 Merkle leaves without the fibre-dependent factor $(1 + t_{u,s}^2)^{512}$ that `v2Geometry.inv₀` divides out, so `Run.Online.accepted` at `(v2Geometry, v2Layout)` rejects unscaled honest leaves accepted by the pinned verifier (`AspisV2/Funs.lean`, `d43f8547`). In addition, `v2EquivF := (Fintype.equivFin F).symm` and `v2Packing := (RO.encodable v2EquivF v2Geometry).some` rely on non-constructive `Classical.choice` bijections rather than `GeomDec/Decoder.lean`'s explicit coordinate decoders `v2EquivFDec` and `v2PackingDec`.

In an independent Lean 4.36.0-rc2 probe (`ref_simSound_accepts_v2EquivFDec_v2PackingDec`, exit `0`, `1.78 s`, `3,766,288 KiB` RSS, standard axioms only), I verified that `P16`'s `simSoundExtractable` already accepts `v2EquivFDec` and `v2PackingDec` without changing any `P16` file. Switching `P16` from `v2Layout` to `GeomDec`'s fibre-indexed `v2ScaledLayout` requires updating `P16`'s `RO.Layout` interface, so `V2GeomLink.lean` closes geometry vacuity inside the abstract byte-ROM model rather than providing a direct refinement target for `AspisV2/Funs.lean`.

### Finding 2 (Medium, script and reporting defect): `check_priv_statements.py` truncates statements containing `let ... :=` and misses a second statement-level `PMF.uniformOfFintype` edit

`Priv/check_priv_statements.py` delegates statement extraction to `lean436/check_statements.py:128-167`, whose `extract_statement` returns everything up to the first top-level `:=`. Across the 248 ported modules, 62 theorems contain `let ... :=` bindings inside their type signatures before the proof delimiter `:= by`; `check_priv_statements.py` truncated every one of those 62 statements at the first `let` binding and also ignored `local notation` and `set_option` declarations.

Because of that truncation, [PORT436-PRIV.md](PORT436-PRIV.md#L35-L38) reports `Priv/P8/Coordinates.lean` (`helperPairOnto`) as the sole statement-level namespace adjustment and states that `Priv/P10/Trace.lean:75` (`let μ := PMF.uniformOfFintype Pool` changed to `let μ := uniformOfFintype Pool`) lies "inside the proof of `fromThree`". In fact, line 75 sits inside the statement of `theorem fromThree` before `:= by` on line 77, and Lean's `pp.all` output for `V2.ZK.Concrete.Fibre.Base.fromThree` confirms that `have μ := @V2.ZK.uniformOfFintype` appears directly in the elaborated type. The mathematical meaning is unchanged because `Compat/PMFUniform.lean` defines `V2.ZK.uniformOfFintype` identically to Lean 4.32's removed `PMF.uniformOfFintype`, and my full-body line-by-line diff across all 248 modules confirms that zero other statements were altered.

### Finding 3 (Low, non-vacuity witness degeneracy): `V2GeomLink.lean`'s 11 owner-budget and redirect instantiations inherit `repeatPayClient (2^20)` (`r = 0`)

In `Priv/V2GeomLink.lean:180-325`, `v2_nonvacuous_simSoundExtractable_owner`, `v2_nonvacuous_simSoundUnforgeable_owner`, and all nine `v2_nonvacuous_redirect_*` theorems instantiate `t` with `repeatPayClient (2 ^ 20) : Client Unit Bool (2 ^ 20) 0`, which makes zero oracle queries (`r = 0`). As in [REFEREE-SIMSOUND.md](REFEREE-SIMSOUND.md) Finding S1, my Lean 4.36.0-rc2 probe `ref_v2GeomLink_r0_accepts_false` proves `¬ acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 z` unconditionally, so the left-hand forgery probability of all 11 concrete instantiations is identically `0`. The general wrappers `v2_simSoundExtractable` and `v2_simSoundUnforgeable` quantify universally over arbitrary adaptive `t : Client I V n r`, and my probe `ref_v2_simSoundExtractable_adaptive` instantiates `v2_simSoundExtractable` on a genuinely adaptive multi-query client (`n = 2, r = 3`) that extracts `c1_root` from an observed honest proof and queries the redirected initial absorption key. Separately, `v2_geom_priv_summary` (`V2GeomLink.lean:329-341`) carries zero open hypotheses only because its final two conjuncts assert pure rational inequalities on `simSoundBound` (`owner_simSoundBound_lt` and `owner_simSoundBound_work_normalised.2.1`) rather than the `BCH25_Theorem_4_6 G`-conditional simulation-soundness theorem.

### Finding 4 (Low, documentation drift): `PORT436-PRIV.md` mis-paraphrases Pass 15 assumptions A1 and A2

Section "Remaining hypotheses and open obligations" of [PORT436-PRIV.md](PORT436-PRIV.md#L119) summarises Pass 15 assumption A1 as "uniform sampling of field masks and nonces without rejection bias" and A2 as "uniform random-oracle salt draws and Merkle tree blinding". In the refereed source [LEAN-P15.md](LEAN-P15.md#L111-L115), A1 specifies the caller-visible `Result` surface, unfailed CSPRNG `getrandom::fill` entropy, hiding of `prove_f5w24_with_ranks` diagnostics, internal `Error::*` variants (including `sample_f_uniform_row`'s 2-try `Error::Semantic` rejection), and retry timing, while A2 specifies the fixed two-block `TRACE-NOISE` rejection window versus the prover's unbounded rejection loop (`~2^-496`-per-slot tail and timing on `2^31 - 1` hits). Assumptions A3, A4, and A5 match [LEAN-P15.md](LEAN-P15.md#L113-L115) accurately. Because the Lean 4.36 theorems use the exact ported `Wire.real` model, no formal hypothesis was weakened; the prose summary in `PORT436-PRIV.md:119` should be aligned with `LEAN-P15.md`.

## Detailed Evidence by Referee Check

### Check 1: Complete Statement Comparison and `pp.all` Audit (`CONFIRMED`, Finding 2)

An independent Python script compared all 250 `.lean` files in `docs/v2-128/lean436/Priv/` against `Priv/modules.txt` (`250 / 250` match) and against `docs/v2-128/lean/` (`248` ported modules plus `V2GeomLink.lean` and `PrivAudit.lean`; `0` overlap with the `176` shared soundness modules in `lean436/`; `51` unported files in `lean/` consisting solely of standalone `P*Audit`, unused intermediate `P4`–`P14` modules outside the `P15`/`P16` import cone, and `Referee/*Probe`). A comment-stripped lexical scan across all 250 files found `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.

Checking every `import` line across all 248 ported modules found `0` import changes beyond prefixing `Priv.` onto imports whose target resides in `docs/v2-128/lean436/Priv/`. Comparing full post-import file bodies confirmed `209` byte-identical files and `39` modified files totalling `+215 / -137` diff lines. I inspected every unified diff hunk across all 39 modified files and ran a fixed independent declaration parser that skips `let ... :=` inside theorem types (`1,083` definitions/abbreviations/structures/inductives/classes, `1,847` theorems/lemmas including `62` with `let` in the type, `93` instances). Every non-proof difference beyond `import Priv.*` falls into four exact items:

1. **Two explicit statement-level `PMF.uniformOfFintype` → `uniformOfFintype` edits**: `Priv/P8/Coordinates.lean:38` (`theorem helperPairOnto`, plus proof line 41) and `Priv/P10/Trace.lean:75` (`let μ := uniformOfFintype Pool` inside the statement of `theorem fromThree`, Finding 2).
2. **Two `local notation` edits**: `Priv/P7/Pencil.lean:13` (`local notation "μ" => uniformOfFintype Pool`, expanding in `theorem pencils`) and `Priv/P8/Computation.lean:66` (`local notation "μ" => uniformOfFintype Pool`, expanding in `theorem paymentDirections`).
3. **Implicit namespace resolution via `Compat/PMFUniform.lean`**: because `lean436/ZK/Uniform.lean` imports `Compat.PMFUniform`, every unqualified `uniformOfFintype` inside `namespace V2.ZK` resolves to `V2.ZK.uniformOfFintype` (`fun _ => (Fintype.card α : ℝ≥0∞)⁻¹`), which matches Lean 4.32's removed `PMF.uniformOfFintype` definitionally.
4. **Seven `set_option maxRecDepth 4096` increases**: module-level `2048 → 4096` in `Priv/P14/Match.lean`, `Priv/P14/Hybrid.lean`, `Priv/P14/Measure.lean`, `Priv/P16/SimCore.lean`, and `Priv/P16/SimOracle.lean`, plus declaration-attached `set_option maxRecDepth 4096 in` on `Priv/P13/Disclosure.lean:62` (`firstSeen`) and `Priv/P14/Attempted.lean:451` (`realFixed_tape_indep`).

Zero other changes appear in any definition, theorem statement, instance signature, `namespace`, `end`, `variable`, `universe`, or `open` across all 248 ported modules.

To check elaborated terms beyond surface syntax, I ran matching Lean probes with `set_option pp.all true`, `set_option pp.proofs false`, and `set_option format.width 10000` over 59 declarations (all 5 `P14` headlines, all 11 `P15` declarations, all 20 `P16` headlines and non-vacuity theorems, all 4 `PMF.uniformOfFintype` / `local notation` declarations, all 10 public declarations of the 6 memory-limit replaced modules, and 9 core definitions `Wire.real`, `Wire.interact`, `RealWitnesses`, `campaignBound`, `simSoundBound`, `freshForged`, `simExtracted`, `acceptsOnTrace`, and `Payment.relation`) under Lean 4.32.0 (`simref-p16` cache, `4.47 s`, `3,446,832 KiB` RSS) and Lean 4.36.0-rc2 (against our freshly rebuilt `Priv` `.olean`s, `1.85 s`, `3,732,300 KiB` RSS). Both runs produced `5,989` lines:

- **Raw `pp.all` byte-identical (`46 / 59`)**: includes `campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`, `owner_campaignBound_enclosure`, `simSoundExtractable`, `simSoundUnforgeable`, `simSoundExtractable_owner`, `simSoundUnforgeable_owner`, `redirect_resistance_of_fresh`, all 9 `redirect_*` corollaries, `owner_simSoundBound_lt`, `owner_simSoundBound_work_normalised`, `validPayment_of_valid`, `wRealWitnesses`, `keptAt`, `stored`, `paymentCost`, `guessBase`, and all 9 core definitions.
- **Remaining `13 / 59` declarations**: differ solely in three semantically identical ways:
  1. Mathlib's `Semifield` diamond projection (`DivisionSemiring.toSemiring` / `Semifield.toDivisionSemiring` in 4.32 vs `CommSemiring.toSemiring` / `Semifield.toCommSemiring` in 4.36) in `freeMap_eq_zero_of_constrained` (1 declaration).
  2. Auto-generated module-suffixed `Prop` instance name `instFactIrreduciblePolynomialFQuadratic_referee` → `..._priv` in `probeGeometry`, `probeCodes`, `nonvacuous_summary`, and `nonvacuous_p16_summary` (4 declarations).
  3. `@PMF.uniformOfFintype` → `@V2.ZK.uniformOfFintype` in `pencils`, `paymentDirections`, `helperPairOnto`, `fromThree`, `predict65`, `predict21`, `screen21`, and `prob_B4c` (8 declarations).

Normalising those three patterns produces an exact `5,989 / 5,989`-line byte match across all 59 declarations.

### Check 2: Audit of the Six Memory-Limit Proof Replacements (`CONFIRMED`)

Inspecting every diff hunk of the six modules that initially tripped the `6 GiB / 8 GiB` cap confirms that each change is strictly inside theorem proofs (plus `maxRecDepth 4096` in `Measure.lean`), proves the exact same statement, introduces zero new hypotheses, and compiles cleanly under `4.88 GiB` RSS in our empty-object-dir rebuild:

| Module | Replaced declarations | Proof-only change verified | Fresh rebuild wall (s) | Fresh peak RSS (KiB) | Swaps |
| --- | --- | --- | ---: | ---: | ---: |
| `Priv/Referee/SoundGeometry.lean` | `quadM_irred`, `card_C2`, `frob_root_C2`, `in_M_of_frob_fix`, `exists_cos` | Polymorphic `quad_irred_of_card`, `cardM`, `pow_card_zmod`, explicit `eval₂_root` type | `6.84` | `3,263,472` | `0` |
| `Priv/P9/Trace.lean` | `guessBase` | Local polymorphic `cardZ (n : ℕ) [NeZero n] : Fintype.card (ZMod n) = n` | `2.21` | `3,610,132` | `0` |
| `Priv/P9/Lines.lean` | `predict21` | Local polymorphic `cardProd (a b : ℕ)` and hoisted `sz` | `1.51` | `3,610,336` | `0` |
| `Priv/P13/Saved.lean` | `stored` | Local `let y`, `let p`, `hwhole : ... = wholeAt ... := rfl` before `keptAt` | `1.46` | `3,674,636` | `0` |
| `Priv/P13/Cost.lean` | `paymentCost` | Inlined `x (saltSlot i j)` in place of `let d`, explicit first argument to `stored` | `1.84` | `3,684,024` | `0` |
| `Priv/P14/Measure.lean` | `prob_B4c` (+ module option) | `set_option maxRecDepth 4096` and local polymorphic `cardProd5` | `184.14` | `4,880,744` | `0` |

### Check 3: `V2GeomLink.lean`, `Payment.relation`, and Refereed Hypotheses (`PARTIAL`, Findings 1, 3, 4)

1. **`Payment.relation` independence from geometry is genuine (proved).** In `lean436/P6/Payment.lean:85-89`, `Payment.relation s D` defines the NP payment witness relation (the 31 AIR lanes and 133 copy-equality differences on the 27-by-1,024 witness trace `a : Witness M`) by applying `D.b : M →+* F` to each base-field cell. Because `M = ZMod (2^31 - 1)` is a prime field, every ring homomorphism `M →+* F` equals `algebraMap M F` pointwise, and for `v2Geometry` and `probeGeometry` both embeddings are definitionally `algebraMap M F`. In `GeomLinkProbe.lean` (compiled against our freshly built `Priv` `.olean`s, exit `0`, `1.78 s`, `3,766,288 KiB` RSS, `0` swaps, standard axioms only), `ref_payment_relation_indep` proves `Payment.relation s D₁ = Payment.relation s D₂` universally for all `D₁, D₂ : Geometry M F G`, and `ref_payment_relation_v2_nontrivial` proves that adding `1` to logical cell `(col 0, row 0)` breaks `Valid (Payment.relation s v2Geometry)` for every statement `s` and valid witness `t` (specialised to `wTraceLog` in `ref_wTraceLog_corrupt_invalid_v2`). Proof verification itself genuinely depends on the full circle geometry `D` (`D.nodes`, `D.circle`, `D.line`, `D.last`, `D.inv₀`, `D.inv₁`, `D.read`, `D.parity`, and `Codes D`) inside `IOP.Accept D` (`Sound/Decision.lean:48-120`) and `acceptsOnTrace` (`Priv/P16/SimSound.lean:603-610`).
2. **Exact carried hypotheses on `v2Geometry` instantiations.** The four concrete privacy theorems (`v2_campaignPrivacy_one`, `v2_ownerPrivacy130`, `v2_ownerPrivacy`, `v2_ownerPrivacyMaxN`) invoke `Joint.campaignPrivacy`, `Joint.ownerPrivacy130`, `Joint.ownerPrivacy`, and `Joint.ownerPrivacyMaxN` directly via `wRealWitnesses_v2`, so they inherit the exact refereed `Wire.real` model and Pass 15 modelling assumptions A1 to A5 without weakening. The two general simulation-soundness wrappers `v2_simSoundExtractable` and `v2_simSoundUnforgeable` (`V2GeomLink.lean:131-160`) specialise only the seven geometry and wire-layout arguments `(v2EquivF, v2Geometry, v2Packing, v2Layout, v2Paths, v2Codes, v2Scan)` and retain every adversary, budget, real-witness, and external proximity-gap hypothesis (`family`, `w`, `actOf`, `t : Client I V n r`, `queries`, `hreal : RealWitnesses v2EquivF family w actOf`, `bch : BCH25_Theorem_4_6 G`, `Pred`, and `hnoWit`) verbatim. Findings 1, 3, and 4 record the remaining scope and documentation limits around `Geom` vs `GeomDec`, `repeatPayClient (2^20)`, and the prose summary of A1 and A2.

### Check 4: `#print axioms` Comparison Against Lean 4.32 (`CONFIRMED`)

Comparing Lean 4.32 and Lean 4.36.0-rc2 axiom sets confirmed exact agreement with zero unexpected axioms:

- **Live `pp432` vs `pp436_fresh` comparison (`59 / 59` matched, `0` mismatches)**: every one of the 59 declarations printed identical axioms in both toolchains (`[propext, Classical.choice, Quot.sound]`).
- **Committed 4.32 `*-statements.txt` vs `Priv/axioms.tsv`**: `P16-statements.txt` matched `65 / 65` (`0` mismatches, `0` missing), `P14` headlines matched `5 / 5`, `P11-statements.txt` matched `88 / 88` overlapping declarations, `P12-statements.txt` matched `207 / 207`, and `P13-statements.txt` matched `106 / 106`.
- **Fresh empty-dir rebuild logs**: `Priv/PrivAudit.lean` (`57 / 57` declarations), `Priv/V2GeomLink.lean` (`23 / 23`), and `Priv/P16/Audit.lean` (`65 / 65`) printed strictly `[propext, Classical.choice, Quot.sound]` with `0` warnings and `0` unexpected axioms. Across all 250 fresh module logs, all `902` single-line and wrapped `#print axioms` records used only subsets of `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### Check 5: Empty-Object-Dir Recompilation in Capped Scopes (`CONFIRMED`)

On `BUILD_HOST` under `BUILD_USER`, I created a new isolated sibling directory beside the prepared tree, synced `docs/v2-128/lean436/Priv/` from worktree commit `de08c00bbc9` into `src/Priv/`, verified that `lib/` contained zero `.olean` files, and compiled all `250` modules in `Priv/modules.txt` topologically against only `$WS/lib`, the pinned `lean436/` + `Geom/` library, and the pinned Aeneas `0d21a9ec` / Mathlib `9d581dff` cache (with zero reference to any prebuilt `Priv` `.olean` cache). Each module ran as `lean -j1 -M7000 -DElab.async=false` in its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope, with at most two concurrent scopes (`16 GiB` combined `MemoryMax`). Total added disk usage was `177 MiB` (measured).

- **Aggregate measured result (`250 / 250` targets)**: `250` exit `0`, `0` failed, sum of single-file wall times `1,655.06 s` (`989.3 s` wall elapsed at two workers), maximum peak RSS `5,718,848 KiB` (`Priv/P12/Direct.lean`), `0` swaps across all 250 runs, `0` source SHA-256 mismatches against `Priv/runs.tsv`.

Selected measured single-file receipts (33 modules covering all six memory-limit replacements, all four `PMF.uniformOfFintype` files, all `P14`/`P15`/`P16` headlines, `V2GeomLink`, and `PrivAudit`):

| Target | Exit | Wall (s, measured) | Peak RSS (KiB, measured) | Swaps | Source SHA-256 (prefix) |
| --- | ---: | ---: | ---: | ---: | --- |
| `Priv/Referee/SoundGeometry.lean` | `0` | `6.84` | `3,263,472` | `0` | `8c4bc76f0dbc` |
| `Priv/P7/Pencil.lean` | `0` | `2.40` | `3,598,956` | `0` | `ae04adc021d9` |
| `Priv/P8/Allocation.lean` | `0` | `1.77` | `3,600,868` | `0` | `02cc8b09b792` |
| `Priv/P8/Computation.lean` | `0` | `2.35` | `3,649,680` | `0` | `2e110cf5ca2e` |
| `Priv/P8/Coordinates.lean` | `0` | `2.66` | `3,597,564` | `0` | `9260d7075492` |
| `Priv/P9/Trace.lean` | `0` | `2.21` | `3,610,132` | `0` | `3e36a27c2273` |
| `Priv/P9/Lines.lean` | `0` | `1.51` | `3,610,336` | `0` | `09c4e29111c9` |
| `Priv/P10/Trace.lean` | `0` | `34.99` | `3,973,404` | `0` | `dae7606ef9b8` |
| `Priv/P11/D.lean` | `0` | `148.46` | `4,167,216` | `0` | `95c490a026ad` |
| `Priv/P11/Guard.lean` | `0` | `5.68` | `3,590,656` | `0` | `8e116cc94764` |
| `Priv/P12/Direct.lean` | `0` | `84.40` | `5,718,848` | `0` | `6bcd8e05f53e` |
| `Priv/P12/Guard.lean` | `0` | `1.68` | `3,640,892` | `0` | `645731813bf8` |
| `Priv/P13/Saved.lean` | `0` | `1.46` | `3,674,636` | `0` | `5089568ad6fb` |
| `Priv/P13/Cost.lean` | `0` | `1.84` | `3,684,024` | `0` | `f781c1194d13` |
| `Priv/P13/Disclosure.lean` | `0` | `8.59` | `4,621,156` | `0` | `b09b186ff5e1` |
| `Priv/P14/Attempted.lean` | `0` | `14.28` | `4,640,672` | `0` | `0f55dc2500b6` |
| `Priv/P14/Match.lean` | `0` | `34.23` | `5,362,480` | `0` | `4f301c6053b7` |
| `Priv/P14/Hybrid.lean` | `0` | `14.56` | `4,668,020` | `0` | `1cc896a173fc` |
| `Priv/P14/Measure.lean` | `0` | `184.14` | `4,880,744` | `0` | `cb27e0ef8a62` |
| `Priv/P14/Owner.lean` | `0` | `5.06` | `3,617,284` | `0` | `b6a96a267344` |
| `Priv/P15/FreeDisjoint.lean` | `0` | `15.76` | `4,354,212` | `0` | `ee3ddc610429` |
| `Priv/P15/NonVacuity.lean` | `0` | `35.65` | `4,011,628` | `0` | `b6798a5899e7` |
| `Priv/P16/Binding.lean` | `0` | `6.60` | `3,732,516` | `0` | `b6790152d45d` |
| `Priv/P16/AdaptiveSound.lean` | `0` | `3.45` | `3,669,424` | `0` | `fbe25e514620` |
| `Priv/P16/SimCore.lean` | `0` | `20.88` | `4,542,904` | `0` | `561ddddef1f4` |
| `Priv/P16/SimOracle.lean` | `0` | `26.34` | `4,817,888` | `0` | `e5983662e904` |
| `Priv/P16/SimTape.lean` | `0` | `6.92` | `3,815,068` | `0` | `72c02c36837f` |
| `Priv/P16/SimSound.lean` | `0` | `25.95` | `4,269,608` | `0` | `457f99e39d3c` |
| `Priv/P16/Numerics.lean` | `0` | `3.44` | `3,767,692` | `0` | `db1a0515585a` |
| `Priv/P16/NonVacuity.lean` | `0` | `2.21` | `3,751,260` | `0` | `37a0c337dfca` |
| `Priv/P16/Audit.lean` | `0` | `1.94` | `3,715,752` | `0` | `b7497b700b6a` |
| `Priv/V2GeomLink.lean` | `0` | `2.98` | `3,742,156` | `0` | `1001d28c6780` |
| `Priv/PrivAudit.lean` | `0` | `1.65` | `3,733,372` | `0` | `8cc59d94b6b0` |

Independent probe receipts on `BUILD_HOST`: `pp432.lean` (`Lean 4.32.0`, exit `0`, `4.47 s`, `3,446,832 KiB` RSS, `0` swaps), `pp436_fresh.lean` (`Lean 4.36.0-rc2` against our freshly built `Priv` `.olean`s, exit `0`, `1.85 s`, `3,732,300 KiB` RSS, `0` swaps), and `GeomLinkProbe.lean` (`Lean 4.36.0-rc2`, exit `0`, `1.78 s`, `3,766,288 KiB` RSS, `0` swaps, `0` warnings, `6/6` theorems strictly `[propext, Classical.choice, Quot.sound]`).

## Remaining Obligations and Follow-Up Cleanup

1. **Follow-up cleanup for Findings 1 to 4**: extend `P16`'s `RO.Layout` interface and `V2GeomLink.lean` to `GeomDec`'s `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec`; fix `check_statements.py:164` so `let ... :=` inside theorem types is not truncated and correct `PORT436-PRIV.md:36-38` (`Priv/P10/Trace.lean:75` is a statement-level edit); upgrade `V2GeomLink.lean`'s concrete non-vacuity instantiations from `repeatPayClient (2^20)` (`r = 0`) to a genuinely adaptive multi-query client; and align `PORT436-PRIV.md:119`'s A1 and A2 summary with `LEAN-P15.md:111-112`.
2. **End-to-end V2 security obligations**: complete accepted-run verifier refinement (`AspisV2/Funs.lean` `d43f8547`) and prover privacy refinement (`AspisV2Prover/Funs.lean` `4dced9af`) discharging A1 to A5, link the ArkLib proof of `BCH25_Theorem_4_6 G` into the unified Lean 4.36 toolchain, bound concrete extractor cost, account for SHA-256 birthday collisions and Poseidon2 semantic assumptions, and cover the SBF compiler, Solana runtime, wallet entropy, and pool settlement boundary.

### Where this comes from

This audit targets branch `v2-128-zk436ref` at base commit `de08c00bbc9` under `V2-PIN-1` (verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, `AspisV2Prover/Funs.lean` `4dced9af`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). All Lean 4.36.0-rc2 (`b35cb10cf2ce`, Mathlib `9d581dfff2e4`, Aeneas `0d21a9ec7bbb`) and Lean 4.32.0 compilations ran on `BUILD_HOST` under `BUILD_USER` in an isolated sibling workspace with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, zero swaps, and no modifications to any existing file or prepared directory.
