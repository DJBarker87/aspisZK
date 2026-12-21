# Independent adversarial referee report on `JOINT3.md`

**Verdict: ACCEPT-WITH-SCOPE (model theorem verified; replay wiring, proof extraction, and `recorded` claims overstated).** I audited [JOINT3.md](JOINT3.md), the four new Lean modules in [docs/v2-128/joint3/](joint3/), and the refactored files in [b3model/](b3model/) and [joint/](joint/) at commit `392fcff15a9` against [V2-PIN-4](V2-PIN-4.md) and the joint-line gate [V2-PIN-5](V2-PIN-5.md). Both gate scripts passed before I began (`pin_check4.sh` `35/35`, `pin_check5.sh` `38/38`, **measured**). A clean capped recompile of all 29 modules from zero target `.olean` objects on `BUILD_HOST` succeeded in isolated `6G/8G` zero-swap scopes (`72.29` s summed wall time, `5,084,284` KiB peak RSS in `joint.ReplayInstance`, `0` swaps, `1` unused-section-variable warning in `b3model/Model.lean:53`, **measured**), matching all 29 source SHA-256 digests in [joint3/checks.tsv](joint3/checks.tsv) and all `137/137` standard-axiom lines in [joint3/axioms.tsv](joint3/axioms.tsv) identically (**proved**).

The combined parametric theorem `V2Model.B3.Joint3.joint` genuinely unifies `Together.joint96` and `Hist.joint96` under the linear attack-work curve `workCurve level`, merges `extra` into one auxiliary budget `u`, reduces `Comparison.node` to single-call `NodeHashCR_24`, and repairs the `openCol` `Classical.choose` artifact via `entriesOfAir`'s `defaultEntry` clause and `ledger_conserved`'s pool-wide balance. However, three headline claims fail adversarial inspection:

1. `ReplayWired.wired_pin4_instance` does not instantiate `V2Model.B3.Joint3.joint` or `joint96_ext`. It invokes `D1Route.secureD1Adaptive`, leaves `g : Linked.Scenario 2535` unconstrained by `D1Replay.tr` or `D1Replay.offers`, and appends `pool_conserved` about the separate `Together.Replay.ledger`. Its docstring also names `replayGame`, `replayPool`, and `D1Replay.secureD1Linked`, none of which exist in `ReplayWired.lean`.
2. `ReplayInstance.extractFromTrace` derives `pub` via `publicPaymentOfValidated`, yet still retrieves `wit` by matching `a.proof` byte-for-byte against the two hardcoded `D1Replay` proofs and returning hardcoded `transferEntry.wit` or `withdrawalEntry.wit`. `probe3_extractFromTrace_is_two_proof_lookup` proves it returns `none` for every other accepted proof byte sequence (**proved**).
3. `MeteredExt.recorded_of_base` repackages `Hist.recorded` into `BaseCosted` plus `BatchClosure` (which assumes any run remains valid after appending `List.replicate (steps z) (.permute .outside)` to `.batch`). `probe3_recorded_of_base_arbitrary_steps` shows it accepts any arbitrary `steps : Ω → ℕ`; it does not prove that executing `Pin3.runBatch` and `Select.allRows` runs in at most `stepsExt` Poseidon2-24 calls, and `allRows_le_stepsExt` still bounds the old `OpCost.total` rather than a `CostM` instrumented with memory writes or `publicBytes` (**proved**).

Target not yet established. Achieving more than 128 bits of classical security without grinding inside 1,300,000 CU for verification and pool settlement in one Solana transaction after proof staging requires closing the obligations in Section 5.

## 1. Item-by-item check against `REFEREE-JOINT2` and `REFEREE-HISTEXT`

### Findings from [REFEREE-JOINT2.md](REFEREE-JOINT2.md)

| Item | Status | Evidence |
|---|---|---|
| Three prose errors in `JOINT2.md` (`coupling` vs `D`, `recovery` vs `key`, `1/p^10 ≈ 2^-310` vs `2^-155`) | **FIXED** | Corrected in `JOINT2.md` lines 9, 21, and 39 (`default_open_single_key` = `4.7940366095287836e-94`, union over `2^20` keys = `5.0269117318732538e-88`). One stale reference to `hnoOpenCol` remains at `JOINT2.md:41` (`Witness96.lean` now takes `hnoDefaultOpenPreimage`). |
| `entriesOfAir` `defaultEntry` refactor removing `openCol` `Classical.choose` freedom | **FIXED** | `b3model/Bridge.lean:56-79`, `b3model/Model.lean:88-92` (`recovered_default`), and `joint/Witness96.lean:295-327` (`mkE_eq_mkUnused`, `defaultOpenPreimage`). Confirmed by `probe3_entriesOfAir_pins_defaultEntry` (**proved**). Minor compiler warning: unused section variable in `b3model/Model.lean:53`. |
| Pool-wide value conservation (`1,000 = 600 + 250 + 76 + 37 + 37`) | **FIXED** | `joint/ReplayInstance.lean:156-171` (`ledger_conserved`) replaces the `1,363` double-count with pool-wide conservation, confirmed by `probe3_replay_pool_wide_conservation` (**proved**). Note `Replay.ledger` itself still sums spends to `1,363` (unchanged). |
| Replay extractor reads witnesses from proofs rather than a lookup | **PARTIAL** | `ReplayInstance.extractFromTrace` calls `V2.Campaign.Pin3.accepts 2535 tr a`, `Payment.validate`, and `publicPaymentOfValidated`, yet still matches `a.proof` against `(D1Replay.offers 0).proof` / `(D1Replay.offers 1).proof` to return hardcoded `transferEntry.wit` / `withdrawalEntry.wit` (`probe3_extractFromTrace_is_two_proof_lookup`, **proved**). |
| Replay instance instantiates the combined theorem itself | **NOT FIXED** | `ReplayWired.wired_pin4_instance` invokes `D1Route.secureD1Adaptive` (bound `fullBound 2 Q u 6 K curve`), not `Joint3.joint` or `Joint3.joint96_ext`, and does not constrain `g` to `D1Replay.tr` or `D1Replay.offers`. |
| `Example.lean` and `Settled.lean` moved off superseded quadratic `design` curve and degeneracies | **NOT FIXED** | Zero diff against `a247c9c904a`; `JointRefProbe.lean` passes `6/6` unchanged and `probe2_example_still_quadratic` still passes (**measured**, **proved**). |
| Non-degenerate B3 (PIN-5) `joint96` instance (and `Witness96` wiring into `Joint3.joint`) | **NOT FIXED** | Deferred to `b3replay`. `Witness96.lean` still instantiates `Together.joint96`, not `Joint3.joint`, with `accept := False`, `slots := []`, `extract := none`, self-pair `mkReport`, and zero-change `Build.wTraceLog` (`probe2_witness96_vacuous_flags`, **proved**). |
| SHA-256 `2^128` birthday limit, Poseidon2-24 assumptions, Aeneas/SBF refinement, `1,300,000` CU | **NOT FIXED** | Retained as open obligations; no Rust, overlay, or CU work was performed. |

### Findings from [REFEREE-HISTEXT.md](REFEREE-HISTEXT.md)

| Item | Status | Evidence |
|---|---|---|
| Linear attack-work curve `workCurve level` across all 8 searches (`M = level` parameter) | **FIXED** | `Joint3.joint`, `limits_hist`, and `limits_ext` use `cappedWork level` across all five original and three history searches. `probe3_linear128_reserves_and_bounds` confirms `limitHist 128 0 > 11/10^6` and `limitExt 128 0 > 16/10^6` (**proved**). |
| Unified auxiliary budget `u` (eliminating separate `extra`) | **FIXED** | `Joint3.joint` takes one `u` across all eight `BaseCosted` reductions. |
| Reduce `Comparison.node` to single-call `NodeHashCR_24` | **FIXED** | `joint3/NodeCR.lean` defines atomic `NodeHashCR_24`, proves `findNodePair_correct` and `treeBoundNode` with check cost `2` plus `50` prior calls in `nodeClos50` (**proved**). Note the Lean `findNodePair` function recomputes `merklePathFold` at each level rather than memoising the `50` calls inside `CostM`. |
| Meter `publicBytes` serialisation and explicit memory writes | **PARTIAL** | `MeteredExt.lean` adds `publicBytesSerialOps = 6,111`, `byteTraceEntryExt = 8,769`, `perAcceptanceExt = 141,981,181,480`, and `selectExtCost n = 18,334n + 3` analytically (`W_ext = 1.483254 × W_hist`). `CostM` itself remains uninstrumented (`allRows_le_stepsExt` still bounds the old `OpCost.total`), and `sampleF5M` keeps its flat `13`-tick wrapper. |
| Prove `recorded` (primitive-unit conversion to Poseidon2-24 calls) | **PARTIAL** | `recorded_of_base`, `costed_of_base`, and `costed_of_base_node` derive `Hist.recorded` and `FG.Costed` from `BaseCosted` + `BatchClosure`, which remains an unproved operational premise (`probe3_recorded_of_base_arbitrary_steps`, **proved**). |
| Port `V2.Cost3` / `d1sound` / `d1replay` to `V2-PIN-5` and construct `OrderedTables` | **NOT FIXED** | `ReplayWired.reader_matches_pin4_not_pin5` proves `ASPIS5F4 ≠ ASPIS5F5`, and `HistExtRefProbe.probe_pin5_magic_rejected_by_cost3` passes unchanged (**proved**). `Online.online` still demands an unconstructed `Pin3.OrderedTables` registration. |
| Bound `(j.actions z).length`, `(previous z).length`, finite rollover archive, `assetId` separation | **NOT FIXED** | `histext/Ledger.lean` and `histext/Checkpoint.lean` are unchanged; `Journal` places no cap on history length or archive size, and `conserved L` does not separate `assetId`. |
| Instantiate `compareViews` and bound `Route.gap` | **NOT FIXED** | `compareViews` and `Route` remain explicit hypotheses; `probe3_route_gap_one_vacuous` proves `1 ≤ limit ... 1` whenever `gap = 1` (**proved**). |

## 2. Recomputed numerical table and `Q_sat` check

I ran `python3 -B docs/v2-128/joint3/figures.py --check`, `joint/figures.py --check`, and `histext/figures.py --check` (all exit `0`, **calculated**), and independently recomputed every row from Python `Fraction` arithmetic using `n = h = m = 2^20`, `Q = 2^96`, `k = 2^40`, `u = 68,172,904,398,848`, and `gap = 0`:

| Regime | `W` (exact model ops) | `M` | Five searches | Three history searches | Total bound `L` | `-log2(L)` | Work-normalised bits | True `log2 Q_sat` (`L = 1`) | Proved Lean bracket |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Unshifted | `0` | `128` | `1.16415322e-9` | `0` | `1.168948074429e-9` | `29.672142` | `125.672142` | `125.593074` | `price 128` (`JOINT2`) |
| Unshifted | `0` | `155` | `8.67361738e-18` | `0` | `4.794864832844e-12` | `37.601647` | `133.601647` | `127.695390` | `price 155` (`JOINT2`) |
| `W_hist` | `468,396,896,900,244,925,496,667,316,158,464` | `128` | `6.88363798e-6` | `4.13018279e-6` | `1.101382556504e-5` | `16.470325` | `112.470325` | `112.470325` | `(1.1013820e-5, 1.1013826e-5)` |
| `W_hist` | `468,396,896,900,244,925,496,667,316,158,464` | `155` | `5.12870996e-14` | `3.07722597e-14` | `4.876975610460e-12` | `37.577150` | `133.577150` | `127.695182` | `< 4.8769757e-12` |
| `W_ext` | `694,751,757,264,831,599,199,516,970,975,232` | `128` | `1.02096237e-5` | `6.12577424e-6` | `1.633540275787e-5` | `15.901638` | `111.901638` | `111.901638` | `(1.6335397e-5, 1.6335403e-5)` |
| `W_ext` | `694,751,757,264,831,599,199,516,970,975,232` | `155` | `7.60676244e-14` | `4.56405747e-14` | `4.916653489915e-12` | `37.565460` | `133.565460` | `127.695082` | `< 4.9166535e-12` |

All table figures in [JOINT3.md](JOINT3.md) reproduce identically (**calculated**). Byte-trace indexing remains completely dominant: `5,912s / W_hist = 0.999999999753` and `8,769s / W_ext = 0.999999999745`, and `W_ext / W_hist = 1.483254397846` shifts `t = Q + u + W` by `1.483172670399×` (`0.568687` bits). Three minor reporting discrepancies appear:

- `Combined.lean` docstrings at lines 65 and 129 state lower bounds `1.1013825e-5` and `1.6335402e-5` (matching `figures.py`), whereas the proved Lean theorems `limits_hist` and `limits_ext` establish slightly looser lower bounds `1.1013820e-5` and `1.6335397e-5`. `JOINT3.md` reports the proved bounds accurately.
- The unused `q_sat` helper in `joint3/figures.py:37-58` holds `w` fixed while varying `q` instead of scaling `W(Q)` with `Q`. The table above reports true `log2 Q_sat` at `L = 1` with `W(Q)` scaling linearly.
- Rounding `133.577150` (`W_hist`, `M = 155`) to two decimal places yields `133.58` bits, whereas `133.565460` (`W_ext`, `M = 155`) rounds to `133.57` bits.

## 3. Clean capped recompile, probe reruns, and `#print axioms` audit

All four checksums in [joint3/sources.sha256](joint3/sources.sha256) matched locally (`4/4`, **measured**). A keyword scan across `joint3/*.lean` and the five refactored files found zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial`.

In a new sibling directory on `BUILD_HOST` under `BUILD_USER`, I removed all pre-existing target `.olean` files for the 29 modules (and excluded `b3modelref`, `jointfixref`, and `histextref` from `LEAN_PATH`, symlinking only untouched upstream dependencies) and compiled all 29 modules, `histext.Checks`, the three earlier referee probes, and the new [Joint3RefProbe.lean](joint3ref/Joint3RefProbe.lean) sequentially with Lean `4.36.0-rc2` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups (**measured**):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | `#print axioms` |
|---|---:|---:|---:|---:|---:|---|
| 29 `JOINT3` modules (`b3model` 7, `histext` 13, `joint` 5, `joint3` 4) | `0` | `72.29` | `5,084,284` (`joint.ReplayInstance`) | `0` | `1` (`b3model/Model.lean:53`) | `137/137` exact match with [joint3/axioms.tsv](joint3/axioms.tsv) |
| `histext.Checks` | `0` | `2.21` | `4,941,532` | `0` | `0` | `7/7` standard |
| `jointref.JointRefProbe` (original, unchanged) | `0` | `2.78` | `5,038,480` | `0` | `0` | `6/6` standard |
| `jointref.JointRefProbe2` (original, unchanged) | `1` | `2.18` | `5,024,688` | `0` | `0` | failed only at line 63 `rfl` on refactored `Replay.extract` |
| `jointref.JointRefProbe2` (1-line `rw [he]; rfl` adaptation) | `0` | `2.12` | `5,034,144` | `0` | `0` | `6/6` standard |
| `histextref.HistExtRefProbe` (original, unchanged) | `0` | `3.05` | `4,955,016` | `0` | `0` | `6/6` standard |
| `joint3ref.Joint3RefProbe` (new) | `0` | `1.89` | `5,045,260` | `0` | `0` | `6/6` standard |

All 29 compiled source SHA-256 digests match [joint3/checks.tsv](joint3/checks.tsv) identically, and every audited declaration in the passing targets depends exclusively on subsets of `[propext, Classical.choice, Quot.sound]` (with zero `sorryAx`, `ofReduceBool`, or `trustCompiler`). The single failure in the unmodified `JointRefProbe2.lean` occurs solely at line 63, where `fin_cases i <;> rfl` no longer reduces `(Replay.extract i).isSome` because `extract` now delegates to `extractFromTrace`; replacing line 63 with `obtain ⟨e, he, _⟩ := Replay.replayed_acceptance_and_extraction.2.2.2.1 i; rw [he]; rfl` in a temporary copy passes cleanly (`exit 0`, `2.12` s).

## 4. Assessment of the new `Joint3RefProbe.lean`

[Joint3RefProbe.lean](joint3ref/Joint3RefProbe.lean) establishes six Lean theorems (**proved**, `6/6` standard axioms):

- `probe3_extractFromTrace_is_two_proof_lookup`: `Replay.extractFromTrace tr a = none` whenever `a.proof` differs from both hardcoded `D1Replay` proofs, even if `Pin3.accepts 2535 tr a` holds.
- `probe3_linear128_reserves_and_bounds`: `reserveHist < reserveExt`, `11/10^6 < limitHist 128 0`, and `16/10^6 < limitExt 128 0 < 16335403/10^12`.
- `probe3_route_gap_one_vacuous`: `1 ≤ limit ... 1` for every parameter tuple when `gap = 1`.
- `probe3_entriesOfAir_pins_defaultEntry`: `entriesOfAir` now pins every unaccepted index to `defaultEntry`.
- `probe3_recorded_of_base_arbitrary_steps`: `recorded_of_base` holds for any `steps : Ω → ℕ` once `BatchClosure` is assumed.
- `probe3_replay_pool_wide_conservation`: `Replay.ledger` satisfies `1,000 = 600 + 250 + 76 + 37 + 37` with nonzero changes `363` and `76`.

## 5. Remaining obligations

1. Either wire a concrete non-degenerate campaign into `V2Model.B3.Joint3.joint` itself (with PIN-5 chain fixtures via `b3replay` and `V2.Cost3` ported to `ASPIS5F5` / `...-fg5` / `138` links / `213` active rows / `pair_leaf_compress_24`) or rewrite `ReplayWired.lean`'s docstring and `JOINT3.md` to state accurately that `wired_pin4_instance` invokes `D1Route.secureD1Adaptive` on an unconstrained `Linked.Scenario 2535`.
2. Replace the two-proof byte-equality lookup in `ReplayInstance.extractFromTrace` with a genuine proof-reading extractor (calling `Pin3.runBatch` / `readD1M` without hardcoded `transferEntry.wit` / `withdrawalEntry.wit`).
3. Instrument `memWrite` and `publicBytes` inside `CostM`, prove the memoised `50`-call cost of `findNodePair`, and prove the operational conversion equating one elementary extraction step to at most one Poseidon2-24 call instead of assuming `BatchClosure` and `BaseCosted`.
4. Close the SHA-256 `2^128` generic birthday limit; justify the fixed Plonky3 `0.6.1` Poseidon2-24 collision assumptions (`jointCol`, `defaultOpenPreimage`, `NodeHashCR_24`, `PairLeafCR`, `PairLeafZeroPreimage`, and `Route.gap`); construct `OrderedTables`, bounded-history `Journal`, finite root-history rollover eviction, and `assetId` separation; retire or update `Example.lean` and `Settled.lean`; fix the stale `hnoOpenCol` mention at `JOINT2.md:41`, the unused `q_sat` helper in `joint3/figures.py`, and the unused section variable in `b3model/Model.lean:53`; and prove model-to-code refinement against the pinned Aeneas translations (`AspisV2/Funs.lean` `ece31aa1`, `AspisV2Prover/Funs.lean` `24c8e54d`, `AspisV2Pool/Funs.lean` `d9243c1d`) with single-transaction verification and settlement within `1,300,000` CU after proof staging.

## Where this comes from

This report audits branch `v2-128-joint3` at commit `392fcff15a9682bf709fae5e0ca413e1291d72d6` from referee branch `v2-128-joint3ref`. The audited specification is [docs/v2-128/JOINT3.md](JOINT3.md), with Lean sources in [docs/v2-128/joint3/](joint3/), exact figures in [docs/v2-128/joint3/figures.tsv](joint3/figures.tsv), and the new adversarial probe in [docs/v2-128/joint3ref/Joint3RefProbe.lean](joint3ref/Joint3RefProbe.lean). No Rust source, overlay, pin manifest, or file outside `docs/v2-128` changed, and no CU measurement was performed.
