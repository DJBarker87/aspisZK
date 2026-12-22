# V2-PIN-5 Replay Manifest and Clean Build-Host Verification

This document records the re-targeting of `docs/v2-128/replay/` from superseded V2-PIN-2 and V2-PIN-3 Aeneas emissions (`fe9969cc`, `4dced9af`, `19acebaa`) to V2-PIN-5 exclusively, together with the clean replay of the full V2-PIN-5 Lean closure executed on `BUILD_HOST` in a fresh object directory. Every number reported as a measurement below comes directly from `docs/v2-128/replay/runs-pin5.tsv`, `docs/v2-128/replay/axioms-pin5.tsv`, and `docs/v2-128/replay/SUMMARY-pin5.txt`.

Target not yet established. Although the active V2-PIN-5 formal closure compiles and passes its axiom audit without `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`, the overall project target of more than 128 bits of classical security without grinding within 1,300,000 CU remains open pending the remaining external obligations listed in the final section, including the on-chain verifier, pool, and composition work carried on active branches excluded from this replay (`docs/v2-128/compose5/` and `docs/v2-128/prover10/`), the discharge of open Rust host and SDK axioms, and the remaining runtime and cryptographic closure checks documented in `docs/v2-128/V2-PIN-5.md`.

## Pinned Inputs and Exclusions

The manifest pins the three V2-PIN-5 Aeneas translations in one coexisting source tree via `docs/v2-128/replay/stage_pin5.py` (which invokes `docs/v2-128/port5b/stage.py --with-prover5`, `docs/v2-128/compose/stage_funds10.py`, and the `prover7`, `prover8`, `prover9`, `compose`, and `compose4` overlays):

| Component | File | SHA-256 |
| --- | --- | --- |
| Verifier translation | `AspisV2/Funs.lean` | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `AspisV2Prover/Funs.lean` | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Pool translation | `AspisV2Pool/Funs.lean` | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` |
| Verifier ELF | `aspis_r1_cost_probe_program.so` | prefix `72256713` |
| Pool ELF | `aspis_pool.so` | prefix `48502802` |
| Toolchain | Lean 4 | `4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` |
| Aeneas Lean backend | `Aeneas.olean` | commit `0d21a9ec`, SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` |

The replay manifest verifies 11 library pins, 4 elaboration-time V2-PIN-5 chain fixtures (placed under `b3replay/chain-fixtures/` relative to the staged work root so `src/{fwd8,iff}/../../b3replay/chain-fixtures/*.bin` resolves), and 48 verifier observation entries in `docs/v2-128/replay/observe-pin5.tsv` extracted from `AspisV2/Funs.lean` (`323ccaad`). Coexistence of the three crates uses `docs/v2-128/port5b/joint_prover_externals_pin5.py` and `docs/v2-128/compose/stage_funds10.py`, which stages `funds10` under `f10/*`, shares `AspisV2Prover.TypesExternal` from `AspisV2Pool/TypesExternal.lean`, and scopes the two colliding Pool axioms under `namespace AspisV2Pool` (recorded in `docs/v2-128/replay/ALLOWLIST.tsv`).

Two directories under active concurrent editing are excluded from this manifest and replay: `docs/v2-128/compose5/` and `docs/v2-128/prover10/`. `build_manifest.py --check` explicitly asserts that neither directory appears in `SELECTION-V2.tsv` or the staged tree. The two superseded PIN-3 snapshots (`SELECTION-MODEL4.tsv` and `SELECTION-MODEL5.tsv`) remain on disk as history and are checked only when `--check-legacy` is passed.

## Changes Made to Stage and Replay V2-PIN-5

Three pre-existing staging drifts left after `TIDY10` (`910ff83f98f`) and `REFINE10` (`cd36ee56434`) surfaced during staging and the single replay, and each was fixed in place without relaxing any theorem statement or altering pinned check scripts:

1. `docs/v2-128/compose/interfaces.py` and `docs/v2-128/model/Bridge/Simulation.lean` still referenced the pre-`TIDY10` `NonEmptySentinel` conjunct removed from `Pin3.accepts`. The manifest hashes in `docs/v2-128/d1sound/selection.tsv`, `docs/v2-128/port5b/compiled.sha256`, and `docs/v2-128/replay/SELECTION-V2.tsv` were refreshed (`7037b324a12`, `8f8145d3f03`), and the slice bound in `docs/v2-128/priv3/campaign3.py` line 49 was adjusted from `(31,152)` to `(31,151)` so the trailing `end V2.Campaign.Pin3` from `model/Bridge/Simulation.lean` is excluded from `V2Model.Live` (`295d36387b3`).
2. `docs/v2-128/prover9/Opening9.lean` line 13 names the private helper from `MultiproofRefine` with a `` `src.MultiproofRefine `` prefix because `prover9/check.sh` omits `-R src`. Rather than modifying `prover9/Opening9.lean` (which is SHA-pinned by `prover9/runs.tsv`), `docs/v2-128/replay/stage_pin5.py` normalises that single reference to `` `MultiproofRefine `` when staging for `-R <work>/src` (`a1a81f844d8`).
3. `docs/v2-128/compose4/stage.py` line 106 excerpted `refine/iff/NonVacuity.lean` up to `theorem fixture_publicMatch_slices`. After the `REFINE10` merge inserted `addrOfNats` and related private fixture helpers ahead of that marker, `compose4/Data.lean` picked up unbound identifiers. Stopping the excerpt at `private def addrOfNats` restores the exact `compose4/runs.tsv` hash `fd260f8647e42fdc13d3badbf4acb7bbdaf0b1264fd3d0b81749b646da59f265` (`3509289b224`).

In `docs/v2-128/replay/HEADLINES.tsv`, 17 declaration names were qualified to their exact defining Lean namespaces (`AttemptComposeRefine`, `End7`, `Priv.P14.Measure`, `Priv.P14.Owner`, `Prover5End`, `Replay8`, `compose.Linked`, `compose.Serial`, `f10.Projection`, `f10.Withdrawal`, `fgred.Slots`) and 10 axiom-profile labels were corrected (`Certificate9`, `Prover5End.exists_singleOracle_iff`, `compose.AuditProbe`, `compose.Experiment`, `compose.Inventory`, `compose.Security`, `compose.Visible`, `compose4.Sample`, `iff.Referee.IffProbe`) without adding any new axiom to `ALLOWLIST.tsv` beyond the two scoped `AspisV2Pool.*` externals from `compose/stage_funds10.py` (`e4173a591a8`, `22df044c091`). In addition, `docs/v2-128/replay/verify-v2.sh` was updated to run `#print axioms` one file per unique headline module instead of combining unrelated modules into one environment, avoiding declaration collisions between `ErrorSurface` and `ErrorSurface5` and between `compose.Live` and `Priv3.Premises`.

## Retired Headlines

A total of 128 headlines across 39 modules that exist only on superseded V2-PIN-1, V2-PIN-2, or V2-PIN-3 translations or pre-D1 relations were moved out of `SELECTION-V2.tsv` and preserved with reasons in `docs/v2-128/replay/HEADLINES-RETIRED.tsv`:

| Group | Retired count | Reason summary |
| --- | ---: | --- |
| `funds4` | 35 | V2-PIN-2 Pool (`19acebaa`) superseded by `FUNDS9/10` on V2-PIN-5 Pool (`5b6689ea`) |
| `funds3` | 27 | V2-PIN-2 Pool (`19acebaa`) superseded by `FUNDS9/10` on V2-PIN-5 Pool (`5b6689ea`) |
| `model` | 25 | Pre-D1 `Pin3AirRelation` (`model.Bridge.{Simulation,Ledger}`), PIN-3 sentinel demo (`Pin3Witness`, `Bridge.Fixture`), and `V2Model`/`Bounds`/`NonVacuity` importing superseded `CopyHelperRefine` |
| `funds2` | 11 | V2-PIN-2 Pool (`19acebaa`) superseded by `FUNDS9/10` on V2-PIN-5 Pool (`5b6689ea`) |
| `prefix` | 10 | V2-PIN-3 verifier prefix (`fe9969cc`) superseded by `REFINE9/10` and `COMPOSE*` on V2-PIN-5 (`323ccaad`) |
| `prover-refine3` | 9 | Superseded V2-PIN-1/2 prover translation (`4dced9af`, 133 copy links) and its `AttemptRefine`/`SummaryAndNonVacuity` reverse cone |
| `multirho` | 6 | `Helper` and `CampaignView` importing superseded `CopyHelperRefine` (`4dced9af`); replaced by `Priv3.CampaignView` and `prover-refine5` |
| `campaign` | 3 | `Priv3.Closed` and `priv3.Links` importing retired `model.NonVacuity` or `Pin3Witness` cones |
| `redirect` | 2 | `redirect/Interleaved.lean` importing superseded `model.Bridge.Simulation` (pre-D1 `Pin3AirRelation`) |

## Measured Replay Results

The replay executed on `BUILD_HOST` (`62 GiB` RAM, `22` cores) using a fresh object directory (`work/lib`) with no object files copied or linked from any other workspace. Each Lean process ran in its own scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`, and at most three concurrent workers (`-j 3`, `24 GiB` aggregate `MemoryMax`). The single replay progressed incrementally as the three staging drifts above were resolved, reusing only modules already compiled cleanly with matching source SHA-256 into the same fresh `work/lib`.

| Metric | Measured value |
| --- | --- |
| Source revision (final manifest and audit) | `22df044c091` |
| Compiled modules | 1,758 / 1,758 (`exit=0`, `failed=0`, `blocked=0`) |
| Summed per-module wall time | 11,543.69 s (192.39 min) |
| Peak single-module RSS | 7,192,244 KiB (6.86 GiB) on `CommitC1C2Refine` (123.45 s) |
| Swaps across all 1,758 compilations | 0 |
| Active headlines audited | 265 / 265 PASS across 119 unique modules |
| Headlines using only `propext`, `Classical.choice`, `Quot.sound` | 179 / 265 |
| Peak axiom-audit RSS | 5,039,144 KiB (4.81 GiB) |
| Swaps across all 119 axiom audits | 0 |
| Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) | 0 |

The ten longest-running modules in `docs/v2-128/replay/runs-pin5.tsv` were `Priv.P14.Measure` (230.71 s, 4,969,228 KiB), `iff.Pin5AlgebraData` (198.39 s, 6,673,796 KiB), `SumcheckRefine` (177.60 s, 5,744,364 KiB), `Receipt9` (176.93 s, 5,535,440 KiB), `Record8` (147.41 s, 4,682,932 KiB), `Priv3.Adaptivity` (143.68 s, 5,847,048 KiB), `Priv3.Priv.P14.Measure` (136.61 s, 5,301,992 KiB), `SumcheckDriverRefine` (128.94 s, 6,059,412 KiB), `CommitC1C2Refine` (123.45 s, 7,192,244 KiB), and `Priv3.Priv.P11.D` (122.45 s, 4,261,864 KiB).

Every active headline group passed its `#print axioms` check against `ALLOWLIST.tsv`:

| Group | Headlines | Group | Headlines | Group | Headlines |
| --- | ---: | --- | ---: | --- | ---: |
| `campaign` | 12 | `model` | 20 | `prover9` | 8 |
| `compose` | 14 | `multirho` | 9 | `redirect` | 9 |
| `compose4` | 11 | `privacy` | 8 | `redirect2` | 14 |
| `d1` | 12 | `prover-refine2` | 9 | `simsound` | 16 |
| `funds` | 7 | `prover-refine3` | 7 | `soundness` | 23 |
| `funds10` | 14 | `prover-refine5` | 7 | `soundness-cost` | 13 |
| `verifier-forward` | 14 | `prover7` | 2 | `verifier-iff` | 26 |
| `verifier-reverse` | 6 | `prover8` | 4 | | |

By axiom profile, the 265 passing headlines break down as 177 `standard`, 21 `verifier_pure`, 13 `verifier_host`, 3 `verifier_adapter_host`, 9 `prover_host`, 4 `pool_host`, 14 `joint_prover_verifier`, 19 `joint_pool_verifier_adapter`, and 5 `joint_all`. Key top-level theorems include `V2.Compose.v2_composed_security_pin5` (`joint_all`, 117 allowlisted axioms), `V2.Compose.Experiment.sound` and `V2.Compose.Experiment.redirect_le` (`joint_pool_verifier_adapter`, 83 axioms), `V2.Compose.Experiment.privacy` (`verifier_adapter_host`, 7 axioms), `V2.Compose.Step3.recorded` and `V2.Compose.Step3.joint` (`joint_all`, 84 axioms), `V2.Refine.Iff.verify_iff_model_all_interfaces` (`verifier_host`, 8 axioms), `V2.Refine.Iff.verify_iff_model_byteRun_pure` (`verifier_pure`, 5 axioms), `V2.Prover9.certificate` (`prover_host`, 36 axioms), `V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid` (`joint_prover_verifier`, 37 axioms), `V2.Prover8.ProverRefinesModel5` (`joint_prover_verifier`, 38 axioms), `V2.Funds10.funds_pin5_w24_joint` (`joint_pool_verifier_adapter`, 84 axioms), `V2.Funds10.Sample.observed_deltas` (`standard`, 3 axioms), and `V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_127_proved` (`standard`, 3 axioms).

After exporting `runs-pin5.tsv` and `axioms-pin5.tsv`, the temporary build workspace on `BUILD_HOST` was deleted (free disk increased from 27 GiB to 29 GiB). No key files or other workspaces were touched.

## Remaining Obligations

This replay covers the frozen V2-PIN-5 closure excluding `docs/v2-128/compose5/` and `docs/v2-128/prover10/`. Once those concurrent branches land, the replay manifest will need a targeted update to add their headline declarations and re-run only the affected closure. The broader target of more than 128 bits of classical security without grinding within 1,300,000 CU still requires discharging the host, SDK, and CPI axioms listed in `ALLOWLIST.tsv`, closing the remaining items noted in `docs/v2-128/COMPOSE.md` and `docs/v2-128/V2-PIN-5.md`, and running the corresponding on-chain runtime and adversarial verification suites when release or SBF artefacts change.
