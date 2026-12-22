# V2-PIN-5 Replay Manifest and Clean Build-Host Verification (REPLAY6)

This document records the expansion of `docs/v2-128/replay/` from `REPLAY5` (`1,758` main modules, `265` headlines) to the current `archive/128-bit` head (`60fade4a31f`), together with the clean replay executed on `BUILD_HOST` from empty object directories. We added `compose5`, `compose6`, `prover10` through `prover14`, `coupling`, `coupling2` through `coupling5`, and the `RESERVE` allocation-bound updates while excluding `docs/v2-128/coupling6/` (under active editing on a separate branch). Every measurement reported below comes directly from `docs/v2-128/replay/runs-pin6.tsv`, `docs/v2-128/replay/runs-coupling-pin6.tsv`, `docs/v2-128/replay/axioms-pin6.tsv`, and `docs/v2-128/replay/SUMMARY-pin6.txt`.

Target not yet established. Although all `2,263` main-closure modules, all `63` modules in `coupling3/runs.tsv`, all `35` modules in `coupling`, all `34` modules in `coupling5`, and all `322` headline `#print axioms` checks passed without `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`, the overall project target of more than 128 bits of classical security without grinding within 1,300,000 CU remains open pending discharge of the host, SDK, and CPI axioms listed in `ALLOWLIST.tsv`, the open coupling, wallet, replay, stopping, and publication obligations listed in `AUDIT-PC.md` and `COUPLING5.md`, the `TwoSliceAgreement` condition from `COMPOSE.md`, and the concrete hash and campaign arguments for V2-PIN-5.

## Pinned Inputs and Exclusions

Before staging, both repository gates passed on branch `v2-128-replay6` (branched from `60fade4a31f`): `bash docs/v2-128/pin_check5.sh .` reported 38 passed and 0 failed, and `bash docs/v2-128/pin_check8.sh .` reported `PASS V2-PIN-5R3`. The manifest keeps the three V2-PIN-5 Aeneas translations in one coexisting source tree via `docs/v2-128/replay/stage_pin6.py`, which extends `stage_pin5.py` with `compose6/snapshot.py`, `compose6/codecs.py`, and the `prover10` through `prover14` overlays and generators while verifying that `docs/v2-128/coupling6/` never appears in the staged tree.

| Component | File | SHA-256 |
| --- | --- | --- |
| Verifier translation | `AspisV2/Funs.lean` | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `AspisV2Prover/Funs.lean` | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Pool translation | `AspisV2Pool/Funs.lean` | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` |
| Verifier ELF | `aspis_r1_cost_probe_program.so` | prefix `72256713` |
| Pool ELF | `aspis_pool.so` | prefix `48502802` |
| Toolchain | Lean 4 | `4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` |
| Aeneas Lean backend | `Aeneas.olean` | commit `0d21a9ec`, SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` |

The `RESERVE` commit (`6df6847c3db`) tightened `TryReserveExactSpec` and `Reserve` to the `2^18`-byte bound on the five element types reserved by the V2-PIN-5 prover across `prover-refine5/{Prover4Base,BlockDomainRefine,OpeningAndFoldRefine,CommitC1C2Refine,CommitFoldedAndOpenRefine}.lean`, `prover7/Contracts7.lean`, `prover11/Ops11.lean`, and `prover14/Regions14.lean`. Those modified files are included directly in the main closure.

Three isolated overlay lanes recorded in `docs/v2-128/replay/SELECTION-COUPLING.tsv` hold `coupling`, `coupling2` and `coupling3`, and `coupling4` and `coupling5`. Separation from the main closure is required because `coupling/Running.lean` shares the module name `Running` with `refine/Running.lean` (imported by `LastComparison` and `ScalarLog` in the main tree), and because `coupling3/stage.py` mutates thirteen shared `coupling` and `coupling2` modules in place to substitute the permuted mask schedule (`sequential.perm`). We checked transitively that none of the three coupling lanes imports `refine/Running.lean`, `LastComparison`, or `ScalarLog`. Each lane compiled into its own fresh empty object directory while reading `main/lib` read-only on `LEAN_PATH`.

## Staging Normalisations and Recorded Drift

Three minor staging drifts surfaced when combining the post-`REPLAY5` packages under `-R <work>/src`, and we resolved each without altering any theorem statement or SHA-pinned source file:

1. `docs/v2-128/prover11/arithmetic.py` referenced the pre-`TIDY10` paths `iff/Pin3AlgebraData.lean` and `iff/Pin3AlgebraCore.lean`. Commit `910ff83f98f` renamed those modules to `iff/Pin5AlgebraData.lean` and `iff/Pin5AlgebraCore.lean` with identical definitions and proofs (differing only in the `import` lines and doc comments). `stage_pin6.py` verifies the current SHA-256 digests (`1def64d685ad…` and `e984a948cc88…`) and slices the exact same sections into `src/Algebra11.lean`.
2. `docs/v2-128/prover14/QueryWords14.lean` line 16 names two private helpers from `TranscriptAndOodRefine` with the prefix `` `src.TranscriptAndOodRefine `` because `prover14/check.sh` omits `-R src`. During the initial `main-fast` run, `QueryWords14` exited with status `1` in `2.40 s` (`4,728,496 KiB` RSS) and blocked `46` downstream modules. Normalising that prefix to `` `TranscriptAndOodRefine `` in `stage_pin6.py` (mirroring the `Opening9.lean` normalisation in `REPLAY5.md`, SHA-256 `74983b31761f…`) cleared all `47` modules in `126.9 s` with zero failures and zero swaps.
3. Because `docs/v2-128/coupling5/parts.py` pins the pre-`RESERVE` hash of `Prover4Base.lean` (`3a7f14cb249a…` versus `f49de0d9284c…`), `stage_pin6.py` records the hash drift in `parts_drift.txt` and extracts the identical `WireAssemblyPart1` and `HidingElimRefine` line ranges into `RoundRead.lean`. All `34/34` modules in `lane-coupling5` compiled cleanly against the `RESERVE`-updated `Prover4Base.olean`.

Because the macOS staging filesystem is case-insensitive, the `302` generated `Priv3.*` files were moved from `src/priv3/` to `src/Priv3/` on `BUILD_HOST` before compilation, after verifying that none collided with the four repository files in `priv3/` (`Checks`, `Links`, `Payment`, `Secure`) and verifying all `2,263` main exact-case paths and SHA-256 digests plus all `146` lane paths and digests.

In `docs/v2-128/replay/HEADLINES.tsv`, we added `57` headlines across `prover-refine5`, `prover7`, `compose5`, `compose6`, `prover10` through `prover14`, `coupling`, `coupling3`, `coupling4`, and `coupling5` (bringing the total from `265` to `322`). After the initial pre-`Part14` axiom pass flagged zero forbidden axioms and seven profile or namespace mismatches (`CombinedHistory`, `Issued`, `Boundary10`, `Bridge10`, `Contracts7`, `Exact14`, and `Preserve14`), we corrected those seven labels without adding any axiom to `ALLOWLIST.tsv`.

## Measured Replay Results

The replay executed on `BUILD_HOST` (`62 GiB` RAM, `22` cores) using fresh empty object directories for `main/lib` and each of the three coupling lanes, with no object files copied or linked from any other workspace. Every Lean compile and `#print axioms` invocation ran inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j1 -M7000 -DElab.async=false` and at most three concurrent workers (`24 GiB` aggregate `MemoryMax`).

Although all `95/95` entries in `prover14/chunks.tsv` (including the `88` `Part14_*` counter chunks) and all `11/11` `Digest14_*` transcript modules matched their `PROVER14` SHA-256 digests byte-for-byte, the historical `prover14` object directory had already been removed from `BUILD_HOST`. We therefore compiled all `88` `Part14_*` counter chunks, all `5` `Join14_*` modules, `Interior14`, `Withdrawal14`, and all `11` `Digest14_*` modules fresh into `main/lib`, so `V2.Prover14.attempt_iff` and `V2.Prover14.issuance_iff` were checked directly against the `RESERVE`-updated `Regions14.lean` and audited without reuse or skips.

| Phase / Metric | Measured value |
| --- | --- |
| Base head / final manifest revision | `60fade4a31f` / `f9faa0fbcd4` |
| Main closure compiled (`runs-pin6.tsv`) | `2,263 / 2,263` OK (`exit=0`, `failed=0`, `blocked=0`) |
| Main closure summed per-module wall time | `36,158.72 s` (`602.65 min`, `10.04 h`) |
| Main closure peak single-module RSS | `7,216,512 KiB` (`6.88 GiB`) on `CommitC1C2Refine` (`93.70 s`) |
| Main closure swaps | `0` |
| `Part14_*` subset (freshly compiled) | `88 / 88` OK (`22,778.97 s` summed wall, `5,407,724 KiB` peak RSS, `0` swaps) |
| `Digest14_*` subset (freshly compiled) | `11 / 11` OK (`456.89 s` summed wall, `5,196,260 KiB` peak RSS, `0` swaps) |
| Lane `coupling` (`runs-coupling-pin6.tsv`) | `35 / 35` OK (`92.23 s` summed wall, `5,204,600 KiB` peak RSS, `0` swaps) |
| Lane `coupling3` (`runs-coupling-pin6.tsv`) | `76 / 77` OK (`207.79 s` summed wall, `5,380,392 KiB` peak RSS, `0` swaps; `63 / 63` of `coupling3/runs.tsv` OK) |
| Lane `coupling5` (`runs-coupling-pin6.tsv`) | `34 / 34` OK (`111.89 s` summed wall, `5,679,340 KiB` peak RSS, `0` swaps) |
| Active headlines audited (`axioms-pin6.tsv`) | `322 / 322` PASS across `170` unique `(lane, module)` pairs |
| Headlines using at most `propext`, `Classical.choice`, `Quot.sound` | `203 / 322` |
| Peak axiom-audit RSS / swaps | `5,302,040 KiB` (`5.06 GiB`) / `0` |
| Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) | `0` |

The sole failure across the `146` lane modules was `UsableGap` in `lane-coupling3` (`exit=1`, `2.14 s`, `4,892,788 KiB` RSS), where `change` expected `MultiRho3.traceOrder` rather than `sequential.perm`. `UsableGap` is listed in `coupling2/reproduce.sh` (the pre-permutation model) rather than `coupling3/runs.tsv`, and it blocked zero downstream modules in `coupling3`.

The ten longest-running modules in `docs/v2-128/replay/runs-pin6.tsv` were `compose6.PWrite` (`657.62 s`, `3,080,456 KiB`), `Part14_noise_2945` (`315.06 s`, `5,350,304 KiB`), `Part14_noise_5377` (`305.49 s`, `5,372,504 KiB`), `Part14_legacy_257` (`304.28 s`, `5,297,248 KiB`), `Part14_legacy_513` (`296.39 s`, `5,295,764 KiB`), `Part14_noise_769` (`295.17 s`, `5,339,832 KiB`), `Part14_noise_4225` (`294.49 s`, `5,378,116 KiB`), `Part14_noise_641` (`294.34 s`, `5,358,536 KiB`), `Part14_noise_5505` (`291.82 s`, `5,331,524 KiB`), and `Part14_h2_513` (`289.90 s`, `5,384,576 KiB`).

By axiom profile, the `322` passing headlines break down as `196` `standard`, `21` `verifier_pure`, `13` `verifier_host`, `4` `verifier_adapter_host`, `12` `prover_host`, `4` `pool_host`, `42` `joint_prover_verifier`, `24` `joint_pool_verifier_adapter`, and `6` `joint_all`. Key verified headlines include:

| Lane | Headline declaration | Profile | Axiom count | Status |
| --- | --- | --- | ---: | --- |
| `main` | `V2.Compose.v2_composed_security_pin5` | `joint_all` | 117 | `PASS` |
| `main` | `V2.Compose.Step3.Capture.jointWithdrawal` | `joint_pool_verifier_adapter` | 84 | `PASS` |
| `main` | `V2.Compose.Step3.Capture.jointWithdrawalClosed` | `joint_pool_verifier_adapter` | 84 | `PASS` |
| `main` | `V2.Compose.Step3.Capture.agreement_iff_eq_signed` | `joint_pool_verifier_adapter` | 25 | `PASS` |
| `main` | `V2.Compose.Realisability.joint_external_realisable` | `standard` | 3 | `PASS` |
| `main` | `V2.Prover8.ProverRefinesModel5` | `joint_prover_verifier` | 38 | `PASS` |
| `main` | `V2.Prover11.reference_ok` | `standard` | 3 | `PASS` |
| `main` | `V2.Prover11.reserve_ok` | `prover_host` | 5 | `PASS` |
| `main` | `V2.Prover12.minimal_issuance` | `joint_prover_verifier` | 38 | `PASS` |
| `main` | `V2.Prover14.attempt_iff` | `joint_prover_verifier` | 38 | `PASS` |
| `main` | `V2.Prover14.issuance_iff` | `joint_prover_verifier` | 38 | `PASS` |
| `main` | `V2.Prover14.Back.iff_recorded` | `joint_prover_verifier` | 38 | `PASS` |
| `main` | `V2.Prover14.Back.preserves` | `joint_prover_verifier` | 6 | `PASS` |
| `coupling` | `V2.ComposeCoupled.loggedPrivacy` | `joint_prover_verifier` | 38 | `PASS` |
| `coupling3` | `V2.Coupling.Route.exactLaw` | `standard` | 3 | `PASS` |
| `coupling3` | `V2.MultiRho3.maskLaw` | `standard` | 3 | `PASS` |
| `coupling3` | `V2.Coupling.Mask.joint` | `standard` | 3 | `PASS` |
| `coupling3` | `V2.Coupling.CampaignLog.pathComparison` | `joint_prover_verifier` | 41 | `PASS` |
| `coupling3` | `V2.Coupling.CampaignLog.bits` | `standard` | 3 | `PASS` |
| `coupling5` | `V2.Coupling.R3.driver_eq` | `joint_prover_verifier` | 36 | `PASS` |
| `coupling5` | `V2.Coupling.R3.agree` | `joint_prover_verifier` | 36 | `PASS` |
| `coupling5` | `V2.Coupling.R3.obstruction` | `joint_prover_verifier` | 36 | `PASS` |
| `coupling5` | `V2.Coupling.R3.Lower.equality` | `standard` | 3 | `PASS` |
| `coupling5` | `V2.Coupling.Capacity.separated` | `joint_prover_verifier` | 3 | `PASS` |

After pulling the receipts and verifying `python3 -B docs/v2-128/replay/build_manifest.py --check`, we deleted the temporary build workspace on `BUILD_HOST` (free disk increased from `271G` to `274G`). No key files or other workspaces were touched.

## Remaining Obligations

Once `docs/v2-128/coupling6/` lands on `128-bit`, the replay manifest will need a targeted update to add its modules and headlines. Establishing more than 128 bits of classical security without grinding within 1,300,000 CU still requires discharging the host, SDK, and CPI axioms in `ALLOWLIST.tsv`, closing the `TwoSliceAgreement` obligation in `COMPOSE.md`, closing the unconditional prover-to-model, wallet, replay, stopping, publication, and settlement-history obligations listed in `AUDIT-PC.md`, `COUPLING3.md`, and `COUPLING5.md`, supplying the full Merkle-tree calculation for `PROVER14`, and running the corresponding on-chain runtime and adversarial verification suites when release or SBF artefacts change.

## Where This Comes From

Branch `v2-128-replay6` (from `archive/128-bit` at `60fade4a31f`, manifest commit `f9faa0fbcd4`), scripts in `docs/v2-128/replay/{stage_pin6.py,replay6_runner.py,audit_replay6.py,build_manifest.py}`, manifests in `docs/v2-128/replay/{SELECTION-V2.tsv,SELECTION-COUPLING.tsv,HEADLINES.tsv}`, and receipts in `docs/v2-128/replay/{runs-pin6.tsv,runs-coupling-pin6.tsv,axioms-pin6.tsv,SUMMARY-pin6.txt}`.
