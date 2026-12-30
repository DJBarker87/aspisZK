# Clean-room Lean replay of the V2-PIN-9 selection (REPLAY9)

I ran a single unbroken clean-room replay of the complete V2-PIN-9 Lean selection on `BUILD_HOST` from empty object directories. The selection combines all 2,829 V2-PIN-7 modules from [PIN7CLOSE.md](PIN7CLOSE.md) with `Cost3.Security`, `Cost3.Proved`, the nine `b3model` and 139 `Rank5` dependencies, the staged V2-PIN-9 translations (`AspisV2Pin8` from `3d002b03`, `AspisV2ProverPin8` from `1e91640d`, `AspisV2ClientPin8` from `86239948`), the extracted R16 key-tree package (`AspisTree16`), the 24 `nkmodel` modules, the three `nkwallet` lanes (`14` in `mask`, `33` in `arith` including the seven V2-PIN-9 arithmetic and canonical-input helper modules, `143` in `join`), the 15 `nkrefine` modules (including `Pin9VerifierArith`, `Pin9VerifierLoops` and `Pin9VerifierScan`), and all 33 `complete9` per-step completeness modules. Every module compiled cleanly without reusing per-lane or historical object caches, and every audited headline stayed strictly within the 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv).

## Inputs, proof ports and pre-checks

Before launching the replay, `bash docs/v2-128/pin_check9.sh .` passed with 7 passed and 0 failed, and `python3 -B docs/v2-128/replay/replay_pin9.py ... --check` validated the complete 3,251-module DAG and verified every pinned source digest, including all 2,829 V2-PIN-7 inputs, all 148 `b3model` and `Rank5` modules, all 12 raw V2-PIN-9 Lean files against [pin9-raw-lean.sha256](pin9/pin9-raw-lean.sha256), and byte-identity of the Pool translation (`AspisV2Pool.Funs`, `25c09b9f`) and every external template file against V2-PIN-8. The replay used Lean 4.36.0-rc2 (`b35cb10c`), the Aeneas Lean backend (`0d21a9ec`), and the pinned `BCHLink` library.

| Component | Module | Pinned source SHA-256 prefix | Notes |
| --- | --- | --- | --- |
| PIN-7 verifier | `AspisV2.Funs` | `34321ed9` | ELF `2c304c5d` |
| PIN-7 / PIN-8 / PIN-9 Pool | `AspisV2Pool.Funs` | `25c09b9f` | ELF `6e7e3627` (unchanged in PIN-9) |
| PIN-7 prover | `AspisV2Prover.Funs` | `16506334` | Joint externals |
| R13 client | `AspisV2Client.Funs` | `83aeeae3` | Wrapper `cc3f06a0` |
| PIN-9 verifier | `AspisV2Pin8.Funs` | `3d002b03` (staged `2242cb7c`) | ELF `6c2b434b` (`mod_both` + `v9` bindings) |
| PIN-9 prover | `AspisV2ProverPin8.Funs` | `1e91640d` (staged `0d55bb20`) | Reuses `AspisV2Prover` externals |
| PIN-9 client | `AspisV2ClientPin8.Funs` | `86239948` (staged `6c28aeaa`) | Reuses concrete `AspisV2Client` iterator helpers |
| R16 key tree | `AspisTree16.Funs` | `69a40d87` | Committed under `nkrefine/AspisTree16/` |

To close the remaining V2-PIN-9 prover and completeness obligations documented in [V2-PIN-9.md](V2-PIN-9.md), I added canonical-input equality wrappers in [Pin9ProverCanon.lean](nkwallet/arith/Pin9ProverCanon.lean), [Pin9ProverHelpersA.lean](nkwallet/arith/Pin9ProverHelpersA.lean), [Pin9ProverHelpersB.lean](nkwallet/arith/Pin9ProverHelpersB.lean) and [Pin9ProverHelpers.lean](nkwallet/arith/Pin9ProverHelpers.lean) for the 11 prover-only `mul_m31` helpers (`line_values_into_f5`, `interpolate_28_f`, `carried_claims_f5`, `build_copy_helper_f5w24.slice_sum` and single-cell `mul_m31`, `build_certificate_and_hints_f5_loop2`, `build_certificate_and_hints_f5_loop4`, `claim_payload`, `point_claims_f5`, `combine`, `eval_at_ood`, `append_openings` and `ranks_joint_g_loop5`), ported their eight callers (`SumcheckDriverProverNK`, `CopyHelperProverNK`, `CertProverNK`, `CommitHelpersProverNK`, `OpeningProverNK`, `HidingRankProverNK`, `ArithCommitNK` and `ArithOpeningNK`) plus `ArithReplayNK` and `ArithTerminalNK`, and ported the two `complete9` modules that invoked `red1` totality and canonical-scan rewrites (`RevSemanticNK9` and `TopReverseNK9`). None of these ports changed any headline theorem statement. As in [REPLAY8.md](REPLAY8.md), [replay_pin9.py](replay/replay_pin9.py) stages `AspisV2Pin8/Types.lean` (`95c3b92e`) as a direct re-export of PIN-7 `AspisV2.Types` so all type declarations remain definitionally shared across namespaces, and keeps the two mechanical PIN-7 replay patches (`core.result.Result.map_err` in `compose6.RegistryAuth` and `WalletSeeds7` in `closeout7`).

## Measured replay results

I executed the final replay at source revision `179ed6e674fb3f600cb673b9f25c690931dece12` on branch `v2-128-pin9` inside a fresh scratch directory on `BUILD_HOST` with completely empty object directories and no reuse of any per-lane or historical object cache. Each Lean invocation ran `lake env lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, with three concurrent workers (`24` GiB aggregate `MemoryMax`). Every compilation receipt is recorded in [runs-pin9.tsv](replay/runs-pin9.tsv) and summarised in [SUMMARY-pin9.txt](replay/SUMMARY-pin9.txt).

| Group | Modules | Exit 0 | Failed | Summed wall seconds | Peak RSS in KiB | Swaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `pin5_base` (including `Cost3.Security`, `Cost3.Proved`) | 1,211 | 1,211 | 0 | 5,372.86 | 6,301,720 | 0 |
| PIN-7 joint cone (`run/*`) | 1,579 | 1,579 | 0 | 10,502.40 | 7,155,684 | 0 |
| PIN-7 `closeout`, `closeout7`, `jointwit`, `Vault7` | 41 | 41 | 0 | 141.18 | 5,471,104 | 0 |
| `b3model` and `Rank5` | 148 | 148 | 0 | 822.80 | 5,774,620 | 0 |
| PIN-9 translations and `AspisTree16` | 10 | 10 | 0 | 191.90 | 4,318,792 | 0 |
| `nkmodel` | 24 | 24 | 0 | 284.70 | 5,087,172 | 0 |
| `nkwallet/mask` | 14 | 14 | 0 | 482.17 | 6,735,236 | 0 |
| `nkwallet/arith` | 33 | 33 | 0 | 577.10 | 6,931,656 | 0 |
| `nkwallet/join` | 143 | 143 | 0 | 1,223.28 | 6,944,100 | 0 |
| `nkrefine` | 15 | 15 | 0 | 313.50 | 6,088,988 | 0 |
| `complete9` | 33 | 33 | 0 | 482.24 | 6,643,064 | 0 |
| Standalone audits (`AuditArith`, `AuditBase`, `AuditJoint`, `AuditPin9`) | 4 | 4 | 0 | 7.42 | 5,921,860 | 0 |
| **Total / peak** | **3,255** | **3,255** | **0** | **20,401.55** | **7,155,684** | **0** |

The unbroken single-pass compilation of all 3,251 selection modules finished in 6,949.99 seconds elapsed (exit 0, 0 failed, 0 blocked, 0 swaps), and [collect_pin9.py](replay/collect_pin9.py) verified all 3,251 receipts and compiled the four standalone audit modules in 8.48 seconds elapsed (exit 0, 5,921,860 KiB peak RSS, 0 swaps), giving 6,958.47 seconds combined wall time. Peak single-module RSS across all 3,255 compilations was 7,155,684 KiB (6.82 GiB) on `run/main_cone10:CommitC1C2Refine`. The five longest-running modules were `compose6.PWrite` (660.47 s), `nkwallet.join.RenderMeasureNK` (223.66 s), `nkwallet.mask.B12P14MeasureNK` (218.65 s), `Priv.P14.Measure` (190.11 s), and `iff.Pin5AlgebraData` (185.77 s). After copying the receipts back to the repository, I deleted the scratch build outputs on `BUILD_HOST`.

## Axioms audit

In [collect_pin9.py](replay/collect_pin9.py), I compiled `AuditBase`, `AuditArith`, `AuditJoint`, and [AuditPin9.lean](replay/AuditPin9.lean) in empty audit directories with no opened namespaces so Lean printed fully qualified axiom names for every audited declaration. Across all 236 declarations recorded in [axioms-pin9.tsv](replay/axioms-pin9.tsv), every one of the 181 PIN-6 reference declarations, 39 public-document declarations, and 49 baseline rows matched its recorded axiom set verbatim. Zero declarations contained `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`, and the union of all axioms across all 236 declarations equals the exact 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv) with zero added or removed axioms.

| Headline declaration | Audit module | Axioms | Baseline check |
| --- | --- | ---: | --- |
| `V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64` / `red1_eq_of_lt` | `AuditPin9` | 3 | Standard Lean only |
| `V2.NKWallet.Arith.Pin9ProverArith.eq_pin9_red_u64` / `red1_eq_of_lt` | `AuditPin9` | 3 | Standard Lean only |
| `V2.NKRefine.Closeout8.single8_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.native_pool8_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.spl_pool8_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.pool8_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.native_pool8_general_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.spl_pool8_general_code` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK` | `AuditPin9` | 8 | Within baseline |
| `V2.NKRefine.Verifier.verifier_pin8_extracts_nk` | `AuditPin9` | 8 | Within baseline |
| `V2.NKRefine.WalletCode.WalletCodeNK.wallet_privacy` | `AuditPin9` | 26 | Within baseline |
| `V2.NKRefine.WalletCode.WalletCodeNK.browser_privacy` | `AuditPin9` | 26 | Within baseline |
| `V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq` | `AuditPin9` | 6 | Within baseline |
| `V2Model.NK.Pool8.single8` / `native_pool8` / `spl_pool8` | `AuditPin9` | 69 | Within baseline |
| `V2.NKWallet.Mask.PrivacyNK.pin8Header_privacy_nk` | `AuditPin9` | 3 | Within baseline |
| `V2.NKWallet.Arith.attempt_nk_open_refines_wire` | `AuditPin9` | 19 | Within baseline |
| `V2.NKWallet.Join.ArithDecisionBridgeNK.decision15_arithmetic_exact_nk` | `AuditPin9` | 19 | Within baseline |
| `V2.NKWallet.Join.Client7NK.client7_nk` | `AuditPin9` | 22 | Within baseline |
| `V2.NKWallet.Join.Wallet7NK.marginal_nk` | `AuditPin9` | 26 | Within baseline |
| `V2.Complete9.reachable_honest_payment_accepts_and_settles_pin8` | `AuditPin9` | 83 | Within baseline |
| `V2.Complete9.reachable_step_completeness_pin8` | `AuditPin9` | 19 | Within baseline |
| `V2.Complete9.reachable_wallet_realOut_step_bound_pin8` | `AuditPin9` | 22 | Within baseline |
| `V2.Complete9.v2_pin8_sol_and_spl_realisable9` | `AuditPin9` | 3 | Standard Lean only |
| `V2.Closeout7.single` / `native_pool7` / `spl_pool7` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.Closeout7.pool7` / `native_pool7_general` / `spl_pool7_general` | `AuditPin9` | 86 | Exact 86/86 match |
| `V2.JointWitness.joint_native` / `joint_spl` | `AuditPin9` | 86 | Exact 86/86 match |

## Scope

This replay establishes that the complete 3,251-module V2-PIN-9 Lean selection (including `nkrefine`, `nkwallet`, and `complete9`) and all four standalone audit modules compile cleanly from empty object directories on the pinned V2-PIN-7 and V2-PIN-9 translations (`AspisV2` `3d002b03`, `AspisV2Prover` `1e91640d`, `AspisV2Client` `86239948`, and unchanged `AspisV2Pool` `25c09b9f`) with zero axioms outside the 86-name baseline. The security obligations outside this replay remain those listed in [CLOSEOUT8.md](CLOSEOUT8.md#remaining-obligations): constructing a concrete joint spending instance with a result-dependent wallet and verifying parsed stage counts across all schedule paths, justifying the Solana runtime, allocation, entropy, browser framing and durable publication premises, supplying independent accounting for both work meters alongside concrete bounds for SHA-256 binding and the Poseidon2 and HKDF games in [TRUST-V2.md](TRUST-V2.md), and formally proving a uniform compute-unit ceiling in Lean alongside the analytical static ELF bound in [V2-PIN-9.md](V2-PIN-9.md).

## Reproduction

From the repository root, run `bash docs/v2-128/pin_check9.sh .`. On `BUILD_HOST` with Lean 4.36.0-rc2 on `PATH` and `AENEAS_LEAN` and `BCHLINK_LIB` exported, invoke [replay_pin9.py](replay/replay_pin9.py) against fresh output directories followed by [collect_pin9.py](replay/collect_pin9.py):

```sh
python3 -B docs/v2-128/replay/replay_pin9.py "$MAIN" "$BROWSER" "$JOINT" "$B3MODEL" "$B3RANK" "$PIN9_EMIT" "$OUT" --workers 3 --manifest-out docs/v2-128/replay/SELECTION-PIN9.tsv
python3 -B docs/v2-128/replay/collect_pin9.py "$OUT" --revision "$(git rev-parse HEAD)"
```

Branch `v2-128-pin9`, source revision `179ed6e674fb3f600cb673b9f25c690931dece12`, manifest [SELECTION-PIN9.tsv](replay/SELECTION-PIN9.tsv), headlines [HEADLINES-PIN9.tsv](replay/HEADLINES-PIN9.tsv), audit module [AuditPin9.lean](replay/AuditPin9.lean), and receipts [runs-pin9.tsv](replay/runs-pin9.tsv), [axioms-pin9.tsv](replay/axioms-pin9.tsv), and [SUMMARY-pin9.txt](replay/SUMMARY-pin9.txt).
