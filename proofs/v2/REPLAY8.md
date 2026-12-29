# Clean-room Lean replay of the V2-PIN-8 selection (REPLAY8)

I ran a single unbroken clean-room replay of the complete V2-PIN-8 Lean selection on `BUILD_HOST` from empty object directories. The selection combines all 2,829 V2-PIN-7 modules from [PIN7CLOSE.md](PIN7CLOSE.md) with `Cost3.Security`, `Cost3.Proved`, the nine `b3model` and 139 `Rank5` dependencies, the staged V2-PIN-8 translations (`AspisV2Pin8`, `AspisV2ProverPin8`, `AspisV2ClientPin8`), the extracted R16 key-tree package (`AspisTree16`), the 24 `nkmodel` modules, the three `nkwallet` lanes (`14` in `mask`, `26` in `arith`, `143` in `join`), and the 12 `nkrefine` modules. Every module compiled cleanly without reusing per-lane or historical object caches, and every audited headline stayed strictly within the 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv).

## Inputs, pre-checks and mechanical fixes

Before running Lean, `bash docs/v2-128/pin_check24.sh .` passed with 6 passed and 0 failed, and `python3 -B docs/v2-128/replay/build_manifest.py --check` verified all 3,208 module entries in [SELECTION-PIN8.tsv](replay/SELECTION-PIN8.tsv) and all 38 headline rows in [HEADLINES-PIN8.tsv](replay/HEADLINES-PIN8.tsv), including all 248 repository-backed file digests and the exact byte-for-byte match of all 2,829 V2-PIN-7 rows against [pin7close/clean/runs.tsv](pin7close/clean/runs.tsv). The replay used Lean 4.36.0-rc2 (`b35cb10c`), the Aeneas Lean backend (`0d21a9ec`), and the pinned `BCHLink` library, verifying all 16 raw V2-PIN-8 Lean digests against [pin24-raw-lean.sha256](pin24/pin24-raw-lean.sha256) before staging.

| Component | Module | Pinned source SHA-256 prefix | Notes |
| --- | --- | --- | --- |
| PIN-7 verifier | `AspisV2.Funs` | `34321ed9` | ELF `2c304c5d` |
| PIN-7 / PIN-8 Pool | `AspisV2Pool.Funs` | `25c09b9f` | ELF `6e7e3627` (unchanged in PIN-8) |
| PIN-7 prover | `AspisV2Prover.Funs` | `16506334` | Joint externals |
| R13 client | `AspisV2Client.Funs` | `83aeeae3` | Wrapper `cc3f06a0` |
| PIN-8 verifier | `AspisV2Pin8.Funs` | `a99cc563` (staged `e2a85355`) | ELF `391ae187` |
| PIN-8 prover | `AspisV2ProverPin8.Funs` | `4c82b27d` (staged `a02d0efc`) | Reuses `AspisV2Prover` externals |
| R16 client | `AspisV2ClientPin8.Funs` | `d9787e0d` (staged `ba0dad1c`) | Reuses concrete `AspisV2Client` iterator helpers |
| R16 key tree | `AspisTree16.Funs` | `69a40d87` | Committed under `nkrefine/AspisTree16/` |

Two purely mechanical build adjustments were required, neither changing any theorem statement. First, in the initial clean pass `nkwallet.join.SplitEquivCoreNK` exited 1 because `eq_f5w24_prover_deserialize_top_leaves`, `eq_f5w24_prover_SharedLoPoints_new`, and `eq_f5w24_prover_STREAM_BLOCK` were missing from the committed [WorkerParityNK.lean](nkwallet/join/WorkerParityNK.lean) (283 lines, 262 theorems), even though its generator [gen_worker_parity_nk.py](nkwallet/join/gen_worker_parity_nk.py) already listed those roots. Regenerating `WorkerParityNK.lean` from `gen_worker_parity_nk.py` against the pinned `AspisV2Client` and `AspisV2ClientPin8` emissions restored all 15 missing parity lemmas (305 lines, 277 theorems, a strict superset of the previous 262) and cleared the entire selection at commit `3a9ab2deeb9989780f4949cae84bd600c1629f43`. Second, because the PIN-7 `AspisV2/Types.lean` (`7d48aec5`) and the raw PIN-8 `AspisV2/Types.lean` (`887b02d9`) differ only in source-line doc comments, [replay_pin8.py](replay/replay_pin8.py) stages `AspisV2Pin8/Types.lean` as a direct re-export of PIN-7 `AspisV2.Types` rather than redeclaring `PoolV1PairForestMasterV1` and `AuthenticatedAsq8Accounts`, keeping all types definitionally shared across both namespaces. The two mechanical PIN-7 replay adjustments from [pin7close/replay.py](pin7close/replay.py) (`core.result.Result.map_err` in `compose6.RegistryAuth` and naming the wallet copy `WalletSeeds7` in `closeout7`) remain unchanged.

## Measured replay results

I executed the final replay at source revision `3a9ab2deeb9989780f4949cae84bd600c1629f43` on branch `v2-128-replay8` (branched from `4b0e73413800f7dedda6b1734f978526170c8d8a`) inside a fresh scratch directory on `BUILD_HOST` with completely empty object directories and no reuse of any per-lane or historical object cache. Each Lean invocation ran `lake env lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, with three concurrent workers (`24` GiB aggregate `MemoryMax`). Every compilation receipt is recorded in [runs-pin8.tsv](replay/runs-pin8.tsv) and summarised in [SUMMARY-pin8.txt](replay/SUMMARY-pin8.txt).

| Group | Modules | Exit 0 | Failed | Summed wall seconds | Peak RSS in KiB | Swaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `pin5_base` (including `Cost3.Security`, `Cost3.Proved`) | 1,211 | 1,211 | 0 | 5,294.73 | 6,309,336 | 0 |
| PIN-7 joint cone (`run/*`) | 1,579 | 1,579 | 0 | 10,339.50 | 7,169,004 | 0 |
| PIN-7 `closeout`, `closeout7`, `jointwit`, `Vault7` | 41 | 41 | 0 | 134.10 | 5,480,820 | 0 |
| `b3model` and `Rank5` | 148 | 148 | 0 | 819.91 | 5,773,700 | 0 |
| PIN-8 translations and `AspisTree16` | 10 | 10 | 0 | 191.93 | 4,342,724 | 0 |
| `nkmodel` | 24 | 24 | 0 | 285.53 | 5,088,076 | 0 |
| `nkwallet/mask` | 14 | 14 | 0 | 457.84 | 6,726,260 | 0 |
| `nkwallet/arith` | 26 | 26 | 0 | 531.13 | 6,924,572 | 0 |
| `nkwallet/join` | 143 | 143 | 0 | 1,198.21 | 6,936,828 | 0 |
| `nkrefine` | 12 | 12 | 0 | 267.87 | 6,085,164 | 0 |
| Standalone audits (`AuditArith`, `AuditBase`, `AuditJoint`, `AuditPin8`) | 4 | 4 | 0 | 7.66 | 5,844,608 | 0 |
| **Total / peak** | **3,212** | **3,212** | **0** | **19,528.41** | **7,169,004** | **0** |

The unbroken single-pass compilation of all 3,208 selection modules finished in 6,645.89 seconds elapsed (exit 0, 0 failed, 0 blocked, 0 swaps), and [collect_pin8.py](replay/collect_pin8.py) verified all 3,208 receipts and compiled the four standalone audit modules in 8.64 seconds elapsed (exit 0, 5,844,608 KiB peak RSS, 0 swaps), giving 6,654.53 seconds combined wall time. Peak single-module RSS across all 3,212 compilations was 7,169,004 KiB (6.84 GiB) on `run/main_cone10:CommitC1C2Refine`. The five longest-running modules were `compose6.PWrite` (576.38 s), `nkwallet.join.RenderMeasureNK` (205.58 s), `Priv.P14.Measure` (205.52 s), `iff.Pin5AlgebraData` (189.03 s), and `compose6.VFront0` (181.60 s). After copying the receipts back to the repository, I deleted the scratch workspace on `BUILD_HOST`.

## Axioms audit

In [collect_pin8.py](replay/collect_pin8.py), I compiled `AuditBase`, `AuditArith`, `AuditJoint`, and [AuditPin8.lean](replay/AuditPin8.lean) in empty audit directories with no opened namespaces so Lean printed fully qualified axiom names for every audited declaration. Across all 228 declarations recorded in [axioms-pin8.tsv](replay/axioms-pin8.tsv), every one of the 181 PIN-6 reference declarations, 39 public-document declarations, and 49 baseline rows matched its recorded axiom set verbatim. Zero declarations contained `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`, and the union of all axioms across all 228 declarations equals the exact 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv) with zero extra names.

| Headline declaration | Audit module | Axioms | Baseline check |
| --- | --- | ---: | --- |
| `V2.NKRefine.Closeout8.single8_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.native_pool8_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.spl_pool8_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.pool8_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.native_pool8_general_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.spl_pool8_general_code` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK` | `AuditPin8` | 8 | Within baseline |
| `V2.NKRefine.Verifier.verifier_pin8_extracts_nk` | `AuditPin8` | 8 | Within baseline |
| `V2.NKRefine.WalletCode.WalletCodeNK.wallet_privacy` | `AuditPin8` | 26 | Within baseline |
| `V2.NKRefine.WalletCode.WalletCodeNK.browser_privacy` | `AuditPin8` | 26 | Within baseline |
| `V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq` | `AuditPin8` | 6 | Within baseline |
| `V2Model.NK.Pool8.single8` / `native_pool8` / `spl_pool8` | `AuditPin8` | 69 | Within baseline |
| `V2.NKWallet.Mask.PrivacyNK.pin8Header_privacy_nk` | `AuditPin8` | 3 | Within baseline |
| `V2.NKWallet.Arith.attempt_nk_open_refines_wire` | `AuditPin8` | 19 | Within baseline |
| `V2.NKWallet.Join.ArithDecisionBridgeNK.decision15_arithmetic_exact_nk` | `AuditPin8` | 19 | Within baseline |
| `V2.NKWallet.Join.Client7NK.client7_nk` | `AuditPin8` | 22 | Within baseline |
| `V2.NKWallet.Join.Wallet7NK.marginal_nk` | `AuditPin8` | 26 | Within baseline |
| `V2.Closeout7.single` / `native_pool7` / `spl_pool7` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.Closeout7.pool7` / `native_pool7_general` / `spl_pool7_general` | `AuditPin8` | 86 | Exact 86/86 match |
| `V2.JointWitness.joint_native` / `joint_spl` | `AuditPin8` | 86 | Exact 86/86 match |

## Scope

This replay establishes that the complete 3,208-module V2-PIN-8 Lean selection and all four standalone audit modules compile cleanly from empty object directories on the pinned V2-PIN-7 and V2-PIN-8 translations with zero axioms outside the 86-name baseline. The security obligations outside this replay remain those listed in [CLOSEOUT8.md](CLOSEOUT8.md#remaining-obligations): constructing a concrete joint spending instance with a result-dependent wallet and verifying parsed stage counts across all schedule paths, justifying the Solana runtime, allocation, entropy, browser framing and durable publication premises, supplying independent accounting for both work meters alongside concrete bounds for SHA-256 binding and the Poseidon2 and HKDF games in [TRUST-V2.md](TRUST-V2.md), and proving a uniform compute-unit ceiling across all admitted proofs and Pool layouts.

## Reproduction

From the repository root, run `bash docs/v2-128/pin_check24.sh .` and `python3 -B docs/v2-128/replay/build_manifest.py --check`. On `BUILD_HOST` with Lean 4.36.0-rc2 on `PATH` and `AENEAS_LEAN` and `BCHLINK_LIB` exported, invoke [replay_pin8.py](replay/replay_pin8.py) against fresh output directories followed by [collect_pin8.py](replay/collect_pin8.py):

```sh
python3 -B docs/v2-128/replay/replay_pin8.py "$MAIN" "$BROWSER" "$JOINT" "$B3MODEL" "$B3RANK" "$PIN8_EMIT" "$OUT" --workers 3
python3 -B docs/v2-128/replay/collect_pin8.py "$OUT" --revision "$(git rev-parse HEAD)"
```

Branch `v2-128-replay8`, source revision `3a9ab2deeb9989780f4949cae84bd600c1629f43`, manifest [SELECTION-PIN8.tsv](replay/SELECTION-PIN8.tsv), headlines [HEADLINES-PIN8.tsv](replay/HEADLINES-PIN8.tsv), audit module [AuditPin8.lean](replay/AuditPin8.lean), and receipts [runs-pin8.tsv](replay/runs-pin8.tsv), [axioms-pin8.tsv](replay/axioms-pin8.tsv), and [SUMMARY-pin8.txt](replay/SUMMARY-pin8.txt).
