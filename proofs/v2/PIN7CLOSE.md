# Pool histories and the PIN-7 replay

I checked the native SOL and legacy SPL Pool theorems and replayed the complete release closure against the [version 5 master record](V2-PIN-7.md). At initialisation the Pool records the SPL vault authority bump in byte 50. At withdrawal the Pool derives the authority with the stored bump and signs both transfers with the same seeds. After proof staging, the Pool verifies and settles each payment in one transaction.

The [general theorems](closeout7/Pool7.lean), `native_pool7_general` and `spl_pool7_general`, assume an executed history from initialisation and a correspondence between ledger events and submitted payments. In [Single7.lean](closeout7/Single7.lean) I checked `native_pool7` and `spl_pool7` with one payment, one submission and no prior queries. Under the [oracle schedule condition](CLOSEOUT7.md#counting-the-verifier-calls), the probability of the STARK failure event is below `2^(-133)`. For note conservation the bound also includes the Poseidon2 collision term at the combined ledger and external work. Under the wallet assumptions the statistical distance from the simulator is below `2^(-130.24)`.

In the [joint instances](jointwit/Joint.lean), `joint_native` and `joint_spl`, the wallet runs on a fixed request. The native history includes a deposit, checkpoint and withdrawal. The SPL history includes a transfer and a second checkpoint before withdrawal. Both proofs apply [Pool6](closeout/Pool6.lean) to the [prescribed executions](JOINTWIT.md). The wallet request can differ from the submitted payments. The four Pool7 statements quantify over the wallet and ledger data separately.

## Focused checks

On BUILD_HOST I first checked the [joint translations and vault lemma](pin7close/focused/individual.tsv) from `cd184ecf21a`. The 14 commands exited 0 in a combined 139.56 seconds with peak process RSS of 4,268,756 KiB and zero swaps. I then built the [dependencies of the joint instances and Pool theorems](pin7close/focused/runs.tsv) from fresh objects at `c6178e4a449`. The 2,020 commands exited 0 in 4,558.87 seconds elapsed, with peak process RSS of 7,160,952 KiB and zero swaps. Each of the six [axiom lists](pin7close/focused/axioms.tsv) equals the union of the [49 reference rows](auditfix/axioms-pin6.tsv), with 86 distinct names.

## Complete clean replay

I replayed all 2,829 modules of the release closure from empty object directories on BUILD_HOST using [replay.py](pin7close/replay.py). The initial run from `8f529139c80` compiled 2,825 modules in 5,659.74 seconds with peak process RSS of 7,153,876 KiB and zero swaps before `compose6.RegistryAuth` (PIN-6 source `e179ee54699b`) failed with exit 1 at line 214, blocking `compose6.Withdrawal`, `SpendLinked10` and `AuditUnify10`. In PIN-7 `AspisV2Pool.registry.authenticate_verifier_selection_v2` wraps registry decoding in `core.result.Result.map_err` before the stored-bump address check, so the first `simp only` in `poolSelectionProved` did not reduce the decoded registry record. Adding `core.result.Result.map_err` to that `simp only` list in [replay.py](pin7close/replay.py) (patched source `59ced4478ddb`, revision `c0aa895ad626a01b0276a79efe3545213014d919`) closed `compose6.RegistryAuth` with zero warnings in 3.42 seconds and 5,015,068 KiB peak RSS. Resuming the clean workspace from those fresh objects compiled all four remaining modules in 18.57 seconds (5,592,796 KiB peak RSS, zero swaps), and [collect.py](pin7close/collect.py) verified all 2,829 compilation receipts and ran the three headline audit modules (`AuditArith`, `AuditBase`, `AuditJoint`) in 5.63 seconds (5,463,124 KiB peak RSS, zero swaps).

| Stage | Target | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---|---:|---:|---:|---:|
| Clean replay (initial pass) | 2,825 of 2,829 modules (`compose6.RegistryAuth` failed, 3 blocked) | 1 | 5,659.74 | 7,153,876 | 0 |
| Clean replay (resumed after fix) | `compose6.RegistryAuth`, `compose6.Withdrawal`, `SpendLinked10`, `AuditUnify10` | 0 | 18.57 | 5,592,796 | 0 |
| Receipt check and headline audits | `AuditArith`, `AuditBase`, `AuditJoint` and 2,829 receipts | 0 | 5.63 | 5,463,124 | 0 |
| `AuditArith` | 14 arithmetic declarations | 0 | 1.63 | 4,933,152 | 0 |
| `AuditBase` | 4 standalone soundness and Faerie Gold declarations | 0 | 1.59 | 4,717,420 | 0 |
| `AuditJoint` | 21 joint verifier, Pool, expiry and wallet declarations | 0 | 1.93 | 5,463,124 | 0 |

The [2,832 compilation receipts](pin7close/clean/runs.tsv) record exit status 0, zero swaps and per-module source SHA-256 digests for all 2,829 closure modules and the three audit modules at [revision `c0aa895ad626a01b0276a79efe3545213014d919`](pin7close/clean/revision.txt), with overall peak process RSS of 7,153,876 KiB (`CommitC1C2Refine`) and combined wall time of 5,683.94 seconds across the three stages ([time.tsv](pin7close/clean/time.tsv)). Across all 249 audited declarations in [axioms.tsv](pin7close/clean/axioms.tsv), every declaration in the 181-row reference set, the 39 public-document declarations and the 49 baseline rows matches its recorded PIN-6 axiom set exactly. Each of the six PIN-7 headlines (`V2.Closeout7.native_pool7`, `V2.Closeout7.spl_pool7`, `V2.Closeout7.native_pool7_general`, `V2.Closeout7.spl_pool7_general`, `V2.JointWitness.joint_native` and `V2.JointWitness.joint_spl`) uses the exact 86-name union of [axioms-pin6.tsv](auditfix/axioms-pin6.tsv), with no new axioms and no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

## Reproduction

I used Lean 4.36.0-rc2 with the external BCHLink, Aeneas and Mathlib libraries of the [earlier replay](release1/results-pin6/dependencies.tsv). Each invocation of `lake env lean` ran with one worker in a separate systemd scope with 6 GiB high, 8 GiB maximum and swap disabled. Up to three files compiled concurrently.

Use the staged source directories of the [R13 main replay](release1/results-pin6/runs-release1.tsv) as `MAIN`, the [browser staging output](closeout/stage.py) as `BROWSER` and the [joint PIN-7 sources](pin21/joint.py) as `JOINT`. The replay reads source files from those directories. It checks all 2,788 original source hashes before applying the [PIN-7 overlay](pin21/cone.py) and the `compose6.RegistryAuth` unfolding adjustment. The standalone and joint packages have separate external declarations. The wallet and prover each define a module called `Seeds7`, so the staged wallet module is named `WalletSeeds7` and the corresponding import in `Compare7` uses that name.

From this directory, set `BCHLINK_LIB` and `AENEAS_LEAN` and put the pinned Lean toolchain first on `PATH`. Choose unused output directories.

```sh
python3 -B pin7close/replay.py "$MAIN" "$BROWSER" "$JOINT" "$CHECK" --check
python3 -B pin7close/replay.py "$MAIN" "$BROWSER" "$JOINT" "$FOCUS" --focus --workers 3
python3 -B pin7close/collect.py "$FOCUS" --focus --revision "$REV"
python3 -B pin7close/replay.py "$MAIN" "$BROWSER" "$JOINT" "$CLEAN" --workers 3
python3 -B pin7close/collect.py "$CLEAN" --revision "$REV"
```

## Scope

The [campaign obligations](CLOSEOUT7.md#remaining-obligations) include connecting the wallet outputs to the actual submissions, verifying the schedule on all paths, justifying execution and randomness premises and bounding the work and binding terms. A uniform compute bound also requires coverage of every admitted proof and Pool layout. The [signed measurements](V2-PIN-7.md#signed-litesvm-measurements) apply to the tested transactions.
