# The PIN-5 withdrawal at replay

I proved all 31 outstanding payment lanes, the sumcheck calculation up to sampling, and the 64 replay weights at the recorded input. I also proved the geometry checks, the weight projections and both cubic evaluations for specified coefficients. **I did not establish withdrawal issuance from the eighteen library contracts alone.**

In [Withdrawal12.lean](prover12/Withdrawal12.lean), `refinement` gives `ProverRefinesModel5` and the encoding of the recorded 65,372 bytes without hypotheses. In [Compose](compose/Prover.lean) the refinement concerns executions that satisfy the stated conditions. For issuance we must also prove that the translated driver produces this particular vector. I obtained that conclusion conditionally in `real_issuance`, `corrected_issuance` and `minimal_issuance`, including success at attempt zero.

## SHA-256

I used the [exact-key extension](prover10/Extension10.lean) with two choices of domain. The original corrected oracle uses 15,267 distinct inputs in the [measured withdrawal](PROVER10.md#which-hash-inputs-occur). For the smaller oracle I retained recorded answers only for the interior counters in five streams. Everywhere else I used the mathematical SHA-256 function.

I reused twelve fixed hashes and both endpoints of each stream from PROVER8. I checked the five remaining fixed hashes in [five separate modules](prover12/seeds.py), with four compression blocks for the source seed and three each for the four tree keys. Together with the eighteen [certificate replies](prover11/Reads11.lean), this accounts for 45 checked replies. I proved agreement of the original corrected oracle outside the remaining draws and events in [`Seeds.outside`](prover12/domain.py).

| Stream | First interior counter | Last interior counter | Replies still required |
|---|---:|---:|---:|
| Legacy mask | 1 | 2,667 | 2,667 |
| Trace noise | 1 | 8,244 | 8,244 |
| Mask column | 1 | 1,022 | 1,022 |
| First helper | 1 | 1,022 | 1,022 |
| Second helper | 1 | 1,022 | 1,022 |
| Total | | | 13,977 |

For the smaller oracle I proved the initial equations and the six certificate reads. In `Seeds.exact_draws` I proved that this oracle equals SHA-256 if and only if the 13,977 equations in `Seeds.Interior` hold. I did not prove those equations. For the original corrected oracle one must also verify the remaining recorded events. The exact-key extension specifies a value for each omitted input. To identify the actual prefix we still need the numerical commitments, the resulting transcript and the opening data. The earlier count of 18,873,292 omitted inputs concerns the larger selection. I did not replay the full hash stream.

## The rows and the execution

I used [one generic lane lemma and 31 instances](prover12/lanes.py). For seven Poseidon lanes I proved the [transition equations](prover12/Transition12.lean) and checked the auxiliary words at 627 active steps in 57 blocks. For the other 24 lanes I proved that each [payment slot](prover12/Payment12.lean) vanishes outside its candidate rows. I evaluated the remaining entries in the base field and proved that the embedding preserves the payment calculation, including occupancy and D1. Combining these equations with [the copy and helper results](PROVER11.md) gives all row constraints on the 1,024 rows and all four helper sums for the corrected execution.

I applied the [translated sumcheck theorem](prover12/opening.py) to these arguments. The prover obtains a 5,619-byte transcript and a 2,405-byte record before sampling the three points. If sampling succeeds, the prover reaches the opening call with their concatenation of length 8,024. If sampling returns no triple, the attempt returns `Rejected`. I proved [error propagation](prover12/Execution12.lean) through the opening and path calls. Under the corresponding library contracts, either the prover reaches replay or it returns [the same error](prover12/Outcomes12.lean) at the replay checkpoint and at the attempt, with error code `Rejected` or `Transcript`.

## The recorded input and padded arithmetic

I constructed a [replay input](prover12/Recorded12.lean) with the recorded 64,472-byte prefix. I proved canonicality, the three circle parametrisations, query order and the 21 replay nodes. For each weight I combined the [sixteen terms of the dual calculation](prover12/Dual12.lean) with the weighted query sum. I proved equality with all 64 entries used for the [six coefficient pairs](prover11/Six11.lean), in eight groups of eight. These equalities hold for the constructed input.

I proved that the translated geometry routine accepts the [420 hint bytes](prover12/Geometry12.lean), including the inverse checks for all five divisors in each row. I then proved the [circle and line projections](prover12/project.py). I calculated candidate coefficients from the withdrawal in [Python](prover12/cubic.py). In [Lean](prover12/Padded12.lean) I identified both folding challenges, checked the two translated cubic evaluations on those coefficients, proved equality at the first comparison and recovered the query claim from the second evaluation.

## Remaining conditions for issuance

In addition to `Pinned11`, the direct real-host theorem requires the following facts.

* Prove the interior SHA-256 equations above.
* Prove that the actual replay call returns exactly `recorded`. This requires the commitments, successful point and query sampling, successful rank checks, the opening bytes, and identification of the incoming state and field arguments.
* Prove `Poly.Prepared g` for the padded buffer. This includes the translated preparation call, the correspondence of its fields with the replay input and identification of the initial relation claim.
* Prove that `joint_base_g` returns `Poly.merged` and that the two translated calls to `line_sums_half_g` return `Poly.low` and `Poly.high`. The cubic checks use these three arrays as inputs.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log arguments, PIN-5 refinement and correspondence with the compiled verification and settlement path. The [earlier signed withdrawal](EXTRACT6.md) used 1,264,808 CU for verification and pool settlement in one transaction after staging, within the 1,300,000 CU budget. I made no on-chain change or new CU measurement.

## Reproduction and measurements

I used proof source revision `9d63bc5a5b97923d1bb0604ffeac27a9f38f40f7`, [V2-PIN-5](V2-PIN-5.md) and Lean 4.36.0-rc2. All 38 pin checks passed. I verified 1,241 staged source hashes and built the focused dependencies in a fresh object directory with the matching PIN-5 cache on the import path. I did not repeat a full manifest replay.

Each Lean job ran with a 6 GiB high watermark, an 8 GiB limit and zero swap allowance. An exploratory four-step reduction reached Lean's memory limit. I isolated the auxiliary words in `extra_eq` and checked `Transition12` under the same limit. I stopped a slow evaluation of the query nodes and reused the binary exponentiation steps from [the circle calculation](b3replay/WGeom.lean). I also stopped a slow unfolding of the full replay input and used the state projection alone.

All 243 [recorded targets](prover12/runs.tsv) exited with status zero and zero swaps. The sum of their wall times was 2,445.24 seconds, including 338.46 seconds for 63 new targets. Peak process RSS was 7,198,224 KiB overall and 5,255,076 KiB for the new targets. The five additional SHA-256 jobs took 30.86 seconds in aggregate.

I compared 622 prior axiom reports and checked [200 new reports](prover12/axioms.tsv). For the lanes, weights, geometry, projections, cubic comparison and domain equivalences Lean reported only `propext`, `Classical.choice` and `Quot.sound`. For the issuance theorems Lean reported 38 declarations including external types and operations in the translation. The premises above are explicit in the theorem statements.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Withdrawal12.lean | `1ebf8e2b7fdb5f21d2fd923374e373a0dcbd93f43406fc283287207bac8bf60b` |
| Run receipts | `89273bc1837ff5c339d5bc6deed4c9b034c0ab1bb0eda64f41ef124e6be5dabd` |
| New axiom reports | `4fb92b1631ca82b2eefa3c65d007247a5320ee15206f5501cf732621ea6a76e0` |

Set the translation and cache variables as in [PROVER9](PROVER9.md#reproduction). Use a fresh absolute directory for `FRESH` on the build host.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
P=$PWD/docs/v2-128/prover12
bash "$P/stage.sh" "$FRESH"
(cd "$FRESH/work" && bash "$P/check.sh")
```
