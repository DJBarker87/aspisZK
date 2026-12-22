# The PIN-5 withdrawal through the second commitment

I proved in Lean that the translated prover reaches the sumcheck input for the recorded withdrawal under eighteen library contracts with the corrected oracle. I proved the two layout counts, both copy constraints on every row and all four helper sums. I also checked the two relation rounds and all six certificate messages for specified inputs. I have not proved issuance of the withdrawal from the library contracts alone.

## The two row counts

The prover first builds the legacy mask material. In [PROVER10](PROVER10.md) I left the sort and deduplication of 16-bit row indices unspecified. I added [two library contracts](prover11/Contracts11.lean) for these operations. The sort terminates with a nondecreasing permutation. Deduplication retains one entry from each consecutive run, in order. I gave a joint pure Lean interpretation of all eighteen contracts for any oracle. The same polymorphic sort and deduplication functions handle both widths. I found no further 16-bit library variant on this path.

I proved that the [translated enumeration](prover11/Rows11.lean) returns 136 links. After sorting the 272 endpoints and [removing repetitions](prover11/Dedup11.lean), I obtained 214 strictly increasing indices. [Marking them](prover11/Mark11.lean) leaves 810 of the 1,024 rows inactive. I checked the [free-cell predicate](prover11/layout.py) separately for each of 16 columns and proved that the [translated scan](prover11/Columns11.lean) appends 3,773 cells.

The subsequent PIN-5 payment calculation uses a different schedule with 138 links and 213 active rows. For each of two helper columns I proved that the translated routine computes the model values at these 213 indices. At the other 811 indices I proved that the copy contributions vanish and that [the padding sums to zero](prover11/Inactive11.lean). The 810 inactive rows above belong to the legacy mask builder.

## Execution and the equations at sumcheck

I used the [exact-key extension](prover10/Extension10.lean) of the recorded answers, with SHA-256 on every other input. Both external hash interfaces in the corrected execution use this function. In the [prefix proof](prover11/prefix.py) I followed the translated calls through the first commitment, both padded helpers and the second commitment. I obtained the actual sumcheck arguments before using any hypothesis on the sum of the constraints. This is a symbolic execution result. I did not calculate the numerical roots of the trees in Lean.

I identified [all 27 base columns](prover11/Base11.lean) with the masked trace. The earlier rows agree on the overwritten cells and on the retained cells. The inactive-row balance then determines the last row. I proved [both copy lanes](prover11/Copy11.lean) for these arguments and checked [each enabled link](prover11/Links11.lean) by comparing its endpoint widths and constrained words. With these equalities the active contributions cancel, including when the translated prover skips a zero denominator. Together with the padding calculation this proves [the four helper sums](prover11/Sums11.lean). Vanishing of the full row constraints is now equivalent to vanishing of the 31 remaining lanes on the fixed unmasked representative.

## The padded buffer and the six coefficient pairs

I extracted the two 240-byte slices at offsets 9,880 and 10,152 of the [padded buffer](prover11/Rounds11.lean). I proved the results of both translated [relation rounds](prover11/relations.py) for the recorded input claim and folding challenges. Given the recorded query claim as well, I derived the 80 bytes absorbed before the final batching challenge.

I checked [18 SHA-256 replies](prover11/hashes.py) in six jobs with four compression blocks each. These cover the batching step and the five transitions needed to determine the last message. I proved the replies for both SHA-256 and the corrected oracle.

For the final calculation I used the recorded vector and a second vector of 64 weights computed in [Python](prover9/audit.py). I proved the [tuple arithmetic](prover11/arithmetic.py) in the two field extensions and checked each [partial sum and fold](prover11/coefficients.py) in Lean. Each coefficient pair consists of the inner product on the even entries and the inner product on the odd minus even differences. I obtained all [480 recorded bytes](prover11/Six11.lean). Applying this calculation to the translated execution requires identifying the 64 supplied weights with the model weights at its replay input.

## Issuance and the remaining obligations

The [Compose statement](compose/Prover.lean) separates conditional refinement from issuance of a particular byte vector. I proved [the corrected prefix result](prover11/Bridge11.lean) with only the corrected library contracts. The [issuance theorem](prover11/Withdrawal11.lean) `recorded_issuance` connects the corrected calculation to the real host, including the encoded proof and driver success at attempt zero. Its outstanding hypotheses are as follows.

* Prove agreement with SHA-256 on the selected domain. The direct real-host version, `real_withdrawal`, needs only the 14,004 initial input equations when the execution premises are supplied at the real host.
* Verify the 31 remaining lanes of the unmasked withdrawal. Prove that the translated attempt reaches replay with the recorded 64,472-byte prefix, ordered queries, canonical field inputs, circle parameters and incoming state. This includes the sumcheck, opening and rank checks.
* Prove preparation of the padded proof, geometry, projection, joint base calculation, line sums and cubic equality. Identify the initial relation claim, query claim, two folding challenges and the 64 weights at this replay input.

The [previous census](PROVER10.md#which-hash-inputs-occur) measured 18,873,292 distinct inputs outside the selected domain. The fallback specifies their values without supplying a proof of the resulting commitment roots or the transcript. I did not undertake a full hash replay.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log arguments, PIN-5 refinement and correspondence with the compiled verification and settlement path. The [prior signed withdrawal](EXTRACT6.md) used 1,264,808 CU for verification and pool settlement in one transaction after proof staging, within 1,300,000 CU. I made no new CU measurement or on-chain change.

## Reproduction and measurements

I used branch `v2-128-prover11`, proof source revision `cd3df32e4a6`, [V2-PIN-5](V2-PIN-5.md) and Lean 4.36.0-rc2. All 38 pin checks passed. I verified the 1,241 staged sources and used a fresh object directory with the matching PIN-5 cache on the import path. I compiled the focused dependencies and new targets individually. I did not repeat the full frozen manifest.

Each scope had a 6 GiB high watermark, an 8 GiB limit and zero swap allowance. Two exploratory reductions reached the Lean memory limit at 7,168,540 and 7,168,532 KiB. I replaced repeated array updates with [functional counters](prover11/Sparse11.lean) and separated the endpoint traversal from the schedule calculation. I kept the same cap. The resulting schedule check took 15.50 seconds and peaked at 6,094,180 KiB.

All 178 [recorded targets](prover11/runs.tsv) exited with status zero and zero swaps. The sum of wall times was 2,334.43 seconds, including 399.43 seconds for the 69 new targets. Peak process RSS was 7,180,208 KiB overall and 6,094,180 KiB for the new targets. The six SHA-256 jobs took 51.82 seconds in aggregate.

I compared 431 previous axiom reports and checked [169 new reports](prover11/axioms.tsv). For the joint interpretation, copy lanes, helper sums, transcript replies and six coefficient pairs Lean reported only `propext`, `Classical.choice` and `Quot.sound`. For the prefix and issuance bridges Lean reported 38 declarations including the external types and operations in the translation. The hypotheses of the conditional theorems are explicit in their statements.

| Artefact | SHA-256 |
|---|---|
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |
| Six messages | `8726a648b115f40723df71f3aa6d31f525e9e2b747ea822093f4f49a667b07ec` |
| Run receipts | `aed4f312669c6ce3177980207674a6eca5b040dbcb0705fe408d055df0d36115` |
| New axiom reports | `05e7f1513441fcfa7bfebdb8bd41355dcd4762c4a88557bdbbe100d54f5c1dcb` |

Set the translation and cache variables as in [PROVER9](PROVER9.md#reproduction). Use an unused absolute directory for `FRESH` and run the compilation on the build host.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
P=$PWD/docs/v2-128/prover11
bash "$P/stage.sh" "$FRESH"
(cd "$FRESH/work" && bash "$P/check.sh")
```
