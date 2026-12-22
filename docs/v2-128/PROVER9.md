# The withdrawal prover and the recorded oracle

I proved the terminal calculation for the [PIN-5 withdrawal](b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin) in Lean. I also proved that, once the prover reaches the recorded prefix and the padded verifier calculations agree, the host driver returns at attempt zero. At that point equality with the model encoder is equivalent to equality of the six certificate frames. I checked those frames separately in Python.

The withdrawal theorem with only the sixteen library contracts and recorded oracle answers remains open. In particular, I have yet to derive the execution that reaches the prefix and the arithmetic of the padded verifier. The [Compose proposition](compose/Prover.lean) already holds because its fields describe conditional refinements. To establish non-vacuity I also need an execution satisfying the premises of its withdrawal field.

## A common oracle

I used one function from byte strings to blocks of 32 bytes for both [hash interfaces](prover9/Contracts9.lean). For a sequence of slices the argument is their concatenation in order. The other fourteen library contracts are unchanged. I rechecked the [commitment](prover9/Trees9.lean), [opening](prover9/Opening9.lean) and [attempt](prover9/Attempt9.lean) proofs with the Lean kernel after removing the requirement that the common function equal the concrete SHA-256 specification. The [transformation](prover9/Generalise9.lean) changes the hypothesis and the references to earlier declarations in the proof terms.

I proved joint consistency of the selected answers and the sixteen contracts for the pure library implementation. In [the initial recording](prover9/recording.py) there are 14,006 calls on 14,004 distinct inputs. I represented the five counter ranges by their prefixes and little-endian counters. I then included all 190 transcript queries and 1,073 Merkle queries selected for the withdrawal. Of these 1,263 additional inputs, 1,115 occur in the [encoder log](prover8/log.py). I checked the separation of the input sets in Python and the answers of a [single function](prover9/oracle.py) on all the listed inputs in Lean.

The resulting 15,267 inputs cover only part of the 18,937,114 calls in the [expanded recording](PROVER8.md). The function used for the consistency proof has arbitrary values elsewhere. In particular, the proof of consistency gives no justification for using its other replies to construct the interior of a commitment tree. The [general result](prover9/End9.lean) allows any extension satisfying the initial answers. The [concrete instance](prover9/Special9.lean) retains the execution premises. I did not evaluate SHA-256 compression in Lean.

## From the draws to the terminal value

From the initial answers I derived the 21,345 mask reads, 8,246 noise draws and three columns of 1,024 draws. Given the counts of 3,773 free cells and 810 inactive rows in the legacy layout, I proved execution through the [first commitment](prover9/Prefix9.lean). I also proved that the coefficient permutation of the D column persists at the [sumcheck input](prover9/Sum9.lean).

For the terminal calculation I checked [validation](prover9/Validate9.lean) and the [correspondence of the public fields](prover9/Match9.lean), including both frontiers. I applied the verifier's [arithmetic proofs](prover9/lanes.py) to the prover translation. I derived the selectors, seven Poseidon coefficients, 24 payment coefficients and two copy residuals, together with both helper values and the activity selector. Combining this [prefix](prover9/front.py) with the [Horner loops](prover8/Terminal8.lean) establishes the terminal specification for every canonical input to the recorded statement. No hypothesis about the lanes remains.

## Replay and the encoder

I proved that reaching the replay checkpoint entails [reaching sumcheck](prover9/Reached9.lean). I followed the shared calls in [the helper and opening routines](prover9/Bridge9.lean) through [path assembly](prover9/Paths9.lean). If the certificate routine succeeds on the projected buffer, the actual attempt returns the same proof with its ranks.

The [padded verifier input](prover9/Replay9.lean) consists of the first 64,472 bytes followed by 900 zero bytes. I derived the three slice reads and the powers of the residual challenge, given its canonical representation. With the recorded query order, the hint routine returns the recorded 420 bytes. I proved that the [64 canonical decic coefficients](prover9/final_words.py) occupy bytes 10,392 to 12,951 inclusive. Substituting them in the [certificate calculation](prover9/Certificate9.lean) gives the six frames between the prefix and the hints. Cancelling the common prefix and suffix gives the equivalence in `V2.Prover9.encoder_iff`.

In a separate [Python calculation](prover9/audit.py) I formed the eight weights for each of 1,024 positions, folded them twice and combined them with the 21 query contributions. Starting with the two claims and the final vector, I recomputed the constant and quadratic coefficients of each round and used the recorded oracle answers to advance the transcript. I checked the seven successive inner products and the final state. All 480 bytes agreed with the withdrawal at offsets 64,472 to 64,951 inclusive.

## Remaining obligations

1. Derive the two counts from the translated schedule, free-cell enumeration and active-row enumeration.
2. Prove that the translated commitment, sumcheck, folding, rank checks and opening calls reach the replay checkpoint with the recorded prefix and query order. This requires control of the internal tree calls beyond the selected queries. For the wire layout, derive the vanishing row residuals and helper sums on the reached columns.
3. Establish canonicality and the circle parametrisation at replay. Derive the prepared state and its challenges from the padded vector, the checked geometry and its line coordinates, the projection, joint base, line sums, equality test and both relation rounds. The precise equations are in [Replay9.lean](prover9/Replay9.lean).
4. Prove the six-frame equality in Lean. For the original Compose issuance predicate, which fixes the hash function, the [issuance result](prover9/Special9.lean) also requires agreement with the specified SHA-256 function.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log arguments, the remaining PIN-5 refinements and correspondence with the compiled runtime and settlement path. The [earlier signed measurement](EXTRACT6.md) was 1,264,808 CU for verification and pool settlement in one transaction after staging, within 1,300,000 CU. I changed no on-chain code and made no new CU measurement.

## Reproduction

All 38 pin checks passed. I used Lean 4.36.0-rc2, fresh local objects on the build host and the read-only PIN-5 dependency cache. The [97 successful runs](prover9/runs.tsv) took 1,466.46 seconds in aggregate, with peak RSS of 7,202,512 KiB and zero swaps. The 45 new modules accounted for 460.28 seconds. Each invocation used one Lean worker in a separate scope with a 6 GiB high watermark, an 8 GiB limit and no swap. I stopped two exploratory attempts at automatic inversion of the sumcheck prefix after 73.16 and 59.49 seconds. With explicit counts of the successive calls I checked the replacement in 2.02 seconds at 4,861,556 KiB peak RSS.

The [402 axiom reports](prover9/axioms.tsv) include only `propext`, `Classical.choice` and `Quot.sound` for the terminal specification and joint oracle consistency. The translated execution results also depend on the external types and operations of the pinned library. The report for `V2.Prover9.recorded` lists 38 declarations in total. The sixteen contracts are hypotheses about these interfaces.

The source revision for the regenerated files is `a996df6dd5b4e8511b8195a55b68b1567b2ba080`. The current verifier source generator includes later modules, so I used the [staging script](prover9/stage.sh) with the PROVER8 source snapshot at `9ae759e374c2d74ef3da8f733ce47711305bd409` and the current Compose prover interface. I verified all 1,241 staged hashes and reproduced the 97 source hashes separately. I ran each focused target as its dependencies became available.

| Object | SHA-256 |
|---|---|
| Staged manifest | `adff5ed31d1867267059f1797f53ceec02a01ca7375a4b3aaf37f6e6f438e0ae` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |
| Six certificate frames | `8726a648b115f40723df71f3aa6d31f525e9e2b747ea822093f4f49a667b07ec` |
| Run receipts | `b9e256c7ef367d96ad7c4a8f6efdfb5f36f64b6ea08d28508f344c29bfcf183c` |
| Axiom reports | `fc585e6a5a896a59fd9826ad3e9b81c3209b04341dd631848de2c3ad8dcbca84` |

Set `VERIFIER_RAW` and `PROVER_RAW` to the PIN-5 translation directories and `FRESH` to a new absolute directory. For the [single-file checks](prover9/check.sh) set `PIN5_BASE`, `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as in the [PIN-5 setup](prover-refine5/check.sh). The staging command includes the source checks and Python comparison. Run the last command on the build host for a fresh compilation.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
V2=$PWD/docs/v2-128
bash "$V2/prover9/stage.sh" "$FRESH"
(cd "$FRESH/work" && bash "$V2/prover9/check.sh")
```
