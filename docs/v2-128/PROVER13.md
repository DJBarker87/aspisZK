# Issuing the linked PIN-5 withdrawal

I ran the PIN-5 Rust prover on the statement and recovered trace from [PROVER7](PROVER7.md), with the 32 seed bytes all equal to 1. On attempt zero the prover produced the recorded 65,372 bytes. I compared the values at the four remaining execution steps with the constants in [PROVER12](PROVER12.md). In Lean I proved 25 of the 13,977 interior digest equations. I did not derive issuance from the eighteen library contracts alone.

## What I proved in Lean

The trace noise counters run from 0 to 8,245. The two endpoint hashes were already known. For counters 1 through 25 I proved equality between the mathematical SHA-256 function on the encoded key and the corresponding entry in the original reply table. I also proved that the entire interior condition for this stream is equivalent to checking counters 26 through 8,244. The other four streams are unchanged, leaving 13,952 interior equations.

I split each padded message into two blocks of 64 bytes. For each block I used the same [compression lemma](prover13/Compression13.lean) to compare eight output words in the kernel. I then combined the two equalities, verified the padding and output bytes, and identified the reply in the table. The [pilot generator](prover13/pilot.py) and [table comparison](prover13/connect.py) generate separate modules so that matching the table requires no further compression. Lean reported only propositional extensionality, classical choice and quotient soundness across the [29 new axiom reports](prover13/axioms13.tsv).

## How much computation remains

I measured 42.39 seconds for 50 blocks, including module loading, or 0.8478 seconds per block. I counted distinct prefixes of padded messages ending at block boundaries. Identical prefixes give the same chaining state, so I counted the first 64 bytes of the 79-byte legacy messages once. The 69-byte noise keys have a 61-byte fixed prefix, so the first block already contains the low three counter bytes. The last block is constant across these counters, but the incoming states depend on the counter.

| Stream | Interior replies | Blocks before sharing | Blocks after sharing |
|---|---:|---:|---:|
| Legacy mask | 2,667 | 5,334 | 2,668 |
| Trace noise | 8,244 | 16,488 | 16,488 |
| Mask column | 1,022 | 1,022 | 1,022 |
| First helper | 1,022 | 1,022 | 1,022 |
| Second helper | 1,022 | 1,022 | 1,022 |
| Total | 13,977 | 24,888 | 22,222 |

I applied the four-hour stop rule to aggregate Lean time and stopped after the pilot. At the measured rate I estimate 5.23 hours in total and 5.22 hours for the remaining 22,172 blocks. With three workers and perfect scaling the corresponding estimates are 1.74 hours each in elapsed time. I did not measure parallel throughput. The [calculation](prover13/cost.py) excludes the final table comparisons and aggregation.

The three commitments require a separate calculation. In the [recorded execution](PROVER10.md#which-hash-inputs-occur) the prover hashed 18,873,292 distinct tree inputs outside the selected log. Checking the counter streams alone gives no numerical value for the roots. For example, each of the three trees has 2²¹ salt inputs of 36 bytes. Evaluating only those salts individually would already require 6,291,456 compressions. This count describes direct evaluation, without ruling out a different method for proving the root equalities.

## What I measured in Rust

The [driver](prover13/driver.rs) reconstructs all 27 columns of 1,024 field elements from the staged Lean constants. I compared the public encoding with the recorded 2,037 bytes before invoking the prover. During proof generation I checked the ten sumcheck points, three circle points, two folding challenges, both scalar challenges, all 21 query indices in order and the 32-byte transcript state. The joint ranks were 319, 320, 510 and 510. All 27 trace ranks were 119. These are the return values for this attempt.

After building the commitments and appending the openings and authentication paths, the prover had exactly the recorded 64,472-byte prefix. The prover padded the prefix with 900 zeros and ran verifier preparation. I compared the prepared fields with the same recorded values and checked the 40-byte initial claim. I then compared all four joint coefficients and both five-entry line arrays, including the fifth entry used for the equality check. The [observed results](prover13/withdrawal.txt) and [comparison values](prover13/expected.txt) refer to the instrumented host prover. I changed no on-chain code.

The first build failed because I placed the challenge assertions after the variables went out of scope and omitted the host feature for the retry error. I moved the assertions before the path call and enabled the pinned host features. The [release build](prover13/native.tsv) took 35.37 seconds and the withdrawal took 4.79 seconds, with peak RSS of 561,620 and 41,868 KiB respectively. Both exited successfully with zero swaps.

## What remains

In [Withdrawal12.lean](prover12/Withdrawal12.lean) the existing refinement covers executions satisfying its conditions. To obtain issuance and refinement together from the eighteen contracts, we still need Lean proofs of the remaining counter equations, the translated replay call with the exact prefix and fields, preparation with the initial claim, and the joint and line coefficient equalities. I retained the original conditional theorem. The Rust comparisons supply test values for these obligations.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log campaign arguments, the remaining PIN-5 refinements and correspondence with the compiled runtime and settlement path. The [prior signed withdrawal](EXTRACT6.md) used 1,264,808 CU for verification and pool settlement in one transaction after staging, within the 1,300,000 CU budget. I made no new CU measurement.

## Sources and reproduction

I used revision `cc1ea3302ed306beb2bff2b1c228c92080c85587` for the proof and host comparison. All 38 V2-PIN-5 checks passed. I staged 1,241 sources using the frozen PROVER12 procedure, checked the 243 prior target hashes, and verified both translation hashes in the read-only cache. I compiled only the [13 focused targets](prover13/runs.tsv) in a fresh object directory with Lean 4.36.0-rc2. All exited successfully with zero swaps. Their wall times sum to 212.32 seconds and peak process RSS was 5,673,896 KiB. I used separate scopes with 6 GiB high watermarks, 8 GiB limits and zero swap allowance.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Prefix | `e5bca544354568840f3a7b3f792c3ae8f6a4c0f41e6fb85b176059c7c018d695` |
| Padded buffer | `d00713592c836714a6bb5ecef7a422336678ee1bb7cb2f3c258140737aa32f16` |
| Linked withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |
| Lean receipts | `d5b801618fa4425af2377bc583571c91476eec25ef65eb3bf19e84caaea59f72` |
| Axiom reports | `768825a8858bb2076a84c62ec49794ce206815f5af96dc119adb636f3dbf046f` |

Set the translation and cache variables as in [PROVER9](PROVER9.md#reproduction). Use fresh absolute destinations for `FRESH` and `NATIVE` on BUILD_HOST with the cached release dependencies available in `NATIVE/target` for the build. The preparation script creates `NATIVE` so copy the cache after preparing the tree.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
V=$PWD/docs/v2-128
P=$V/prover13
bash "$V/prover12/stage.sh" "$FRESH"
(cd "$FRESH/work" && bash "$P/check.sh")
bash "$V/pin5/prepare_v2_pin5_prover.sh" "$NATIVE"
cd "$NATIVE"
python3 -B "$P/compare.py" source "$FRESH/work/src" "$V/b3replay/chain-fixtures" > expected.txt
cmp expected.txt "$P/expected.txt"
bash "$P/native.sh"
cmp withdrawal.txt "$P/withdrawal.txt"
```
