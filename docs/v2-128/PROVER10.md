# The first opening of the PIN-5 withdrawal

I proved in Lean that the oracle in [PROVER9](PROVER9.md) cannot produce the recorded withdrawal under the proved wire layout. Every possible first query gives 32 zero bytes for the first salt. The recorded proof has a nonzero byte at offset 13,624. Independently, the sixteen library contracts leave the prover's sort of 16-bit row numbers unspecified. I found a single input on which the sort can diverge without violating any contract.

## The row numbers

The prover enumerates the two endpoints of each link in the legacy copy schedule. In the [PIN-5 translation](V2-PIN-5.md), `AspisV2Prover/Funs.lean` lines 7,980 to 8,003, the prover sorts the resulting slice of 16-bit row numbers and removes duplicates. At lines 8,035 to 8,123 the prover marks the corresponding entries of a Boolean array. The mask builder reads the array at line 8,167. The [library contracts](prover7/Contracts7.lean#L31) specify sorting and deduplication at [32 bits](prover7/Contracts7.lean#L184).

I inverted the [translated enumeration](prover10/Boundary10.lean), the [mask builder](prover10/Layout10.lean) and the [Compose issuance predicate](prover10/Necessary10.lean). Every issued proof requires the sort to return successfully on the slice obtained from the schedule. This gives a necessary fact even before counting the inactive rows. If the enumeration reaches the sort, the input slice is unique because the schedule and the endpoint loop are functions.

In [the single-input construction](prover10/Single10.lean) I changed the interpretation of the external sort to diverge only on that slice at 16 bits. At every other input I retained the original operation. All sixteen contracts still hold, while the enumeration cannot succeed. I also constructed a [library instance](prover10/Boundary10.lean) with all sixteen contracts for an arbitrary oracle and no successful enumeration. This is a counterexample to the sufficiency of the specifications. I made no change to Rust.

For the exact condition on the two calls, let `rows` be the returned endpoint vector. The sort must return a slice `ys` on `rows.slice`, and deduplication must return a vector `zs` on the vector reconstructed from `ys`. Marking the rows in `zs` must succeed and leave 810 inactive rows. I proved the equivalence with the second layout condition, including the schedule and endpoint calls. General specifications of sorting and deduplication on all 16-bit inputs would be stronger than necessary.

## Which hash inputs occur

I expanded the [withdrawal recording](extract6/withdrawal.roq) with the [existing codec](extract6/codec.rs). I recomputed SHA-256 for each callback, sorted the offsets by the complete input bytes, compared repeated answers and matched every selected input and reply. I measured the following counts in [optimised Rust](prover10/compare.rs). Each callback hashes a whole message. SHA-256 compression blocks within a message contribute no additional calls.

| Input | Calls | Distinct inputs | Selected inputs |
|---|---:|---:|---:|
| Seeds, draws and transcript | 14,365 | 14,194 | 14,194 |
| Leaf salts | 6,307,647 | 6,291,456 | 0 |
| Leaves | 6,307,584 | 6,291,456 | 63 |
| Parents | 6,307,518 | 6,291,453 | 1,010 |
| Total | 18,937,114 | 18,888,559 | 15,267 |

There are 48,555 repeat calls and 18,873,292 omitted inputs. Each of the three trees has 2²¹ salts, 2²¹ leaves and 2²¹ − 1 parents. For fixed payloads I proved [in Lean](prover10/Locality10.lean) that agreement on the salt, leaf and parent keys of the first run is equivalent to equality of every salt and node in the two runs. For a parent I use the two child digests computed in the first run. The equivalence concerns the entire tree calculation. Equality of a root alone would impose a weaker condition.

## The byte that differs

I derived the [C1 salt keys](prover10/Salt10.lean) from the recorded seed. Each consists of the same 32 bytes followed by the little-endian index. I proved injectivity on the 2²¹ indices. The first byte is 182, so the [original lookup](prover9/oracle.py) routes every key to the initial table. None matches a stream or a fixed input and the default reply is zero.

The [first opening](prover10/Window10.lean) starts at byte 12,952. The two leaf payloads occupy 512 and 160 bytes, so the first salt starts at 12,952 + 512 + 160 = 13,624. The query index is 929,484. A single 36-byte input fits in one padded SHA-256 block. I checked that block in Lean and obtained `cc23e3a2275ae9da276e894ccc43b92095cd6d190e1f5b4b0da64b161b899a1f`, the [recorded bytes](prover10/Conflict10.lean). One query suffices to disprove agreement.

I proved that no proof satisfying the wire layout under the original lookup has the recorded 64,472-byte prefix, for any query order or suffix. Combining this result with the [translated execution theorems](prover10/Reached10.lean) gives a contradiction from the PROVER9 execution, layout counts, replay arithmetic, canonicality, row and helper premises together. The six-frame equality is unnecessary for this contradiction.

## Agreement with SHA-256 and Compose

I defined an [exact-key extension](prover10/Extension10.lean) which returns recorded answers on a specified domain and the mathematical SHA-256 value elsewhere. For the 15,267 selected inputs I proved preservation of the initial answers and the verifier events. I proved [separately](prover10/SaltRepair10.lean) that every C1 salt falls outside the selection, so the translated salt routine now returns SHA-256 and the first salt agrees with the proof. Computing omitted digests from the hash specification avoids assigning arbitrary replies to the interior nodes.

The bridge `V2.Prover10.recorded_bridge` accepts any domain containing the initial queries. Agreement with SHA-256 on the domain is necessary and sufficient for the extension to equal SHA-256. Given the sixteen real library contracts and the remaining run premises at the extension, I derived Compose refinement, issuance, encoder equality and driver success at attempt zero. The original [conditional Compose refinement](compose/Prover.lean) already holds. Proving issuance requires an actual run. The bridge concerns a run at the extension. It does not transfer a run that used arbitrary replies off the domain.

I also proved a [second bridge](prover10/Bridge10.lean) with the translated prefix and padded arithmetic at the pinned host. For this version only the [14,004 initial inputs](prover10/Queries10.lean) and 18 certificate inputs need recorded answers. The remaining calls belong to the host execution premises.

For the certificate, the prover absorbs two claims, draws the batching challenge and advances the transcript state. After each of the first five messages the prover again absorbs, draws and advances. The last message is already determined before the last three calls. I verified all [18 replies](prover10/frames.py) in Lean against the selected oracle. With the recorded incoming state and claim bytes, I proved that equality of the six frames is [equivalent](prover10/Six10.lean) to six arithmetic checks with fixed challenges. In each round the constant coefficient is the inner product of the even entries of the two vectors. The quadratic coefficient is the inner product of the two vectors of odd minus even differences. The [Python calculation](prover9/audit.py) reproduced all 480 bytes.

## What remains

The first missing library fact is termination with a successful answer on the unique 16-bit sort input. Deduplication and the marked rows must also satisfy the condition above. I have yet to derive the schedule, the 3,773 free cells and the 810 inactive rows from the translated enumerations. For the corrected oracle the remaining work includes proving the selected SHA-256 equations, execution through the commitments, sumcheck, ranks and openings, vanishing rows and helper sums, padded verifier arithmetic, the incoming state and claims, and the six coefficient pairs in Lean. The measured input census is separate from a proof that the translated attempt executes that exact callback stream.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log arguments, PIN-5 refinement and correspondence with the compiled verification and settlement path. The [prior signed withdrawal](EXTRACT6.md) used 1,264,808 CU for verification and pool settlement in one transaction after staging, within 1,300,000 CU. I made no new CU measurement.

## Reproduction

I used branch `v2-128-prover10` at source revision `2d0ccfff988`, Lean 4.36.0-rc2 and the PIN-5 prover translation `6dd16b61`. All 38 pin checks passed. I regenerated the frozen PROVER9 sources and checked all 1,241 staged hashes. I compiled the [116 focused targets](prover10/runs.tsv) in fresh object directories with the PIN-5 cache on the import path. Each scope had a 6 GiB high watermark, an 8 GiB limit and zero swap allowance. All targets exited with status zero and zero swaps. The sum of wall times was 1,670.85 seconds and peak process RSS was 7,194,912 KiB. The 18 new targets took 64.86 seconds in aggregate. I stopped two exploratory elaborations and checked replacements with locally irreducible definitions for the attempt and a symbolic step for the certificate recurrence.

I checked the 402 previous axiom reports and [57 further reports](prover10/axioms.tsv). The wire contradiction, certificate equivalence and salt repair use only `propext`, `Classical.choice` and `Quot.sound`. For the translated contradiction and Compose bridges Lean reported 38 declarations including the pinned external types and operations. The [stream comparison](prover10/coverage.txt) took 23.29 seconds with 3,302,620 KiB peak RSS and zero swaps.

| Artefact | SHA-256 |
|---|---|
| Withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |
| Expanded recording | `3390ca106a6b09b688bada10864bde38229022af9ce34c84092823c3f9922283` |
| Six frames | `8726a648b115f40723df71f3aa6d31f525e9e2b747ea822093f4f49a667b07ec` |
| Run receipts | `73ac7c395e37e92fc60610482a3e9a7ab4ee02dc33fc2b6dca4e90a2a41e9c33` |
| Axiom reports | `c9ca7e208724704cc901fac2ee63d229cf7460c5a1451fdc4b2dfec5fa9f8906` |

Set the PIN-5 source and cache variables as in [PROVER9](PROVER9.md#reproduction). Use fresh absolute directories for `FRESH` and `AUDIT`. The Rust check needs Rust 1.94.1 on the path and `RELEASE_DEPS` pointing to cached release dependencies with sha2 0.10.9. Run the compilation and comparison on the build host.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
P=$PWD/docs/v2-128/prover10
bash "$P/stage.sh" "$FRESH"
(cd "$FRESH/work" && bash "$P/check.sh")
mkdir "$AUDIT"
python3 -B "$P/coverage.py" "$AUDIT"
python3 -B "$P/coverage.py" "$AUDIT" --check
cp "$P/inputs.sha256" "$AUDIT/"
(cd "$AUDIT" && bash "$P/coverage.sh")
```
