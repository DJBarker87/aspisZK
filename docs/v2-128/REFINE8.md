# Forward refinement of the V2 payment verifier

I proved a bound on failure to extract a payment witness from an accepted proof in the shared byte-oracle experiment. Fix a public payment and let an adaptive caller make Q calls, including the verifier's calls. For each sequence of independent uniform 256-bit answers, the oracle records every call and returns the first answer whenever a key occurs again. The caller may choose each key after reading the preceding log.

Under the hypotheses below, the probability of failure is at most

    Q × factor × readLimit + (3Q² + Q) / 2²⁵⁷.

Here `readLimit = (659/1000) × 2⁻¹³³` and `factor` is the density correction for packing the field challenges. I used the [scaled model's constants](GEOMDEC.md) without a grinding term.

## Acceptance and extraction

The main theorem is [adaptive_failure_bound](refine/fwd8/Adaptive8.lean). For each log, I apply the translated function `verify_unobserved_with_slices` to a digest dictionary that returns the recorded answers. A request for an absent key cannot return successfully. The failure event requires a valid public payment and some matching typed input, optional public slices, proof bytes, digest state and envelope for which the verifier succeeds. Failure occurs if there are no claims and no tuple satisfying the inverse hints for which the model accepts the same bytes and the specified extractor returns a valid witness. The proof, slices and envelope may depend on the log. The payment is fixed before sampling.

I proved the implication for the larger event in which the verifier can reuse any recorded answer. In [interleaved_failure_bound](refine/fwd8/Interleave8.lean), the verifier's requests and replies occupy a subsequence of the Q positions, with arbitrary calls before, between or after them. A total function extending those replies may vary with the run. Each repeated request occupies another position. For example, two identical digest calls require two entries in this subsequence. Replay only needs agreement at the keys read, so caching the result preserves acceptance. The [explicit execution](refine/fwd8/TopForward8.lean) records the unflattened arguments with multiplicity. Equality of outcomes under stateless handlers alone does not determine the number of calls in a compiled execution.

The earlier [fixed-function bound](refine/fwd8/Compose8.lean) requires agreement with one host hash function chosen before sampling. To remove that restriction I [abstracted the hash externals](refine/fwd8/Oracle8.lean) in the Lean declarations needed for extraction. Lean checked the new definitions, inductives and proofs in the kernel. For each run I use the completion of the log as the total function. The explicit program agrees by definitional equality, and the translated function takes the original digest dictionary with the two digest operations supplied by the experiment. I proved that every request on a successful run has a recorded answer, so the completion at absent keys is immaterial.

## Geometry and order

The [scaled layout](refine/fwd8/DecoderBridge.lean) multiplies each decoded C1 and C2 evaluation by `(1 + t²)⁵¹²` at the queried fibre and lane. The inverse map of `v2Geometry` cancels that factor before the circle fold. I used `v2Codes`, the concrete path identities and the explicit challenge decoders. From [successful parsing](refine/fwd8/StrictFormat.lean) I proved strict decoding of all three leaves at each of the 21 openings and agreement of the decoded values with the scaled layout. Folded leaves need no scaling.

The verifier keeps the first 21 distinct fibres in scan order. Forgetting the order gives exactly the set in the original sampling test. For the residual polynomial the verifier weights entry i by ρⁱ. I [registered the ordered coefficients](refine/fwd8/OrderedScaled.lean) from the query draw before ρ is sampled, then used the same degree bound of 20 and the same byte-oracle reduction. The acceptance predicate is the scan-ordered version of `scaledOnlineAccepted`. I did not assume permutation invariance of the residual evaluation.

On a [clean lift](refine/fwd8/TraceFromClean.lean) of the adaptive log I derived the ordering and leaf collision conditions and [transported the reader](refine/fwd8/SupertraceLift.lean) to the recorded positions. The probability bound includes runs without a clean lift through [Exchange.reduction](lean436/P5/Transport.lean). Neither trace cleanliness nor agreement with an arbitrary enumeration of a set is a premise of the probability theorem.

## The withdrawal with fee 37

I specialised [withdrawal_failure_bound](refine/fwd8/Withdrawal8.lean) to the [65,372 proof bytes](refine/fwd8/SPL-withdrawal-fee37.bin) from the signed SPL fixture. Each of the last 21 rows contains five inverse hints. If the first hint a satisfies ax = 1, it determines x and hence the line node 2x² − 1. Distinct fibres have distinct line nodes. I checked the 21 products using the [verified repeated-squaring calculation](refine/fwd8/Fixture8.lean), which forces the [recorded tuple](refine/fwd8/RealOrder8.lean) beginning 108758, 1910237, 357376 on any accepting run.

The host specialisation `forward_extracts_real` assumes acceptance and matching caller inputs. I did not evaluate the opaque host hash in Lean or construct the full typed caller from the signed transaction. The [existing signed measurement](extract/matrix.json) for these bytes was 1,265,449 CU for verification and settlement in one transaction after staging. I reused the measurement.

## Hypotheses and limits

* The two probability premises are the [specialised proximity theorem](lean436/Sound/Query.lean) `BCH25_Theorem_4_6 G` and `ExactReservations`. The latter requires `try_reserve_exact` on an empty quintic vector to succeed and preserve the empty contents at capacities 64 and 60. The forward implication needs no success premise at 120.
* The general forward lemma names `StdBoundary`. With the nine definitions from [library4.py](refine/library4.py) I discharged vector slice contents, the three five-word widening maps, the six-element factor map and the split of 90 quintics into three rows of 30. The [library proofs](refine/StdSemantics.lean) also cover scratch drop. Applying the results to Rust assumes that the supplied definitions model the library.
* The event requires `PublicMatch` for the 2,037 public bytes, `StatementMatch` for the typed fields and successful [Payment.validate](lean436/P7/Validation.lean). The verifier entry does not establish those caller checks. Deterministic extraction also requires an accepting execution and a log outside the bounded uncovered event. The fixed host version requires `SHA H` for concatenated hash arguments and a matching log. The interleaved version places the subsequence condition inside the event.
* The experiment idealises SHA-256. Applying it to a deployment requires a justification of that model and of the shared call budget, including preprocessing, retries and verifier work. The theorem gives no running-time bound for extraction or simultaneous guarantee across adaptively chosen payments. The remaining implementation obligations include translation and SBF correspondence, the hash syscall, the adapter and pool state transitions, and worst-case cost for the whole transaction. Reverse completeness and prover privacy require separate arguments.

Target not yet established. The quadratic term alone reaches one half below 2¹²⁸ calls. The campaign bound therefore cannot establish more than 128 bits of classical security without grinding. The one-transaction budget remains 1,300,000 CU after staging.

## Evidence

I checked V2-PIN-1 and used Lean 4.36.0-rc2 on BUILD_HOST. The [run table](refine/fwd8/runs.tsv) records the matching source revisions, exit codes, wall times, peak RSS and swaps. Eight inherited results totalled 76.65 seconds. The six new or revised targets took 71.59 seconds in their final successful runs. Peak RSS was 5,985,580 KiB with zero swaps. The 30 linter warnings were in three inherited files. I checked the cached nine-definition objects against the independent build, verified the 376 cached source receipts and matched all 48 observation bodies with 44 digest expressions.

I stopped six early fixture checks during reduction of a projected coordinate, the largest at 7,168,376 KiB after 21.13 seconds (exit 143, zero swaps). Keeping the projection explicit and proving the repeated-squaring identity separately reduced the final fixture check to 2.00 seconds. I kept the original limits.

The [93 axiom reports](refine/fwd8/axioms.tsv) list the standard Lean axioms and, where applicable, the host hash type, `hashv`, hash byte conversion, reservation error type and reservation operation. The parameterised extraction theorem depends only on the standard axioms and the two allocation declarations. The original explicit program and dispatch definitions still reference the host declarations. The adaptive bound requires no fixed interpretation of the host hash across random tapes.

| Input | SHA-256 |
| --- | --- |
| Rewritten verifier ELF | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` |
| Strict Funs.lean | `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` |
| Nine-definition FunsExternal.lean | `85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633` |
| SPL withdrawal proof | `9de68aead78387d9b37ec697763b181c0c0b497f8272598db0fcaf82776ae49e` |

From the repository root run `bash docs/v2-128/pin_check.sh .` and `python3 -B docs/v2-128/refine/fwd8/check_receipts.py`. For focused compilation, use an isolated copy of the pinned nine-definition workspace with the existing model and refinement dependencies. Copy the Lean files and binary together to `src/fwd8`. With the pinned Lean and Aeneas environment variables set, run [check.sh](lean436/check.sh) from that workspace on the following targets in order. The script runs each file with `lake env lean -j1 -M7000 -DElab.async=false` in a separate scope with 6 GiB high, 8 GiB maximum and zero swap. Invalidate dependent cached results after an import or fixture change.

```text
fwd8/OrderedScaled fwd8/StrictFormat fwd8/DecoderBridge fwd8/TraceFromClean
fwd8/ScaledLineRefine fwd8/SupertraceLift fwd8/TopForward8 fwd8/Compose8
fwd8/Oracle8 fwd8/Adaptive8 fwd8/Interleave8 fwd8/RealOrder8
fwd8/Fixture8 fwd8/Withdrawal8
```
