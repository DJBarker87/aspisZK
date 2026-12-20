# From model acceptance to successful verification

I proved a conditional converse for the translated V2-PIN-1 verifier. In [TopReverse.lean](refine/rev/TopReverse.lean), `verifier_ok_of_wire` gives `Result.ok (.Ok ())` on the supplied proof bytes whenever the ordered model accepts them and the caller, history and library conditions below hold. The history may also contain other users' requests.

For the verifier's own history, `emitted_ok_v2` also gives an execution whose hash inputs, in order, are exactly those in the history. I use the same [request sequence](refine/OrderedReader.lean) as in the [forward theorem](refine/TopForward.lean). I obtain the sequence from the instrumented computation with oracle $H$ independently of its verdict. The model stores pairs of request and response in reverse chronological order. A general lookup history can contain extra pairs, so I make the equality of sequences only for this specialisation.

## Which model accepts the bytes

I used the alternative of defining a computable order and transporting the soundness bound. The predicate `WireAcceptance` uses the existing geometry, layout, coin packing and proof parser. It refines [the original acceptance predicate](lean436/P10/Sequential.lean) in the following respects. I have no implication from the unmodified predicate alone.

The original enumeration depends only on a set. Exchanging the first two indices preserves the set and changes the sequence. This observation alone does not tell us which sequences arise on accepted runs. In [the ordered model](refine/rev/QueryOrderModel.lean) I take the first 21 distinct low 21-bit indices in transcript order from at most 64 words. I use this order for the coefficients of the residual, the right claim and the final query weights. In [ScanExecutable.lean](refine/rev/ScanExecutable.lean) I proved that every successful set of coin reads gives exactly this executable list. The default enumeration in the total definition is unreachable in this case.

For a circle point $c$ with stereographic parameter $t(c)$, the inverse in [the concrete geometry](lean436/Geom/Codes.lean) divides by $d(c)=(1+t(c)^2)^{512}$. I proved that the factor is nonzero and differs from one. After decoding the leaves with the original layout, I multiply the base columns, mask and two helpers by $d(c)$. The division then cancels and gives the verifier's raw four-point transform. I use the same convention for extraction. The authenticated bytes remain unchanged.

The [original opening condition](lean436/P10/Wire.lean) permits a permutation of the slots. I require opening $k$ at offset $12952+928k$ and its five inverse hints at $64952+20k$ to correspond to query $k$ in scan order. I also require the first acceptable out-of-domain draw in each stream and the precise query stopping block. The verifier tests for a full set before each word. For a nonfinal block numbered $j$ from zero, the relevant prefix therefore has $8j+7$ words. Reaching 21 indices on the eighth word requires entry into the next block if one remains. I give these conditions in [RevFormat.lean](refine/rev/RevFormat.lean).

In [SoundTransport.lean](refine/rev/SoundTransport.lean) I registered the residual and final tests in scan order and proved extraction for the scaled table. For an extraction failure with the extra slot and stopping conditions, the same witnesses still give a failure after dropping those conditions. I proved the resulting bound for the precise reverse predicate in [WireBound.lean](refine/rev/WireBound.lean). Given `BCH25_Theorem_4_6 G`, for a validated public payment and an adaptive byte-oracle user with $Q$ requests, the probability of acceptance without a valid extracted witness is at most

$$Q\,(\mathrm{factor}\cdot\mathrm{readLimit})+J(Q).$$

For the larger event I obtained upper bounds strictly below $2^{-37}$ at $Q=2^{96}$ and $2/5$ at $Q=2^{127}$. The external mathematical assumption enters the probability calculation only.

## Conditions on the reverse implication

I use the following hypotheses in addition to acceptance. The proof of successful verification does not require a prior successful verifier call or injectivity of the leaf hash.

* The caller supplies the [same public bytes](refine/rev/RevFormat.lean) as the model. With supplied slices I require their lengths and the equality of the assembled bytes. Otherwise I require success of the public encoder and equality to its output. The payment validator, the pool and deployment-domain getters and the transition validator must succeed. I require [canonical agreement](refine/SelectorsRefine.lean) of the payment variant, asset, fee, applicable amount or recipient, anchor, nullifier, change, append index, candidate root and both frontiers.
* The [hash interface](refine/Hash.lean) must return $H$ on the concatenated input slices. Each recorded reply must equal the corresponding value of $H$. The history has length $Q$, with a first occurrence for each successful lookup. Each state-producing input must be distinct in output from other eligible inputs, and the first production of a state must precede its first consumption. Distinct requests must never compete for the same coin reservation. For the verifier's own history I derive reply agreement, length and first occurrences from its construction and require the remaining [trace conditions](refine/OrderedReader.lean).
* The [recorded transcript](lean436/P10/Clock.lean) must have a linked, time-ordered producer list of length at most 246 with all required labels present. All model coin reads must succeed. Acceptance includes parsing against the public bytes, the two decoded claim equalities, three authenticated trees with padding, the ordered slots and stops, the semantic sumcheck, distinct outside points, both folds, the residual and the final sumcheck.
* I require the library behaviour for dropping the scratch vector of five-word arrays, borrowing the contents of a quintic vector, splitting 90 quintics into three rows of 30, mapping the three widening closures and mapping the six factors $2x-1$. These are `DropScratchRawOk`, `SliceContents`, `SliceAsChunks`, `ArrayMapWiden` and `ArrayMapFactor`.
* Under `VerifierAllocations` I require each [fallible reservation](refine/Allocation.lean) on an empty quintic vector to succeed and preserve its contents. The translation omits capacity. These hypotheses give no heap bound for other allocations, including public encoding, scratch space and geometry.

| Allocation | Quintics | Payload bytes | Pinned Funs.lean lines |
| --- | ---: | ---: | --- |
| Semantic answers | 120 | 2,400 | 38500, 38597, 38797 |
| Equality table | 64 | 1,280 | 25758–25760 |
| Point weights | 60 | 1,200 | 27570–27572 |

I derived successful [preparation](refine/rev/RevPrep.lean) from parsing, the exact stops and the [semantic endpoint](refine/rev/RevSemantic.lean). I then recovered the [fold and query values](refine/rev/RevRelations.lean) and used the restored coefficients in the [final sumcheck](refine/rev/RevFinal.lean). For the [Merkle calculation](refine/rev/RevMerkle.lean) I proved ordering after the last insertion pass, tracked repeated folded indices and accounted for exactly the missing siblings at each level before checking the roots and unused bytes.

## A real withdrawal

The archived native withdrawal passes [a constant lane of 2](v2_record_fixture.rs#L743) to the trace constructor. The first nullifier word gives lane 0 under [the public encoding](lean436/P10/Public.lean). I therefore supplied 0 as the lane argument at entry to the trace constructor in the cached release executable, using a debugger before proof generation. I left the Rust, binary on disk, proof generation algorithm and verifier unchanged. I captured the proof on entry to verification and the concatenated public inputs of each counted hash call. This is a new native fixture, separate from the signed measurement in [V2-PIN.md](V2-PIN.md).

I measured successful verification with and without supplied slices for a withdrawal of 700 with fee 37. The native run rejected 672 of 672 mutations. I recorded 190 transcript requests, 63 leaf requests and 1,001 parent requests, totalling 107,775 input bytes. The counts of supplied siblings were 327, 327 and 287. The [public fixture](refine/rev/withdrawal.bin) contains 2,037 public bytes, 80 claim bytes and 65,372 proof bytes in that order.

Run `python3 -B docs/v2-128/refine/rev/check_fixture.py` from the repository root with Python 3.10 or later. I reconstructed the SHA-256 requests from the public data and compared the digest of the ordered sequence with the [native measurement](refine/rev/fixture.receipt). For this digest I encoded each input as lower-case hexadecimal followed by one line feed. I checked 86 state producers, 104 distinct coin reservations, the retry and scan counts, the payment and tree transition, all three Merkle paths for each query, all 33 semantic lanes, both folds, the residual, both claims and the final product.

In [FixtureScan.lean](refine/rev/FixtureScan.lean) I proved the ordered list and the 21-element sample directly from the recorded digests at zero-based request indices 160, 162 and 164. The Python replay checks those constants against the reconstructed SHA-256 outputs. The full non-vacuity evidence is executable. A closed Lean instance for the whole payment remains open. It would require connecting the concrete bytes and all 1,254 requests to the model predicates and supplying the external hash, allocation and library specifications. Successful native execution alone cannot establish those universal specifications.

## Scope and provenance

Target not yet established. Overall classical security above 128 bits without grinding still requires justification of the external list bound, the shared-oracle and SHA-256 binding budget, the Poseidon2 and authenticated-history assumptions, and correspondence through compiled execution and pool settlement. The [pinned measurements](V2-PIN.md) cover verification and settlement in one transaction after staging, with a signed matrix peak of 1,265,449 CU and a separate worst-case test peak of 1,274,010 CU against the 1,300,000 CU budget. I made no new CU measurement.

I used branch `v2-128-reverse` at `3301159c780` for the source and receipts. Each Lean receipt in [refine/rev](refine/rev) records the target, exit status, elapsed seconds, peak RSS in KiB, swaps, source SHA-256 and axiom report. I compiled one file per capped scope with Lean 4.36.0-rc2 and `lake env lean -j1 -M7000 -DElab.async=false` against the pinned caches. All 16 files passed, with zero swaps and a maximum of 5,233,752 KiB. In the [reverse theorem audit](refine/rev/TopReverse.receipt) I found the three standard axioms and nine external declarations for hashing, allocation and library operations. The [bound](refine/rev/WireBound.receipt) and [query evaluation](refine/rev/ScanExecutable.receipt) use only the three standard axioms.

| Artefact | SHA-256 |
| --- | --- |
| V2-PIN-1 verifier ELF | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` |
| Translated verifier | `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` |
| Withdrawal proof | `f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923` |
| Ordered requests | `b780a12c8619b831d1823ab155645c0e69052359821d4914116a9d6ab98fd314` |
