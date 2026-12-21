# Work and binding in the Faerie Gold campaign

For [V2-PIN-3](V2-PIN-3.md) I proved a bound on the probability of failing to recover a valid witness for any accepted submission in an adaptive campaign. At 2<sup>20</sup> honest requests, 2<sup>20</sup> submissions and 2<sup>96</sup> units of work, the bound is about 2<sup>−37.601650</sup>. Dividing by the work budget gives 133.601650 work-normalised bits for recovery. Including redirects and duplicate notes gives 125.410094 bits under the three linear Poseidon2 hypotheses and the illustrative reduction budgets below.

## Counting the calls

I charge one unit for each SHA-256 compression and each width-24 Poseidon2 permutation. For a complete SHA-256 request of b bytes, padding takes one byte, enough zeroes to align the length field and eight bytes for the length. The charge is therefore 1 + floor((b + 8)/64). A direct compression costs one unit. I count each block once. The random oracle answers complete byte strings with 256-bit digests. Charging by block gives no access to the internal state of the oracle.

The budget Q includes preprocessing, the attacker's own calls, every verifier prefix induced by a submission, and pool calls during verification and settlement in the same transaction. Rejected submissions, retries and repeated requests all count. An attacker can choose the next request after seeing the previous replies and honest payment results. I give no credit for grinding. Honest prover requests have a separate count n.

In [the accounting definition](model4/Accounting.lean) I project a distribution of instrumented runs onto the running campaign. On every supported path the SHA-256 entries must reproduce the entire sequence of client inputs and replies, including repeats, and the sum of charges must be at most Q. I proved by induction on the client that the recorded sequence has exactly r entries, where r is the query index of the original model. Each entry costs at least one unit, so r ≤ Q. The proof applies to any number k of submissions. The [1,369 requests](PREFIX.md) per verifier invocation give a reservation of 1,369k request slots if the prefix limit holds. The reservation enters neither the denominator nor a second query allowance. An early exit may cost much less.

**Measured inputs.** In the [recorded withdrawal](model4/queries.bin) the verifier requested 190 transcript hashes on 22,098 bytes and 1,097 tree hashes on 87,858 bytes. Applying the padding rule separately gives 438 + 2,425 = 2,863 compressions for 1,287 requests. The first 2,142-byte input alone costs 34. The recording covers the verifier only.

## Recovery and SHA-256 binding

In the [adaptive oracle experiment](model4/Birthday.lean), condition on a collision-free history of i calls. A repeat returns the cached digest. On a new input the next uniform digest matches an earlier answer with probability at most i / 2<sup>256</sup>. Summing over i gives the birthday term below. I proved the estimate for arbitrary adaptive byte queries and applied the result to the pure oracle trace of the PIN-3 simulator, including the Merkle requests for honest payments.

For the [batch recovery bound](model4/SoundWork.lean) let M = 2<sup>256</sup> and s = Q + 1124n. The simulator allows 1,124 tree requests per honest payment. I proved equality with the existing campaign error at r and monotonicity from r to Q. With probability at least 1 − min(1, A), every accepted replay has an honest witness and a common simulator tape permits recovery of all fresh accepted batches of size at most k.

    A(n,Q) = D(n,Q) + 1369 n s / M + s ρ + C(s,2) / M + s(s+1) / M

The coupling term covers the simulator's tree and transcript programming. At call i there are also at most 2(i+1) digest fields in the current and earlier inputs, including parent references and transcript predecessors. The last term charges guesses of these fields. Together with the birthday term it equals [J(s)](lean436/Sound/Campaign.lean). I charge J once for the shared log. Recovery already covers the whole batch, so no independence assumption or further factor k is needed.

For completeness, put p = 2<sup>31</sup> − 1, N = 2<sup>21</sup>, L = 151,520,000 and define the per-read error ρ and the PIN-3 privacy distance D by

    a = ceil(M / p^5) / M
    c = a / (1 − p a)
    ρ = max(1, (a p^5)^58, (c (p^5 − p))^3) × 659 / (1000 × 2^133)
    f = 188190/(N−20) + (15870/p)(a p^5)^10(c p^5)^3 + (8192+54176+99566)c + 2a + 3(p a)^16 + 3c + 2^(−679)
    g = sum of f^i for i = 0,…,7
    δ = 8(3/M + 29591/2^496) + 24576((M mod p^5)/M)^2
    D = n((L² + 200(1+Q+2^28 n))/M + δ) + ((n L)² + 126 n Q + 491 g n Q)/M
        + 24 n (3(N/2)Q² + (N−1)Q + N Q n L + N Q²)/M²

The two additional request allowances in [the privacy calculation](model/Hypotheses.lean#L106) are zero because Q already covers verifier and pool requests. Even at Q = 0 the honest-payment terms remain. For positive Q and a capped probability bound B, I report log₂(Q/B). Once B reaches one, the quotient gives no useful probability guarantee. I proved that A reaches at least one by Q = 2<sup>128</sup>. At that point the birthday term alone is approximately one half.

## The three Poseidon2 games

The joint event includes failure of recovery, a fresh same-nullifier redirect and failure to explain the accepted ledger with nonempty commitments and no claimed duplicate note. The [linear assumption](model4/Work.lean) bounds each of three success probabilities by R(t) = min(1, t / 2<sup>128</sup>) for a reduction using at most t primitive calls. The games concern recovery of any sampled owner key from the full public schedule, a collision of distinct nullifier inputs, and a collision between distinct valid Faerie Gold salt inputs. The linear estimates are explicit hypotheses about the fixed permutation. The round count alone supplies no quantitative advantage curve.

For respective budgets a₁, a₂ and a₃, I proved the joint bound

    B = min(1, A(n,Q) + R(a₁) + R(a₂) + R(a₃)).

In [the direct calculation](model4/Direct.lean), a₁ = a₃ = Q + u and a₂ = Q + u + 4km + 4 for m scheduled nullifiers. I proved that the [metered comparison loop](model4/Comparisons.lean) returns the same pair as the original reduction. Each comparison evaluates two nullifiers at two permutations each. At most km comparisons precede a final comparison for a duplicate claim. The loop stops on the first match.

**Illustrative budgets.** I set h = m = n = k = 2<sup>20</sup> and u = h + 2m + 4 + Q. Publishing h owner digests and m nullifiers costs h + 2m permutations. I allow four more for a final pair check and a further Q for all other reduction calls, including simulation, extraction, history and callbacks. That last allowance is a parameter choice. The theorem permits any u supported by complete execution records.

The [bridge to V2Model.secure](model4/ReductionWork.lean) retains the repository's stronger capacity estimates. Given separate records for simulated callers, auxiliary calls and batch calls, I derived the original work premise using the proved batch operation bound. The bridge requires the batch primitive count to be bounded by its operation count on every tape. For comparison with [MODEL4](MODEL4.md) I evaluated the common upper allowance T = 3840Q + 5912s + 99014419355k. This counts Q for the caller and 3839Q for auxiliary work. The last two terms bound model operations. No conversion of arithmetic into attacker credit enters Q.

For T < p<sup>10</sup>, write b = p<sup>14</sup>/(p<sup>24</sup> − T). The three capacity estimates before capping each at one are

    owner = T (h/(p^10−T) + (h+m)/(p^14−T) + 2m/(p^24−T−h−2m) + (h+m)b)
    nullifier = (2 C(T,2) + T)b
    salt = (9 C(T,2) + 2T)b

The owner estimate is one if h + 2m > T and all three are one for T ≥ p<sup>10</sup>. The original composed theorem assumes these estimates. For the linear hypotheses I repeated the reduction on the same joint law, so the linear result requires none of the capacity estimates.

## Numerical results

**Calculated** with exact fractions, rounding only logarithms. At Q = 2<sup>96</sup> the negative base-two logarithms of the five terms in A, in order, are 130.242762, 129.581093, 37.601650, 65.000000 and 64.000000. The direct linear charge for each game is approximately 2<sup>−31</sup>. With the common allowance T each linear charge is about 2<sup>−18.748518</sup>, giving 113.163554 work-normalised bits. Under the stronger capacity hypotheses the three exponents are 179.163555, 91.497035 and 89.327110, giving 133.601650 work-normalised bits. The [grid](model4/work.csv) includes every component.

| log₂ Q | Recovery −log₂ probability bound | Recovery work-normalised bits | Joint −log₂ probability bound, direct | Joint work-normalised bits, direct |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 103.467223 | 103.467223 | 85.999989 | 85.999989 |
| 64 | 69.601650 | 133.601650 | 61.410094 | 125.410094 |
| 96 | 37.601650 | 133.601650 | 29.410094 | 125.410094 |
| 120 | 13.240418 | 133.240418 | 5.408691 | 125.408691 |
| 125 | 5.264694 | 130.264694 | 0.365850 | 125.365850 |
| 126 | 3.337908 | 129.337908 | 0 | 126 |
| 127 | 1.375958 | 128.375958 | 0 | 127 |
| 128 | 0 | 128 | 0 | 128 |

**Proved in Lean.** At the 96-bit budget the [dyadic enclosures](model4/WorkBounds.lean) give more than 133 work-normalised bits for recovery, between 125 and 126 for the direct joint bound and between 113 and 114 for the common linear allowance.

## Remaining obligations

Target not yet established. The objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement in one transaction after staging. We need complete primitive logs for the PIN-3 prover interactions, verifier and pool, including a PIN-3 prefix proof. The existing translated prefix result covers PIN-2. Lean checks the projection onto SHA requests, but the model has arbitrary functions for client continuations and ledger construction. Their outputs alone cannot identify every permutation, raw compression or preprocessing call. We still need an execution semantics for these functions and evidence for the reduction budgets on simulated paths. Unrestricted unmetered functions cannot justify the fixed-permutation games, as in [the unbounded-meter counterexample](model/Hypotheses.lean#L274).

The joint theorem also retains independent wallet keys, fresh seed laws, masking, authenticated ledger assumptions and the fixed public salt schedule. Arbitrary chains of key-dependent derived salts require a more general schedule. Applying the result to compiled payments requires PIN-3 source, compiler and runtime correspondence. The linear Poseidon2 assumptions and the SHA-256 saturation limit leave the stated security target open.

## Reproduction

I used the [PIN-3 model selection](replay/SELECTION-MODEL4.tsv) at source revision `be088a24290` on `v2-128-work`. From `docs/v2-128` run the following checks.

```sh
python3 -B replay/build_manifest.py --check
python3 -B model4/fixture.py
python3 -B model4/work_grid.py --check
```

I compiled the eight files in [target order](model4/work-checks.tsv) individually against the prepared MODEL4 cache with Lean 4.36.0-rc2. For each staged source I used a separate user scope with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax zero, and `lake env lean -j1 -M7000 -DElab.async=false`. All eight final checks exited zero in 20.05 seconds total with peak RSS 4,730,464 KiB and zero swaps. The [27 axiom reports](model4/work-axioms.tsv) contain only propext, Classical.choice and Quot.sound or a subset. I checked both manifests and reused the upstream compiled dependencies. I made no new CU measurement.
