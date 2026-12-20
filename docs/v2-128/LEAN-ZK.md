# Simulating the V2 masked openings and retries

For one proof and at most 2⁹⁶ external oracle reads, I proved a conditional bound of `2^(-130.9998)` on the statistical distance between the real and simulated views. The [transcript theorem](lean/ZK/Model.lean) bounds the difference in acceptance probability for every randomised binary test of the view. The observer can receive the rejection history, the result or error, the verifier's computation and the subsequent oracle interaction through the public continuation.

The [design of record](V2-RECORD.md) fixes the base field M of order p = 2³¹−1, the quintic field F of order f = p⁵ and the quadratic extension G of F. Write U = 2²⁵⁶ for the number of possible hash outputs, R = U mod f, a = ⌈U/f⌉/U and B = 2²⁸. For Q external reads the bound I proved in [Composition.lean](lean/ZK/Composition.lean) is the smaller of 1 and

    (B² + 2B(Q+1))/U + 8(3/U + 29595/2⁴⁹⁶) + 8·3072(R/U)² + 8·272a.

For Q ≤ 2⁹⁶ I bounded the sum by `(1 + 13/100000) · 2^(-131) < 2^(-130.9998)`. I used Bernoulli's inequality to bound the loss from replacing 2³¹ by p in the five factors of f. At Q = 2⁹⁶ the term 2BQ/U alone equals 2⁻¹³¹, so the strict inequality with exponent 131 would be false. The [exact rational calculation](zk128.py) gives 130.999813 for the negative binary logarithm of the sum, rounded to six places.

## The observations on a fixed tape

I use Mathlib's probability mass functions. For a surjective linear map A and any two outputs y and z, choose d with A d = z − y. Translation by d bijects the fibres, so every output has equal mass. Normalisation gives the uniform law. More generally, two translations of a linear image give the same distribution if their difference belongs to the image. In [Uniform.lean](lean/ZK/Uniform.lean) I proved both statements for the whole vector of observations from a single draw.

The following ranks enter [Ranks.lean](lean/ZK/Ranks.lean) as hypotheses. The three individual calculations in [zk128.py](zk128.py) concern formal specialisations. The [independent calculation](REFEREE-ZK128.md#ranks-and-the-distribution-on-passing-attempts) also covers the joint matrix. I represent each matrix by its linear map with the specified dimensions. I have not evaluated any of the entries in Lean.

| Map | Field and shape | Hypotheses and conclusion |
|---|---|---|
| Balanced common trace directions | M, 119 × 221 | Rank 119 in each column gives the joint uniform law for 27 columns with arbitrary fixed offsets. |
| Helper on inactive entries | G, 254 × 817 | At rank 209, inclusion in an allowed subspace of dimension at most 209 implies equality. |
| Spare entries of D | F, 416 × 744 | Assume rank 319, inclusion in the full D image of rank at most 320, and a functional T that vanishes on spares and takes a nonzero value on the full image. The spares span the full image intersected with ker T. |
| Joint openings | F, 600 × 3072 | The cumulative ranks 509, 510, 510 on 2378 spare, 280 selected and 414 active coordinates imply the two rank tests. |

The joint argument needs only a rise of one followed by equality. For example, 503, 504, 504 also pass. With T zero on spares and nonzero on the random image, the spares span the part of the random image with T = 0. The second equality lets the simulator absorb every active contribution in the random image. Restricting the random coins to the kernel of the three balance rows preserves this cancellation for balanced offsets.

The model samples 8,250 base entries and observes 27 vectors of length 119. I assume the witness offset belongs to the image of the balanced free directions, which also covers lower trace ranks. For each completion the model specifies a linear opening map, an affine map to the 270 positive-degree coefficients and a public decoder. On a good completion the difference from the public reference batch belongs to the full joint image and has zero balance. I require 270 directions that preserve the openings and give rank 270 on the positive-degree coefficients. Translating along these directions proves that the simulator can draw fresh independent coefficients after sampling the openings. The decoder can then recover the initial sum from the terminal equation. Independent draws for all the transmitted words would violate that equation.

## Exceptions, retries and the sampler

In [Exceptional.lean](lean/ZK/Exceptional.lean) I bounded the probability of publication on a bad completion. The helper multipliers may fail to form a basis with probability at most 2a by hypothesis. For every fixed base completion I assume a polynomial in η of degree at most 270 whose coefficients depend only on the other blocks. Outside basis failure, a published bad completion must give a root of a nonzero polynomial. I assume every guess of η from the other blocks succeeds with probability at most a. I enumerated the distinct roots, bounded the sum of the guess probabilities by 270a and then averaged over completions. The resulting 272a applies jointly with publication, so there is no division by the probability of passing. Constructing the polynomial from the semantic matrix R₀ + ηV and proving the basis estimate for the concrete draws remain hypotheses of this application.

In [Retry.lean](lean/ZK/Retry.lean) each attempt draws a fresh independent tape with the same law. The guard depends only on the tape. A rejection appends a reason and starts another attempt if any remain. Scan failure terminates the call. I proved witness independence of the ordered reasons and stopping index, and probability r⁸ of exhaustion for rejection probability r. With the hypothesis r ≤ 0.061292 and identical laws on all other terminal outcomes, even an arbitrary difference on exhaustion costs at most `0.061292^8` plus the sampler error. The simulator in [Model.lean](lean/ZK/Model.lean) reproduces both errors, so exhaustion contributes zero to the displayed privacy bound.

The [minor calculation](ZK128.md#probability-of-missing-a-minor) gives 0.06129108606376772 for the upper bound on missing a sufficient condition, rounded. Some of these draws pass. Including the circle redraw terms gives an upper bound of about 1.991492 × 10⁻¹⁰ on eight rejections. I used the rounded upper bound on r as an input to the separate exhaustion estimate. The transcript theorem needs neither this estimate nor the three individual minor ranks.

For [Sampler.lean](lean/ZK/Sampler.lean) I assumed independent uniform integers from 0 through U−1 and a bijection between the f residues and field elements. Below U−R each residue occurs exactly ⌊U/f⌋ times. The first accepted block gives an exactly uniform value. Two rejections give an error of probability (R/U)². I proved the distance bound for any continuation of a list of independent draws, including a continuation that ignores overwritten or unused rows. Reserving 3,072 rows in each of eight attempts gives the third term of the sum.

## Assumptions about the full view

I assume a canonical public statement and a satisfying witness, exact field arithmetic, an independent uniform secret master seed and a classical programmable random oracle. The [experiment](ZK128.md#experiment) excludes timing, private reads, discarded payloads and memory. Q includes preprocessing, repeated reads and other external uses of the oracle. The following links between experiments enter the transcript theorem explicitly.

* After replacing the field samples by uniform values, I assume that running the prover with the reserved rows has the fresh-tape law with the affine observations above. This includes the balance constraints, the form of the sumcheck contribution, the two image tests on every passing tape and the absence of other witness-dependent exits.
* For fixed public challenges and rejection history I use a common decoder for the two experiments. The decoder receives the base observations, joint openings and free coefficients. I assume the public terminal evaluation, salts, paths, final certificate, verifier replay and subsequent public answers can be generated from these data and public randomness. The public matrices, guard, error laws and decoder must be fixed across witnesses.
* For the comparison between the real oracle and the independent labels I assume distance at most `left/U + 8(3/U + 29595/2^496)`. For the simulator's programming conflicts I assume at most `right/U`. The two counts must sum to at most `B² + 2B(Q+1)`. I proved the union bound for any finite family of sites with hit probabilities at most 1/U and agreement outside the hits. The concrete site count, hidden-label argument and error estimates for the three fixture secrets, 21,345 legacy draws and 8,250 trace draws come from [the oracle comparison](ZK128.md#cost-of-programming) and enter as hypotheses. The numerical script counts 151,520,064 internal sites across eight attempts.

Target not yet established. Applying the model to a running wallet requires independent entropy across calls, the stated matrix and transcript hypotheses for the actual protocol, correspondence with compiled execution and an account of all shared oracle calls. Overall classical security above 128 bits without grinding also requires the [soundness, history and hash assumptions](PROOF128.md#combined-campaign-bound), including the SHA-256 collision margin. The compute objective covers verification and pool settlement together in one transaction after staging.

## Reproduction and receipts

I checked each file separately against cached Mathlib v4.32.0 (`81a5d257c8e4`) in AspisFormal with Lean 4.32.0 (`8c9756b28d64`). From the worktree root, set `formal` to the existing AspisFormal project. The commands below assume the cache is in the primary checkout two directories above this worktree.

```sh
set -e
formal=../../AspisFormal
root="$PWD/docs/v2-128/lean"
mkdir -p "$root/.build/ZK"
cd "$formal"
export LEAN_PATH="$root/.build${LEAN_PATH:+:$LEAN_PATH}"
for name in Uniform Ranks Retry Sampler Composition Model Exceptional
do
  /usr/bin/time -l lake env lean "$root/ZK/$name.lean" -M 7000 -j1 \
    -R "$root" -o "$root/.build/ZK/$name.olean"
done
```

Each row records the successful check of the committed source under `docs/v2-128/lean/ZK` on branch `v2-128-lean-zk`. Every printed list was exactly `[propext, Classical.choice, Quot.sound]`. The last column counts the lists for that file.

| Target | Source revision | Exit | Wall seconds | Peak RSS, bytes | Swaps | Axiom lists |
|---|---|---:|---:|---:|---:|---:|
| Uniform.lean | d4eaeadf0f9 | 0 | 17.73 | 2523676672 | 0 | 5 |
| Ranks.lean | 7c61795f070 | 0 | 15.96 | 2598223872 | 0 | 9 |
| Retry.lean | 4053e2e15b9 | 0 | 38.25 | 2598305792 | 0 | 12 |
| Sampler.lean | bc5d923a1bb | 0 | 6.24 | 2604531712 | 0 | 6 |
| Composition.lean | a27c88f8e3c | 0 | 28.70 | 2646736896 | 0 | 15 |
| Model.lean | a27c88f8e3c | 0 | 12.98 | 2599616512 | 0 | 3 |
| Exceptional.lean | 8fcfd3eef28 | 0 | 16.61 | 2655813632 | 0 | 3 |

I ran `python3 -B zk128.py` from this directory for the rational bounds with the pinned minor results. The [source digests](lean/ZK.sha256) can be checked with `shasum -a 256 -c lean/ZK.sha256` from the same directory.
