# Independent review of zero knowledge for Aspis V2

I accept the single-proof honest-verifier zero-knowledge argument in [ZK128](ZK128.md) for the reconstructed prover under its stated hypotheses. With an independent uniform secret seed, exact field arithmetic and a programmable classical random oracle, the upper bound on statistical distance is below `2^(-130.9998)` for at most 2⁹⁶ external reads and below `2^(-143.9125)` at zero reads. The experiment includes the observer’s prior history, the attempt index, rejection reasons, the result of the call, verifier replay and subsequent reads. The observer has no access to private prover reads, memory, discarded payloads or timing.

## What the simulator must sample

**NOT AN ISSUE.** I traced the 65,372 bytes in [the design of record](V2-RECORD.md) through the prover and verifier. The simulator can reserve the random answers first, construct the messages in a different order and then assign the answers to the actual inputs in transcript order. The base field M has order p = 2³¹−1. The prover masks the semantic messages over the quintic extension F and batches columns over G = F[Y]/(Y²+1).

| Bytes | What the simulator supplies |
|---:|---|
| 16 | Magic, variant 2 and seven zero bytes |
| 8,024 | C1 root and 28 framed records, including the C2 root at row 4, mask sum at 16, ten rounds at 17–26 and four evaluations of each of 30 columns at 27 |
| 1,800 | Three circle evaluations per column, in point order |
| 40 | Zero inactive claim in G |
| 512 | Two rounds of six G coefficients each, separated by the folded root |
| 2,560 | The 64 final G coefficients |
| 19,488 | In query order, 21 records of 512 C1 bytes, 160 C2 bytes, both salts, 160 folded bytes and the folded salt |
| 32,032 | Sorted multiproofs for the three trees, with zero padding to 347, 347 and 307 sibling slots |
| 480 | Constant and quadratic coefficients of six final rounds in G |
| 420 | Five base-field inverses per query |

The two copy challenge pairs follow C1. At each enabled link the producer and consumer have equal denominators. If the denominator vanishes the prover skips both reciprocals, and the outer product of denominators in the cleared residual vanishes. Otherwise the signed contributions cancel in the sum. This explains why a copy pole causes no retry. I checked all 266 endpoint patterns against the free cells and both inactive masks against the 207 active rows. The noise leaves the Boolean constraints intact, including the successor and complemented rows for the path and value constraints. The copy residuals are affine in the helpers once the base is fixed.

Write W for the inactive sum, four semantic evaluations, three circle evaluations and 84 fibre channels per column. Write L for the 64 final coefficients, 84 folded channels and 14 fold coefficients of the batch. The simulator samples uniformly from the balanced base columns, balanced helper padding with zero active entries and balanced D. It evaluates W separately and L on the batch with first weight 1 and 29 independent G draws. The simulator reserves 58 blocks for these draws at row 30, one for κ at 31 and two each for the fold challenges A and B at 32 and 33. In particular C1 opens the 27 base columns and D, C2 opens both helpers, and the folded tree opens all four values at index ⌊u/4⌋. Queries sharing a folded leaf reuse its payload, salt and path. The simulator recovers the omitted fourth-degree coefficient of either fold as the incoming claim divided by four minus the constant.

After C2 the verifier draws θ, ten equality coordinates and μ, then η after the mask sum. The simulator evaluates the public terminal expression τ on the first three semantic evaluations and these challenges. It samples the 270 positive-degree coefficients independently and uniformly in F. In each round the incoming claim equals twice the constant plus the sum of positive-degree coefficients. With the 270 positive-degree coefficients fixed, the coefficient of the initial sum in the terminal value is 2⁻¹⁰. The simulator solves for the unique sum giving T(D) + ητ, where T is the fourth evaluation, then omits each linear coefficient on the wire. Sampling the sum independently would violate the terminal equation.

At row 35 the verifier draws ρ to weight the 21 queries. At row 49 both parties hash the folded inner product and the weighted query claim, in that order. The verifier derives both claims from earlier bytes. The simulator can now compute the combined weights, the six rounds at rows 50–55 and all five inverses from the final coefficients and public geometry. The ranks returned by the native API can also be recomputed from the tape.

## Ranks and the distribution on passing attempts

**NOT AN ISSUE.** I reconstructed the matrices from unit vectors in coefficient order and performed incremental column elimination. The following are exact finite calculations at the formal inputs in [ZK128, lines 68–70](ZK128.md#probability-of-missing-a-minor). The products depend on pivot order and scaling. I retained the factors of 1/4 in the dual cubics and used a different elimination order.

| Matrix | Shape | Rank | Product of pivots modulo p |
|---|---:|---:|---:|
| Balanced common trace directions | 119 × 221 | 119 | 1961018257 |
| Helper on inactive support | 254 × 817 | 209 | 320488984 |
| Spare D | 416 × 744 | 319 | 2075828375 |
| Joint, cumulative over the three groups | 600 × 3072 | 509, 510, 510 | 1944124798 at each stage |

For the direct joint calculation I chose multipliers 1, Y and 5+7Y and the non-real fold challenges of the D calculation. The three groups add the 2,378 spare directions, the 280 selected D entries and the 414 active helper entries in order. Replacing the last line node by the negative of the first gave **503, 504, 504**. This formal example preserves both rank differences. The prover tests the differences, so the privacy argument must cover passing attempts of lower absolute rank.

For each line node l the two constraints on its folded channels have first coefficient 1. Equality of the vectors would imply B = l and l² = 2l²−1, impossible on this domain. The 42 constraints and three fold identities are independent, since the evaluation at B on degree-six coefficients is independent of the sum of coefficients zero and four. Thus the helper rank is at most 254−45 = 209. For D, splitting over F removes seven imaginary coordinates of the first polynomial and imposes 84 query and five polynomial equations. On spares T vanishes as well, giving 416−7−84−5−1 = 319. The equations admit arbitrary W subject to that last restriction. Two independent helper multipliers therefore give 418 dimensions over F, the D projection adds 91, and a selected constant adds one. The batch equations cap the full rank at 600−90 = 510. Imposing the three independent balances then leaves 507 dimensions over F.

On every passing tape the trace guard equates each balanced free image with the full balanced image. Equal W observations of two base completions leave a batch difference in the kernel of W. In a basis of the two helper multipliers each component is still in the kernel, because W is defined over F. The second rank equality allows the simulator to replace active helper changes by spare changes. This removes the unknown completion and the actual active values from the conditional law of the openings. The inactive sums are rows of the matrix, so cancellation preserves balance.

The first rank difference allows cancellation of every selected D change in the kernel of T. Holding the openings fixed may require moving helper padding as well. At η = 0, each positive-degree coefficient of round i varies by `2^(9−i)` times its selected D change, and a constant can restore T. Before fixing T the initial sum adds a dimension because a constant contributes 1024 to the sum. The final evaluation already determines T on mask chains, giving ranks 271, 1 and 271 for the chain, T and their union. Choose 270 independent directions this way. With the other challenges and base fixed, the matrix on these directions is R + ηV with R invertible because the mask alone spans all 270 coordinates. The determinant has at most 270 roots. The guard does not depend on η, so the probability of losing uniformity jointly with publication is at most 270a, even if the roots depend on the completion. Failure of the helper basis costs at most a²+a. Uniform inputs give uniform outputs on each affine image because all nonempty fibres have equal size.

## Rank failure, retries and aborts

**PRESENTATION.** At [V2-RECORD.md line 73](V2-RECORD.md#2-security-accounting-proved-terms-and-open-obligations) replace `δ ≤ 0.061291` by `δ < 0.061292` when quoting the displayed calculation. I obtain 0.06129108606376772. A sharper estimate also justifies the smaller upper bound on the event. The 12 folded rows per query across the helper and D calculations have line degree at most 252, so subtracting 756/(N−20) gives less than 0.060931.

I used f = p⁵, U = 2²⁵⁶, N = 2²¹, a = ⌈U/f⌉/U and c = a/(1−pa). Each circle row costs at most 1024 degrees after clearing the denominator, since the largest weight including the y factor is 512. The successor costs 1+⋯+10 = 55. An individual set of rows costs 10+55+10+27+3·1024 = 3174. A fold row costs at most 3·1024+55+7+6 = 3140 after including κ and the products of cubics. Summing over rows gives degrees 15870, 47770 and 70386 outside the line variables. The conjugate change of coordinates certifies nonvanishing over the splitting field. For probability I used the original 65 base coordinates and charged the joint density ratio. The line nodes are distinct because their circle exponents are 256+1024k for 0 ≤ k < N, distinct even up to sign modulo 2³¹. Sampling without replacement costs at most 1/(N−20) per root. With the paper’s coarser line degree I obtain

    δ = 128520/(N−20) + (15870/p)(fa)¹⁰(fc)³ + (47770+70386)c + 2a.

**NOT AN ISSUE.** In the independent-answer experiment the rank tests depend only on the challenge tape. Each circle stream rejects a base parameter with probability pa. The simulator takes the first parameter outside M in each stream and advances with the three counters together. Exhaustion of any stream costs at most 3(pa)¹⁶ and pairwise equality costs at most 3c. Either circle failure or a failed joint or trace guard returns `Rejected`. The prover retries only on this error and returns `AttemptsExhausted` after eight rejections. With private sampling errors set aside, the rejection probability r is at most δ + 3(pa)¹⁶ + 3c. The mass of any terminal outcome at index i is its first-attempt mass times rⁱ. Eight rejections have probability at most 1.991492 × 10⁻¹⁰. This independence holds in the ideal experiment. The random-oracle comparison bounds the difference for real attempts derived from the same master seed.

Scan failure returns `Transcript` immediately. Counting length-64 strings by distinct indices gives a negative binary logarithm of 709.652751, compared with 679.712009 for the union bound. With j indices seen, j letters preserve j and N−j increase the count. Completion on the eighth word causes another squeeze and advance if an iteration remains. Replaying the tests preserves the joint law of the index, rejection reasons and successful queries. The simulator includes exhaustion and scan failure, so neither probability enters the privacy distance.

## Private randomness and the shared oracle

**NOT AN ISSUE.** Both production entry points reach one `getrandom::fill` of 32 bytes per call. Attempt zero uses the result directly. Later attempts hash the retry domain, the master seed and the one-byte index. Both deterministic V2 entry points require the optional test feature, which triggers a compile error on wasm32 and Solana. The internal fixture constructor receives hashed secrets. The deterministic browser data generator supplies the example payment, while the custom wasm32 entropy import calls `crypto.getRandomValues` for the proof seed.

**ERROR.** The comments in [v2_zkfix_seed.py](v2_zkfix_seed.py) at lines 14 and 155 also exclude the native `program-build` feature. The generated guards check only architecture and operating system. The native `aspis` feature enables `program-build`, including in the recorded deterministic test. Correct the comments to name wasm32 and Solana.

**GAP.** For an unconditional claim about browser failures the caller needs an error model. In a Node test of the worker with a stand-in WebAssembly instance, I observed two separate fills, copies into shared memory and clearing of both temporary buffers. An absent API returned −1 to the import, which Rust maps to `Error::Entropy` and the harness maps to −6. A thrown exception reached the outer handler and the worker posted an error string instead. To guarantee the documented error on both paths, catch exceptions inside the import, return −1 and clear the temporary in a `finally` block. For a theorem covering failed entropy calls, specify a witness-independent failure law and simulate the observable result. The present theorem starts with a secret uniform seed.

**NOT AN ISSUE.** For R = U mod f = 381116250383543610507298442165971595567872, the four limbs encode U−R. The comparison starts with the most significant limb and excludes equality. The digit extractor expands 2³² = 2(p+1), so the coefficient of pᵏ in word i is 2ⁱ times the binomial coefficient C(i,k) before carrying. Each accepted residue has exactly ⌊U/f⌋ preimages. I compiled the reconstructed Rust sampler and digit extractor with controlled hash answers. The results agreed with integer division on 2,086 block pairs, and I checked the inputs `column_seed ∥ LE32(row)` and `column_seed ∥ LE32(row) ∥ 0x01`. Two rejections returned `Error::Semantic`.

Before committing, the prover requests 1024 draws in each of three columns, including rows later overwritten. Given the public input, seed and oracle, the failure test in a reached attempt reads no witness data. The error propagates immediately and the wasm32 harness returns −2. In the independent experiment the cost of omitting double rejection is at most 8·3072(R/U)², about `2^(-221.16)`. A single rejected block with a successful retry leaves the result uniform. The observer cannot see the first rejection.

**NOT AN ISSUE.** The pool binding includes the context, precommit binding and fixed descriptor. The prover hashes the private leaf-salt domain followed by the pool binding, nonce, tag, four zero bytes and leaf secret. The resulting seeds under 7e, 7f and 7d (hexadecimal) separate trace noise, field masks and tree salts. For hexadecimal tree tag t in 71, f1, 72 the prover computes

    kₜ = H("UNPROVED:V2:F5W24:LEAF-SALTS" ∥ seed(7d) ∥ context ∥ t)
    salt = H(kₜ ∥ LE32(index))
    leaf = H(10 ∥ t ∥ payload ∥ salt).

Each salt occupies 32 bytes, including on the zero-filled upper three quarters of the folded tree. Parents start with bytes 52 02. The simulator draws independent 32-byte salts for distinct openings and independent labels for the roots, opened nodes and boundary siblings. It programs the leaf and parent calls along the union of paths and retains the successful public transcript. The erased inputs each contain a private seed or nonce, hidden salt, hidden child or discarded state or root. In particular revealing a sibling digest leaves its children hidden. Before any equality of independently assigned labels the shared 36-byte formats require equal seed or state prefixes to collide. The 37-byte retry adds no competing public format. The two 35-byte squeezes have separate states, and under a common state counters and suffixes distinguish requests. The public statement digest is read normally.

With B₀ = 2²⁸, the site count of 151,520,064 allows two private blocks per row, two trace blocks per draw and 245 transcript calls per attempt. In the erased experiment the observer can adapt to published labels, while the erased fields remain uniform. Testing for the first hit against that history avoids conditioning on failed guesses. The two birthday sums and the prepublication and subsequent guesses cost at most J = (B₀²+2B₀(Q+1))/U. This also covers conflicts when the simulator programs the retained inputs.

## Distance for one proof

The common charge is J + 8(3/U + 29595/2⁴⁹⁶) + 8·272a. The middle term covers three possible zero secrets, 21,345 legacy draws and 8,250 trace draws. Sixteen rejected 31-bit words cost 2⁻⁴⁹⁶, whether in the legacy sampler or in two consecutive trace blocks. For the earlier reduction add 2655R(f−R)/(fU), since the observer receives masks only through the published attempt. For the reconstructed prover add the double-rejection charge. I obtained the following negative binary logarithms from rational bounds, rounded to six places.

| External reads | J | Earlier reduction | Two tries |
|---:|---:|---:|---:|
| 0 | 200.000000 | 106.496233 | 143.912537 |
| 2⁶⁴ | 163.000000 | 106.496233 | 143.912535 |
| 2⁹⁶ | 131.000000 | 106.496233 | 130.999813 |
| 2¹¹² | 115.000000 | 106.492264 | 115.000000 |
| 2¹²⁰ | 107.000000 | 105.726239 | 107.000000 |
| 2¹²⁸ | 99.000000 | 98.992031 | 99.000000 |

**PRESENTATION.** At 2⁹⁶ reads the exponent rounds to 131.0. The upper bound itself exceeds 2⁻¹³¹, so use 130.9998 in a strict inequality. For the old public seed the observer can reconstruct and subtract the base noise. I obtain the stated distinguishing gap above 0.9387 for two witnesses of the mathematical relation, where the distinct sibling pairs need only agree on the anchor.

Target not yet established. Applying the result to a running wallet requires fresh independent entropy, correspondence of the compiled code including accelerated hashes, and accounting for other shared-oracle reads. The overall objective above 128 classical bits without grinding also requires the [campaign and historical assumptions](PROOF128.md#combined-campaign-bound), including a justification of the SHA-256 collision margin, and verification of the compiled payment path within 1,300,000 CU for verification and settlement together in one transaction after staging.

## Sources and reproduction

I reviewed revision `6c24e81da68` on Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Reconstruction matched all 35 entries of [the source manifest](v2-zkfix-sources.sha256), including 27 identical entries from the earlier manifest. The following references use line numbers after both overlays.

| Subject | Reconstructed source |
|---|---|
| Masks, rounds and publication | `f5w24_prover.rs` 382–536, 736–852, 1513–2001 |
| Guards and weights | `f5w24_rank.rs` 31–37, 179–325, 420–499 and `f5w24_weights.rs` 182–282 |
| Transcript and terminal claims | `f5w24_verify.rs` 30–237, 343–457, 539–575 and `f5w24_one_tx.rs` 353–390, 498–521, 950–1062 |
| Noise, copies and payment constraints | `f5w24_trace.rs` 427–506, `f5w24_copy.rs` 400–418, 515–668, 707–768, `f5w24_terminal.rs` 136–581, `f5w24_poseidon.rs` 316–374 |
| Seed and salt derivations | `state_only_entropy.rs` 328–340, 602–654, 791–810, 1118–1131, `state_only_private_merkle.rs` 40–47, `speed_kernels.rs` 703–724, 944–990, 1104–1239 |
| Field sampling and browser | `field/quintic.rs` 592–650, probe `lib.rs` 81–84, `speed_wasm_lib.rs` 24–47, 176–195 and `speed_chrome_worker.js` 4–19, 89–91 |

From `docs/v2-128` run the following with a new reconstruction directory. The worker check requires Node. Run the last command in a separate build-host copy with Rust 1.94.1. The [independent checker](referee_zk128.py) compiles only the sampler harness and the column elimination routine with optimisation and overflow checks.

```sh
bash prepare_v2_zkfix.sh "$PWD/check"
python3 -B referee_zk128.py --source check/source --worker
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    python3 -B referee_zk128.py --source check/source --sampler --ranks
```

The last command exited 0 in 0.93 seconds with peak RSS 128,404 KiB and zero swaps. I used the [existing receipt](v2-zkfix-evidence/host-receipt.txt) for the complete native and browser proofs and wasm32 compile failure. I did not repeat the full prover, SBF or settlement suites.
