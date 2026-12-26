# Fresh submissions and honest owner keys

[EXTRACT10](EXTRACT10.md) supersedes the owner assumption and numerical estimates below. I omitted the multi-target loss and assumed adaptive disclosures directly in this calculation.

I proved a conditional bound for the probability ε that the PIN-5 reader recovers an input matching an honest owner digest or nullifier on a fresh accepted submission. At a work budget of 2⁹⁶ the resulting joint upper bounds are 1.837732750 × 10⁻⁵ at Poseidon2 level 128 and 4.931867015 × 10⁻¹² at level 155. I assume a multi-target preimage bound for the fixed permutation when the wallet also discloses nullifiers and derived salts.

## What counts as a match

I sample h independent uniform ten-limb keys over the field of order p = 2³¹ − 1 and an independent simulator tape. The client can choose each request after seeing the previous wallet replies, proof results and shared hash answers. The protected accounts are the h accounts whose secret keys the wallet retains. The client may already know their public digests and serials.

A submission is fresh when its public payment and envelope differ in bytes from every wallet delivery in the dialogue. On a ready tape, I count a match if the verifier accepts a fresh submission and either the extracted key hashes to any protected owner digest or the extracted input hashes to the nullifier of a protected note. The notes include both the requested spends and the wallet inventory. I take the probability of at least one match across all k submissions under the original law. The recovery error covers failure of readiness.

In [Events.lean](extract9/Events.lean) I proved that the nullifier test is equivalent to comparing the submitted public value with the protected serial. For the two-offer ledger selector I also identified the owner digest with the hash of the key in the recovered spend witness. In [EXTRACT8](EXTRACT8.md) ε denoted a duplicate difference across two possible executions. I retired that comparison. The new event concerns only the execution that the client actually produced.

## The preimage assumption

A collision requires two distinct inputs. Recovery of the original key gives only one, so the [collision bound](funds/BoundedCollision.lean) in [Theorem A5](funds/TheoremA5V2.lean) cannot cover every match. The [owner preimage game](PROOF128.md#poseidon2-assumptions-and-generic-bounds) permits disclosures derived from owner digests alone. A wallet that has spent before may also have published a nullifier computed from the same key.

I use one additional assumption, [OwnerPreD1](extract9/Preimage.lean). I follow the random-input preimage definition in [Cryptographic Hash-Function Basics](https://www.cs.ucdavis.edu/~rogaway/papers/relates.pdf) and the sponge terminology in [Poseidon2, §3.1](https://eprint.iacr.org/2023/323.pdf#page=7). The following extension and its numerical curve are assumptions for the fixed PIN-5 permutation.

Give the algorithm all h [owner digests](redirect2/OwnerGame.lean). For an account index and salt of its choice it can obtain the [nullifier](redirect/Opening.lean) and [both D1 output salts](fgred/Ledger.lean). It may choose later inputs from earlier answers. It wins if any of its k candidate keys hashes to any of the h owner digests, including when it returns the original key. The challenger aborts on a zero key. I charge that probability separately by Z = h/p¹⁰.

Let m bound the wallet rows used by the algorithm, including setup and recursive salt derivations. Let t bound total work through the production of the list, including preprocessing, the caller, the wallet computations, simulation and extraction. I allow a further k owner evaluations to test the list. For d = h + 5m ≤ t I assume

    K = (2dt + 1 + kh)/p⁶
    L(M,v) = min(1, v/2ᴹ) for v < 2¹²⁸, and 1 otherwise
    Pr[win without abort] ≤ min(1, K + L(M,t+k)).

I took the generic term K from the [D1 ideal calculation](D1ROUTE.md) and its [list bound](d1route/Owner.lean). There are h owner rows and at most five permutation rows per spend. The count for six hidden limbs is 2d(t−d) + 2d² + 1, with kh further candidate comparisons. The key space and digest each have ten limbs. Six is the number of limbs retained in the ideal count. I assume the generic allowance plus a [linear work term](joint/Bound.lean) for the full digest preimage game with adaptive disclosures. The ideal calculation alone covers a projected key match in the ideal experiment. It supplies no transfer theorem for the fixed permutation or for a different key with the same digest.

## Reduction in Lean

I reconstructed the [wallet replies and dialogue](extract9/Disclosure.lean) from the public interface. For a deposit the salt depends on the lane and position. For each subsequent spend I query the parent account with the preceding salt and select the recipient or change output. Induction on the path gives the original salt. Equality of the dialogue plans then gives exactly the same observed view, solver log and offers on the same tape. The algorithm indexes the log once and returns the key portion of every recovered input, including answers for rejected offers. It needs no access to the secret keys or readiness test.

For the general game I require public functions for the initial observation, payment, note selection and plaintext. This is a condition on the wallet. Arbitrary initial observations in [the abstract game](redirect3/Game.lean) can disclose the secret itself. The client strategy, response continuations and submission functions remain arbitrary. In [Chain.lean](extract9/Chain.lean) I constructed these functions for the [transfer and subsequent withdrawal of change](b3witness/ChainExample.lean) with PIN-5 model acceptance. For every sampled key I reconstructed the note commitments, the two occupied slots of the transfer and the single output of the withdrawal from the owner digest, two nullifiers and D1 outputs.

If the extracted nullifier input equals a protected input, the extracted key is the protected key. If the two inputs differ, the existing nullifier search returns a collision. Thus I proved in [Preimage.lean](extract9/Preimage.lean), for t + 4 below the cap,

    ε ≤ E(M) = Z + K + L(M,t+k) + L(M,t+4).

The bound includes matches with any protected owner. No guess of the target account or of the successful submission is needed. In [the joint theorem](extract9/Joint.lean) the same nullifier search covers distinct inputs in the campaign. I charge that search once. The remaining seven searches cost L(M,t+4) + 4L(M,t+6) + L(M,t+52) + L(M,t+3). The second four-call term covers a separate reported pair.

## Campaign figures

I set h = k = n = m = 2²⁰ and r = Q = 2⁹⁶, where n counts wallet requests and r counts external reads. The [auxiliary allowance](b3model/grid.py) and [extended extraction estimate](joint3/MeteredExt.lean) give

    s = Q + 1124n
    u = 3,248,488,448
    W = 8769s + 141981181480k + k(18334n + 3)
    t = Q + u + W = 694,830,985,250,098,409,742,224,369,647,616.

Write D for the [B3 transcript distance](b3model/Bounds.lean) and f for the [sampling factor](campaign/evaluate.py). At these budgets all nine linear terms are below the cap. The recovery bound A includes simulation, and I add D again for the separate transcript test in the joint bound J. The combined soundness bound F includes E and the seven remaining searches.

    A = D(n,Q) + 1369ns/2²⁵⁶ + 659sf/(1000·2¹³³) + (binom(s,2) + s(s+1))/2²⁵⁶
    F = min(1, A + Z + K + (9t + k + 87)/2ᴹ)
    J = D(n,r) + F

I proved the displayed upper bounds for E and J in [Figures.lean](extract9/Figures.lean). I calculated the other entries and the logarithms from [exact rational values](extract9/figures.tsv). I rounded probabilities and signed logarithms towards positive infinity. F and J differ by less than the last displayed decimal place.

| Quantity | Upper bound | log₂ bound | log₂(bound/Q) |
|---|---:|---:|---:|
| Z | 5.026911732 × 10⁻⁸⁸ | −289.999999993 | −385.999999993 |
| K | 8.914174762 × 10⁻¹⁷ | −53.316676367 | −149.316676367 |
| A | 4.794856150 × 10⁻¹² | −37.601649605 | −133.601649605 |
| E(128) | 4.083849490 × 10⁻⁶ | −17.901638872 | −113.901638872 |
| F(128) | 1.837732750 × 10⁻⁵ | −15.731713494 | −111.731713494 |
| J(128) | 1.837732750 × 10⁻⁵ | −15.731713494 | −111.731713494 |
| E(155) | 3.051619152 × 10⁻¹⁴ | −44.897418406 | −140.897418406 |
| F(155) | 4.931867015 × 10⁻¹² | −37.561003239 | −133.561003239 |
| J(155) | 4.931867015 × 10⁻¹² | −37.561003239 | −133.561003239 |

The normalisation describes one budget. The denominator at level 155 is exactly 2¹⁵⁵. PIN-5 uses eight full and 22 partial rounds. With 24 partial rounds only the assumed level M changes in the reduction, for the same interface and work allowances. A round count alone does not establish M = 155. Changing the permutation would require a new implementation pin and fresh evidence for the parameters and costs.

More than 128 bits of classical security without grinding still requires justification of the fixed Poseidon2 curves and SHA-256 birthday term, the general wallet instance, adaptive replay and readiness, full-log authentication, ledger completeness and binding, and correspondence with the [PIN-5 implementation](V2-PIN-5.md). The execution relations are parameters. Applying the estimates requires complete work records for the public preimage algorithm and the eight existing searches, including writes and serialisation. I changed no on-chain code and made no new CU measurement. Verification and settlement must fit in one transaction within 1,300,000 CU after staging.

## Reproduction

I ran `bash docs/v2-128/pin_check5.sh .` before editing on branch `v2-128-extract9` and measured 38 passes. I checked the Lean sources at revision `ebbf94ff270` and verified the verifier, prover and pool translation hashes against [the manifest](pin5/pin5-lean.sha256). The [single-file receipts](extract9/lean.tsv) total 33.65 seconds for the successful checks, including 14.29 seconds for the six new files. Peak RSS was 5,068,588 KiB with zero swaps. All 47 [axiom reports](extract9/axioms.tsv) list only propositional extensionality, classical choice and quotient soundness.

After the gate, run `python3 -B extract9/figures.py --check` from `docs/v2-128`. On BUILD_HOST copy the source directories in the receipt table into a fresh Lake workspace. Use Lean 4.36.0-rc2 with the verified PIN-5 dependencies of [EXTRACT6](EXTRACT6.md) on LEAN_PATH read-only and an empty private lib directory. Each script runs one file under a 6 GiB high threshold, an 8 GiB maximum and zero swap allowance.

```sh
set -eu
tail -n +2 extract9/lean.tsv | cut -f1 | while read -r module
do
    bash "${module%.*}/one.sh" "$module"
done
```
