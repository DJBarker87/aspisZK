# Routing fresh submissions in a single campaign

I proved a bound for the probability that the PIN-5 reader recovers an honest account key from a fresh, accepted submission. In the [joint campaign theorem](extract8/Joint.lean) I replaced the count of possible packets across key vectors by a probability on the sampled key vector and simulation tape. The existing simulation hypotheses transfer the campaign bound to the real execution. For `h` independent ten-limb account keys, `k` submissions and `p = 2³¹ − 1`, the additive loss relative to the ideal reader is

    Δ + ε,    where Δ = h/p¹⁰ + kh/p⁶.

The term ε measures how often two different keys give the same difference between an account prefix and a candidate. I give the precise event below. I proved that ε vanishes under an injectivity condition. With unrestricted disclosures the loss can still be close to one, even with perfect extraction and a single submission.

## Why counting submissions alone fails

In [EXTRACT7](EXTRACT7.md) I fixed the simulator tape and collected every packet of offers and oracle answers for which the ideal reader could omit a candidate. I then counted matches against a list fixed before drawing the keys. The factor `L` entered when I allowed a separate list for each possible packet. Counting only the sampled list would require a different probability argument because the client may have selected an offer after seeing information about the key. The reader can recover the correct witness on every submission while the candidate and the account remain correlated.

I proved a [family of counterexamples](extract8/Family.lean) with one account, one submission, no wallet requests and no hash calls. Let `S` be any nonempty set of six-limb prefixes and fix `d ∈ S`. When the sampled prefix belongs to `S`, the initial observation identifies a payment for that prefix. Otherwise the observation identifies the payment for `d`. The four remaining limbs of the payment key are zero. The client submits the observed payment. The reader returns exactly the selected prefix, so the probability of a match is `|S|/p⁶`. Even two possible prefixes give more than `Δ` for an ideal reader with an empty list.

The [symbolic game](extract8/Selection.lean) admits labelled withdrawals and decodes the label from the submitted offer. I proved readiness, freshness, acceptance, the B3 row constraints and exact recovery using the existing [withdrawal construction](b3couple/Total.lean). The game permits an arbitrary initial observation, as in [the game definition](redirect3/Game.lean). In a second instance the label identifies the entire sampled key. Every draw then gives a full key match, so no mixture of metered ideal readers can satisfy the proposed comparison when the ideal bound plus Δ is below one. I checked this inequality for two ideal spend rows and a budget of `2⁹⁶`.

These examples disprove the inference from the public batch interface and correct extraction alone. The symbolic acceptance predicate differs from PIN-5 byte verification. Whether the implemented wallet can produce the required observations is a separate question.

## The reduction

I changed the [classification of a loss](extract8/Campaign.lean) at the point where a submitted nullifier agrees with a protected note. If the payment repeats a wallet delivery, the original comparisons of origins, salts and nullifier inputs suffice. For a fresh payment, the reader either supplies a different input with the same nullifier or recovers the protected input. Only the second case needs an account key comparison.

For each submission I retain the candidate only when the tape is ready, the verifier accepts and the offer is fresh. The reader indexes the sampled log once and processes the actual offers. In the [two-offer instance](extract8/Accepted.lean) I proved equality of this event with a match on the secret key in the selected ledger entry. The joint theorem covers arbitrary `k` with the original ledger binding and all eight metering premises. The collision searches still inspect the original inputs. I charge failure of readiness through the existing simulation bound.

Draw the keys and the simulator tape independently. Charge the probability of any zero key by `h/p¹⁰` under the original law, without conditioning on success. For a fixed supported tape, call a returned prefix *listed* if every ideal permutation on the same account prefixes places the candidate somewhere in the ideal list. A listed match implies an ideal match for every permutation, so [the ideal probability](extract7/Routing.lean) covers all listed matches together.

For an unlisted candidate `a` in slot `i` and account `j`, subtract `a` from the first six limbs of account `j` in the key vector `x`, leaving all other coordinates unchanged. Write the result as

    Fᵢⱼ(x) = x − padⱼ(a).

The candidate can depend on the entire execution. If this map is injective on the non-aborting vectors with an unlisted answer in slot `i` for each supported tape, each match maps to a different vector with six prescribed zero coordinates. At most a fraction `1/p⁶` of all vectors can match. I proved the [count](extract8/Counting.lean) by inserting an arbitrary six-limb value in the cleared positions and proving that the enlarged domain still embeds in the key space. Summing over the `kh` pairs and averaging over the tape gives Δ. The condition allows key-dependent answers. For example, when the candidate is twice the account prefix the difference is the negative of the prefix, which determines the prefix uniquely.

For arbitrary strategies, fix an ordering of key vectors before sampling. Charge the [exceptional event](extract8/Excess.lean) once if the sampled vector has an earlier vector with the same value of `Fᵢⱼ` for any pair, with both vectors in the stated domain on the same tape. Define ε as the probability of this event. The comparison includes every difference, including nonzero differences. On the remaining executions the map is injective for each pair. The definition still compares possible executions, but the probability counts each sampled execution at most once, independent of how many other packets exist.

This change concerns the reduction alone. No client has to test injectivity, enumerate keys or reject a payment. The extractor consumes the original log and offers, so the additional operational cost is zero in the model. The next step is to bound ε uniformly for the implemented initial observations, wallet replies and adaptive oracle log, or to couple the selected candidates directly to the metered ideal reader and charge the probability that the coupling fails. A bound on the number of distinct packets would impose a restriction on the client.

## Campaign figures

I used `h = k = n = m = 2²⁰` for the accounts, submissions, wallet requests and ideal spend rows. I set the external read count and work budget to `r = Q = 2⁹⁶` and recomputed the [auxiliary allowance](b3model/grid.py) for this submission count. The earlier [joint table](JOINT3.md) used `k = 2⁴⁰`. With the [extended operation count](joint3/MeteredExt.lean) including writes and public serialisation, the analytical allowances are

    s = Q + 1124n
    u = 3,248,488,448
    W = 8769s + 141981181480k + k(18334n + 3)
    t = Q + u + W = 694,830,985,250,098,409,742,224,369,647,616
    d = h + 5m
    K = (2dt + 1 + kh)/p⁶.

Here K is the ideal reader bound. The two occurrences of `kh/p⁶` cover the ideal list and the unlisted real candidates respectively. I retained the [recovery error](b3model/Bounds.lean) A and the privacy distance D. For the two linear collision assumptions at level M, all eight searches remain below their caps at this budget. The combined bound is

    A = D(n,Q) + 1369ns/2²⁵⁶ + s·factor·659/(1000·2¹³³) + (binom(s,2) + s(s+1))/2²⁵⁶
    J(M,ε) = D(n,r) + min(1, A + K + Δ + ε + (8t + 87)/2ᴹ).

The [sampling factor](campaign/evaluate.py) accounts for the challenge distribution. The algebra and hash terms already count the shared reads. The routing comparison adds no further factor of Q. The first D covers simulation in recovery, while the outer D bounds the separate transcript test.

I proved `2⁻¹⁴⁶ < Δ < 2⁻¹⁴⁵` and [upper bounds for both totals](extract8/Figures.lean) in Lean. The following estimates are rounded from [exact rational calculations](extract8/figures.tsv). The last column divides the bound by Q before taking the negative base-two logarithm.

| Quantity | Upper bound, rounded | −log₂ bound | Work-normalised bits |
|---|---:|---:|---:|
| Δ | 1.12103877 × 10⁻⁴⁴ | 145.999999996 | |
| K | 8.91417476 × 10⁻¹⁷ | 53.316676368 | |
| A | 4.79485615 × 10⁻¹² | 37.601649605 | 133.601649605 |
| A + K + Δ | 4.79494529 × 10⁻¹² | 37.601622784 | 133.601622784 |
| J(128,0) | 1.63354028 × 10⁻⁵ | 15.901638449 | 111.901638449 |
| J(155,0) | 4.91665349 × 10⁻¹² | 37.565460456 | 133.565460456 |

For general ε the joint bound increases by at most ε. I have no useful uniform numerical upper bound for ε on PIN-5, so the last two rows are conditional. The level M is an assumption and the normalisation describes a single work budget.

More than 128 bits of classical security without grinding still requires the disclosure comparison, adaptive replay and readiness, full-log authentication, complete ledger and metering evidence, justification of the Poseidon2 assumptions and SHA-256 birthday term, and correspondence with the [pinned implementation](V2-PIN-5.md). I changed no on-chain code and made no new CU measurement. Verification and pool settlement must fit in one transaction within 1,300,000 CU after staging.

## Reproduction

On branch `v2-128-extract8` the source revision is `3704f76055d`. I measured 38 passes from the PIN-5 gate and verified the three translation digests against [the manifest](pin5/pin5-lean.sha256). With Lean 4.36.0-rc2 I measured 34.16 seconds summed over the final successful checks of 14 files, including 21.59 seconds for the nine new files. Peak RSS was 5,063,408 KiB and swaps were zero. All 50 [axiom reports](extract8/axioms.tsv), including 33 for the new files, contain only propositional extensionality, classical choice and quotient soundness.

Run `bash docs/v2-128/pin_check5.sh .` from the repository root first. From `docs/v2-128` run `python3 -B extract8/figures.py --check`. On BUILD_HOST copy `extract6`, `extract7` and `extract8` into a fresh Lake workspace with an empty private `lib`. Put the verified PIN-5 dependencies of [EXTRACT6](EXTRACT6.md) on `LEAN_PATH` read-only. Run the modules in [receipt order](extract8/lean.tsv) with one worker per scope, a 6 GiB high threshold, an 8 GiB maximum and swap disabled.

```sh
set -eu
tail -n +2 extract8/lean.tsv | cut -f1 | while read -r module
do
    bash "${module%.*}/one.sh" "$module"
done
```
