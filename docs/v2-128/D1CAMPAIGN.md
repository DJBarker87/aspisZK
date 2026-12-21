# Soundness across D1 payments and submissions

For the [PIN-4 candidate](V2-PIN-4.md) I proved a joint probability bound for one adaptive client making 2²⁰ honest payment requests and submitting 2⁴⁰ offers against a shared SHA-256 history. With Q = 2⁹⁶ units of caller work, the probability of a recovery failure, an unauthorised redirect or a ledger failure is less than 0.659000014 · 2⁻³⁷ under the hypotheses below. Writing the probability as ε, I proved in Lean that (ε/Q)⁵ < 2⁻⁶⁶⁸. This gives more than 133.6 work-normalised bits at this budget, without grinding. SHA-256 binding remains at the 128-bit birthday scale.

## What counts as a failure

The client may choose each hash request or payment after seeing the preceding replies, including proof results and recipient deliveries. The client selects the offers from the recorded view. The pool records prior spends and the accepted offers it settles in order. Rejected offers can consume work. A successful verification alone need not lead to settlement.

I require a single simulator tape consistent with the view. For every accepted offer I require a witness satisfying the [141-link D1 payment equations](d1sound/Links.lean). For a public statement matching a requested payment I take the honest witness. For a fresh statement the extractor reads the shared log. In D1 the wallet derives the change salt and, on transfer, the recipient salt from the same final nullifier state under separate domain words. I use the [D1 extraction result](D1SOUND.md) for both roles and charge a salt collision even if both outputs came from the same transfer.

An accepted offer that matches a protected nullifier or input commitment must reproduce the public bytes of an instruction the wallet authorised for the same note origin. A client who requests two different instructions for one origin can match either. Comparing against every requested instruction adds at most the probability of conflicting requests. The wallet checks the required nonzero sentinel words across the menu before the dialogue. The safety probability averages over all keys and excludes refusal. Counting refusal as failure adds at most the probability of refusal. In either extension I cap the result at one.

On the same tape I require valid deposits and spends, nonempty created commitments and distinct salts for distinct origins. I also retain the [earlier campaign](WORK.md) test of a supplied claim that two different created notes share a nullifier. The claimant supplies both notes and both keys. If the salts differ, a successful claim gives two distinct inputs with the same nullifier. This test concerns a reported pair. The salt condition covers the whole ledger.

For double spending I require that **no two settled entries consume the same input commitment**, including entries from the prior history. The pool must enforce distinct public nullifiers through its markers. If two entries had the same key and salt, determinism would give the same nullifier. If their key or salt differed, equal input commitments would give two different openings of the same digest. I proved that [a scan of every settled input](d1campaign/Settlement.lean) returns a valid pair in the latter case. The scan hashes each opening once, at three permutations per entry, then compares stored digests. The reduction includes pairs of spends outside the wallet registry.

## Work and extraction

I charge one unit per width-24 Poseidon2 permutation or SHA-256 compression block. A complete request of b bytes costs 1 + floor((b + 8)/64) blocks. Q covers preprocessing, retries, repeated queries, verifier prefixes and pool calls, including rejected submissions. The model treats SHA-256 on complete byte strings as a random oracle. The caller log records inputs and replies in order. The simulation has a separate record on the same model of the dialogue. Given its projection onto the simulated requests, I proved that every reduction receipt preserves the same r requests and that r ≤ Q. The simulator can programme transcript replies and add up to 1,124 tree requests per honest proof. Its padded pure log has length r + 1124n.

Write n for honest requests, k for submission slots, h for account keys and m for the spend rows of the [ideal routing model](D1ROUTE.md). Put s = Q + 1124n. I proved the following bound for batch extraction on every tape, including failed runs.

    operations ≤ 5912s + 99014419355k

At n = h = m = 2²⁰, k = 2⁴⁰ and Q = 2⁹⁶ the ceiling is 468,396,896,893,198,269,258,311,244,185,600 model operations (log₂ ≈ 108.529431). I count primitive calls separately. The extractor allowance of 57k permutations has log₂ ≈ 45.832890. Neither cost is a probability, and neither increases Q.

For the [metered reductions](RUNSMETER.md) I used a deposit allowance D = 8n, target allowance T = 3n and at most k + T settled entries including prior history. The following ceilings are conditional on the upstream records. The setup and target allowances are estimates for a wallet.

| Work outside Q | Ceiling | Units |
|---|---:|---:|
| Simulated proofs | 2972n | 3,116,367,872 |
| Batch extraction | 57k | 62,672,162,783,232 |
| Setup including path traversal | 3D + h + 6n | 32,505,856 |
| Nullifier table | 2(T + k) | 2,199,029,547,008 |
| Opening table | 3(k + T) | 3,298,544,320,512 |
| Common allowance u | Sum | 68,172,885,524,480 |

Each reduction runs on the same sample and has a separate receipt. The settlement scan fits the opening allowance because the ledger has at most k + T entries. The duplicate claim requires no further table after setup. The final test costs up to four permutations for a nullifier pair and six for a salt or opening pair. Ordinary list comparisons can take quadratic time. The model-operation bound above covers the extractor only.

## Probability calculation

Put p = 2³¹ − 1, M = 2²⁵⁶, t = Q + u and d = h + 5m. The joint calculation requires d ≤ t and t + 6 < 2¹²⁸. For the privacy distance P I use [the 8,246-cell formula](model/Hypotheses.lean#L106-L123) with both additional query allowances zero and the [D1 masking certificates](D1SOUND.md#masking-and-privacy). The caller budget already includes verifier and pool requests.

    a = ceil(M/p⁵)/M
    c = a/(1 − pa)
    ρ = max(1, (ap⁵)⁵⁸, (c(p⁵−p))³) · 659/(1000 · 2¹³³)
    A = P(n,Q) + 1369ns/M + sρ + binom(s,2)/M + s(s+1)/M

For a single submission the [fifteen STARK tests](lean436/Sound/Charges.lean) sum to the following exact charge, with x, y and z the [three list bounds](lean436/Sound/Query.lean#L33-L35).

    R = binom(25487,21)/binom(2097152,21) + 152009a + (469 · 3724² + 14 · 469 + 29x + y + z)a² + 109746(1024c)³

I calculated −log₂ R = 133.546340971 per submission and −log₂ ρ = 133.601649630 per read. Counting one submission as one unit would give log₂(k/(kR)) = −log₂ R. In the shared history each read can initiate at most one challenge group. I charge sρ once for all the offers. Adding kR would charge verifier reads twice. For the [adaptive birthday calculation](d1campaign/Shared.lean) a repeated request consumes a slot and returns the cached digest, so only a fresh request can cause a new collision. The term s(s+1)/M covers guesses of marked digest fields.

The D1 key term bounds recovery of any wallet key among the extracted candidates. Under the projected ideal-permutation law I count exclusions for the private rows and comparisons of all k candidate prefixes with all h key prefixes. This replaces the static owner inversion term in the earlier campaign. Adding a separate owner inversion term would count the same recovery event twice.

    K = (2d(t−d) + 2d² + 1 + kh)/p⁶ = (2dt + 1 + kh)/p⁶
    b(v) = p¹⁴/(p²⁴ − v)
    N(v) = min(1, (2 binom(v,2) + v)b(v))
    S(v) = min(1, (9 binom(v,2) + 2v)b(v))
    F = min(1, A + K + 2N(t+4) + S(t+6) + 2B(t+6))

I assume the nullifier curve N, the D1 salt curve S and an opening binding curve B for the specified reductions. The two N terms cover redirect and the supplied duplicate claim. The two B terms cover unauthorised consumption of a registered commitment and reuse of a settled input. I applied the simulation inequality to the union before bounding these events, so recovery and the key comparison each enter once. The Lean result at Q = 2⁹⁶ requires B(t+6) ≤ 2⁻¹¹⁵. For the numerical example I set B = S.

### Calculated values at Q = 2⁹⁶

I evaluated the probabilities as exact fractions. For a term X the work column gives log₂(Q/X), rounded to six decimals. I cap the two individual SHA-256 figures at 128 and retain their exact probabilities in the sum. At s = 2¹²⁸ the birthday term is (2¹²⁸ − 1)/2¹²⁹ and the marked-field term already exceeds one.

| Term | −log₂ probability bound | Reported work bits |
|---|---:|---:|
| Privacy distance P | 130.242762 | 226.242762 |
| Transcript programming | 129.581093 | 225.581093 |
| Shared STARK charge sρ | 37.601650 | 133.601650 |
| SHA-256 birthday | 65.000000 | 128 |
| SHA-256 marked fields | 64.000000 | 128 |
| Recovery A | 37.601650 | 133.601650 |
| Ideal permutation exclusions (2dt + 1)/p⁶ | 66.415037 | 162.415037 |
| Key comparisons kh/p⁶ | 126.000000 | 222.000000 |
| Key recovery K | 66.415037 | 162.415037 |
| Each nullifier term N | 118.000000 | 214.000000 |
| Salt term S | 115.830075 | 211.830075 |
| Each illustrative opening term B | 115.830075 | 211.830075 |
| Joint bound F | 37.601650 | 133.601650 |

The [exact-fraction grid](d1campaign/grid.csv) gives 133.601649602 work-normalised bits at Q = 2⁹⁶ and 128.375957610 at Q = 2¹²⁷. The recovery formula has a positive floor even at Q = 0 because the simulator still answers honest requests. Evaluating the joint formula there gives about 2^(−103.467046) with undefined work normalisation. This is an arithmetic comparison because the routed meter must also cover the private rows. At Q = 2¹²⁸ − u − 7 the probability bound has reached one. These figures describe the bound at specified budgets.

## Remaining obligations

Target not yet established. More than 128 classical bits without grinding remains open because of the SHA-256 birthday scale and the assumptions about the fixed Poseidon2 permutation, including the projected law and binding curves. Applying the model to payments requires a uniform wallet instance with fresh seeds, masking and the actual refusal law, authenticated prior spends, complete registry and settlement records, and enforcement of the pool markers. The caller and simulator need complete primitive logs, including the provenance of any precomputed values and the reported claim. The target count alone cannot bound path lengths, and a private transfer can cost eight setup permutations before path reconstruction. The [PIN-4 translations](V2-PIN-4.md) still require correspondence with the model, SBF compiler and Solana runtime for verification and settlement in one transaction within 1,300,000 CU after proof staging.

## Reproduction

On branch `v2-128-d1campaign` at Lean source revision `cb54bf238e0`, the general theorem is [campaign](d1campaign/Joint.lean) and the numerical application is [campaign96](d1campaign/Audit.lean). The D1 workspace retains the earlier Lean namespace for the specialised payment relation. I matched the 43 staged D1 source hashes and the seven RUNSMETER sources against the cache used for the focused compiles.

PIN-4 passed 35/35. I measured the five successful [single-file compiles](d1campaign/checks.tsv) at 19.36 seconds total wall time, 4,741,324 KiB peak individual RSS, zero swaps and exit status zero throughout. The [27 axiom reports](d1campaign/axioms.tsv) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. I made no new CU measurement.

Run `bash docs/v2-128/pin_check4.sh .` from the repository root. From `docs/v2-128`, use a fresh Linux Lake workspace with the [RUNSMETER cache](RUNSMETER.md#reproduction), Lean 4.36.0-rc2 and the workspace library first in `LEAN_PATH`. The runner starts a separate user scope per file with 6 GiB memory high, 8 GiB maximum and no swap.

```sh
set -eu
mkdir -p "$WORK/src/d1campaign"
cp d1campaign/*.lean "$WORK/src/d1campaign/"
cp d1sound/one.sh "$WORK/"
for name in Settlement Joint Bounds Shared Audit
do
  (cd "$WORK" && bash one.sh "d1campaign/$name")
done
python3 -B d1campaign/receipts.py "$WORK/logs" cb54bf238e0
python3 -B d1campaign/grid.py --check
```
