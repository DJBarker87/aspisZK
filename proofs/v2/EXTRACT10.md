# Owner preimages under adaptive disclosure

I proved a conditional bound of Z + h(α + β) for a match against any of h protected owner digests. Here Z bounds the probability of a zero key, α bounds single-target preimage success and β bounds single-key pseudorandom function (PRF) advantage. At Q = 2⁹⁶ and h = 2²⁰, assigning level 155 to both games gives **120.9014 work-normalised bits** for the combined bound. At level 128 the failure bound reaches 1. Both figures fall below 128 bits.

This calculation supersedes the owner assumption and estimates in [EXTRACT9](EXTRACT9.md). I kept the [fresh-match event](extract9/Preimage.lean). On a ready tape the verifier must accept a submission whose payment and envelope differ from every wallet delivery. The recovered input must match a protected owner digest or a protected serial. The probability ε covers at least one match in k submissions. The recovery error includes failures of readiness.

## Two single-key games

Write X for the ten-word keys over the field of order p = 2³¹ − 1. A wallet samples h keys independently and uniformly from X. Let H be the [owner hash](redirect2/OwnerGame.lean), a fixed function from X to X. In the preimage game the challenger samples x uniformly and gives the algorithm H(x). The algorithm returns one word vector a and wins when H(a) = H(x). This is [Rogaway and Shrimpton, Definition 1](https://www.cs.ucdavis.edu/~rogaway/papers/relates.pdf#page=8) with a singleton public hash family and the uniform field-vector input law. The secret wallet key is the input message.

To answer queries about the same secret x, I define a single function Fₓ with four input forms. Each reply belongs to X.

| Input | PIN-5 reply |
|---|---|
| Owner | H(x) |
| Serial, salt s | [Nullifier](redirect/Opening.lean) of x and s |
| Change, salt s | [D1](fgred/Ledger.lean) with role false on x and s |
| Recipient, salt s | D1 with role true on x and s |

The PRF challenger supplies either Fₓ for one uniform x or a uniform function on the tagged domain. The algorithm may choose each input after earlier replies and returns a bit. I bound the absolute difference of the two acceptance probabilities by β, following [Bellare and Rogaway, Definition 4.6](https://www.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf#page=65). The tags describe the existing calls. I changed no permutation input.

The [game definitions](extract10/Games.lean) quantify over bounded programs. In [Tagged.lean](extract10/Tagged.lean) I proved that the ideal distribution is uniform over all functions on the tagged domain and that the preimage experiment averages independently over the input and private coins. The PRF assumption concerns the **entire** keyed family, including the common nullifier state from which the wallet derives both salts. Separate marginal PRF bounds would leave the correlations unaccounted for. Neither paper supplies a numerical bound for this PIN-5 family. Single-target Pre alone gives the simulator no way to compute the real serial for an unknown x.

## Reduction

Fix the simulator tape and an account j. Sample the other keys as in the wallet and route only account j to the challenge oracle. The algorithm evaluates every other account locally. Swapping an independent uniform key into slot j preserves the product law, even when two keys coincide. In the real PRF experiment the program therefore sees the original replies throughout the dialogue.

The program reads all k candidate keys and returns the first whose owner digest equals the challenged digest y. If no candidate matches, the program returns zero. The distinguisher tests H(a) = y, so the fallback can only increase its acceptance probability. Replacing the challenge oracle by a random function costs at most β. The replacement gives a uniform y and a separate random table R indexed by salt and role. The preimage solver supplies the challenge as y and reads R from private coins. Repeated inputs return the same word vector, including when a later salt depends on an earlier reply.

A uniform y need not have the distribution of H(x). For each successful pair (y,R) the map

    (y,R) ↦ (a(y,R),R)

is injective because applying H to the first component recovers y. The image consists of successful random-input Pre draws. Both sample spaces have the same size, so ideal success is at most α. In [Games.lean](extract10/Games.lean) I proved the per-account bound α + β and summed over j. The factor h applies to both terms. Testing the whole list costs work proportional to k.

I averaged over the independent tape and charged Z = h/p¹⁰ under the original key law. If an extracted serial input equals the protected input, the keys agree. Distinct inputs with the same serial give a collision. In the [campaign theorem](extract10/Campaign.lean) I used the existing classification and the [public reconstruction](extract9/Disclosure.lean) of the dialogue. In the [joint theorem](extract10/Joint.lean) I charged the serial search once across the two events. The earlier ideal six-word count K cancels algebraically in the call to [totalFresh](extract8/Campaign.lean), because the new reduction already covers the full owner digest.

## Work and scope

I replaced the free owner execution predicate with an [instruction interpreter](extract10/Machine.lean) in [CostM](lean436/Cost/Monad.lean). For each supported independent tape, the witness must give one finite instruction list before seeing any wallet keys. The program starts with zero memory, can select addresses and accounts from earlier results, and must reproduce every recovered key on every good key vector. Missing answers may be represented by zero. The instruction list also has to fit the caller, auxiliary and [extended extraction](joint3/MeteredExt.lean) allowances on every vector. The cost is independent of the oracle replies, so the same budget holds for the ideal simulation.

For b instructions, c side queries and P charged permutations, I proved a body charge of 128b + 1024c + P. I set 128 units per instruction for the bounded operands, reads, addressing, comparison and store. I reserved 1024 more per side query for a private table with 312-bit addresses, including lookup, insertion and ten random words. Each owner evaluation adds one permutation, each serial two and each salt three. Repeated queries pay again. I reserved 16h + 64k + 64 for the public constants, output addresses, list search, target and final check. These are model prices. The [example](extract10/Example.lean) costs 6,029 units for seven instructions, five side calls and thirteen permutation charges. I proved the second serial uses the earlier change salt, and the repeated first serial agrees. A zero body budget permits only the initial zero contents.

The owner reduction now requires a bounded program for the public computation. I have not compiled the arbitrary wallet, client and replay functions into this instruction set or proved that the previous work allowance covers that compilation. The other eight searches retain their existing MeteredRun premises. The example covers the disclosure sequence alone.

## Conditional estimates

I set h = k = n = m = 2²⁰ and r = Q = 2⁹⁶. Here n counts wallet requests, m counts wallet rows in the earlier estimate and r counts external reads. The new reduction charges calls directly and needs no separate row cap. With [the earlier auxiliary allowance](b3model/grid.py) I used

    s = Q + 1124n
    W = 8769s + 141981181480k + k(18334n + 3)
    t = Q + 3248488448 + W = 694830985250098409742224369647616
    v = t + 16h + 64k + 64 = t + 83886144
    L(M,w) = min(1,w/2ᴹ) for w < 2¹²⁸, and 1 otherwise.

For the numerical comparison I assumed α and β each at most L(M,v). I retained the same [linear curves](joint/Bound.lean) for the collision searches. Let D be the [transcript distance bound](b3model/Bounds.lean) and A the recovery bound, including simulation. At this budget A ≤ 4.794856150 × 10⁻¹² and D(n,r) ≤ 6.209003840 × 10⁻⁴⁰. The eight searches add two four-call terms, four six-call terms, a 52-call term and a three-call term. All lie below the work cap.

    B = Z + 2h L(M,v)
    ε ≤ E = min(1, B + L(M,t+4))
    F = min(1, A + B + (8t + 87)/2ᴹ)
    J = D(n,r) + F

F bounds campaign failure. J bounds the sum of failure probability and a separate transcript distinguishing advantage, so J can exceed 1. I rounded the probabilities and signed logarithms upwards from [exact fractions](extract10/figures.tsv).

| Estimate | M | E | J | log₂(J/Q), upper |
|---|---:|---:|---:|---:|
| Pre and PRF | 128 | 1 | 1 + D(n,r) | −95.999999999 |
| Pre and PRF | 155 | 3.190508936 × 10⁻⁸ | 3.190999071 × 10⁻⁸ | −120.901416570 |
| Earlier formula with h restored | 128 | 1 | 1 + D(n,r) | −95.999999999 |
| Earlier formula with h restored | 155 | 1.595255238 × 10⁻⁸ | 1.595745373 × 10⁻⁸ | −121.901194295 |

For the last two rows I substituted B = Z + (2(h+5m)t + 1 + kh)/p⁶ + h L(M,t+k). This comparison isolates the missing factor in EXTRACT9 and omits the cost of justifying the disclosures. In [Figures.lean](extract10/Figures.lean) I proved the first two rows' bounds on E and J, including saturation at 128 and J > Q/2¹²⁸ at 155. The normalisation −log₂(J/Q) describes this budget. A loose upper bound on failure gives no corresponding lower bound on actual failure.

The numerical curves for the fixed Poseidon2 functions and SHA-256 binding still require justification. The general wallet and metered programs, adaptive readiness, authenticated replay log, ledger completeness and binding, and correspondence with [PIN-5](V2-PIN-5.md) remain open. Verification and settlement must fit in one transaction within 1,300,000 CU after staging, without grinding. I made no on-chain change or CU measurement.

## Reproduction

The initial PIN-5 gate passed 38 of 38 checks. I verified the three translation hashes against [the manifest](pin5/pin5-lean.sha256). At source revision `17c05809b64`, all [17 focused checks](extract10/lean.tsv) passed in 39.77 seconds summed wall time, including 15.80 seconds for the seven new files. Peak RSS was 5,066,024 KiB with zero swaps. The [65 axiom reports](extract10/axioms.tsv) list only subsets of `propext`, `Classical.choice` and `Quot.sound`.

Run `bash docs/v2-128/pin_check5.sh .` from the repository root and `python3 -B extract10/figures.py --check` from this directory. On BUILD_HOST stage the source directories in the receipt table in a fresh Lean 4.36.0-rc2 Lake workspace. Start with an empty private lib directory and add verified PIN-5 [EXTRACT6 dependencies](EXTRACT6.md) read-only to LEAN_PATH. Each script runs a single file in a separate scope with 6 GiB high, 8 GiB maximum and zero swap allowance.

```sh
set -eu
tail -n +2 extract10/lean.tsv | cut -f1 | while read -r module
do
    bash "${module%.*}/one.sh" "$module"
done
```
