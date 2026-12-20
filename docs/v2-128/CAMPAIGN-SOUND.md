# Soundness across a campaign of V2 payments

I proved a bound on the probability that any accepted payment in an adaptive campaign lacks an extractable witness. At 2<sup>96</sup> SHA-256 calls and 2<sup>20</sup> honest proofs the bound is about 4.795 × 10<sup>−12</sup>. This gives 37.60 bits of probability and 133.60 bits after normalising by the number of calls. The same bound holds for one submission and for 2<sup>40</sup> submissions within that budget.

A change of withdrawal destination can preserve the spend witness. For the event that includes such redirects, I proved a bound with a separate term for redirects that admit extraction and fall outside the stated Poseidon2 games. The distinction affects what can be concluded about a payment after someone has seen its proof.

## The experiment

Fix a family of honest public payments with valid witnesses in the V2 geometry and the honest arithmetic and masking data required by [the privacy theorem](lean436/Priv/P14/Measure.lean#L2440). An adaptive client receives the full responses to its requests for honest proofs. It can interleave these requests with calls to one SHA-256 random oracle and choose each next request using everything it has received. Write n for the number of honest requests, up to 2<sup>20</sup>, and k for the number of submissions. The theorem takes exact client lengths n and Q. Unused oracle slots can repeat a query. The client can select the same payment more than once.

Q includes preprocessing, all attacker queries, verification of all submissions and any other calls to that oracle outside honest proof generation. For submission i charge the actual number cᵢ of calls, including calls before a rejection. The [analytical verifier count](proof128.py#L122-L127) is at most 245 transcript calls, 63 leaves and 367 + 367 + 327 parents. Thus a sufficient allocation is

    outside + Σᵢ cᵢ ≤ outside + 1369k ≤ Q.

Other work that uses the oracle, including pool calls, belongs in the outside allowance. I proved the allocation inequality given the limits on cᵢ. A trace of the complete compiled transaction would be needed to certify those limits for that path.

The observed data consist of the client's query and answer log together with the indices of the honest payments it requested. An offer specifies the payment, envelope, proof bytes, claims, scan order and stopping counters. Acceptance requires validation and an ordered record of the verifier reads with the V2 scaled leaves and checks. The k offers under test can be arbitrary functions of the final observed data. This permits retrospective selection and repetition. The observation omits the client's private output and the bodies of honest responses, which can influence later queries.

Call an offer fresh if its public bytes differ from those of every requested payment. For equal public bytes I proved that the original witness satisfies the accepted relation. Settlement rules for spending a note twice are separate. A redirect in the theorem is a fresh accepted offer satisfying a specified predicate relative to some requested payment. One example keeps the nullifier and changes the withdrawal destination.

## What extraction means

In [the main theorem](campaign/Campaign.lean), `V2.Campaign.sound`, one supported simulation tape must reproduce the whole observation. On that tape the same algorithm must recover valid spend witnesses for **every** batch of at most k fresh accepted offers. This universal condition includes batches selected after seeing the trace. For each such batch the algorithm indexes the raw byte log once and replays the transcripts. It takes the offers and the simulated log as inputs. It does not need a supplied grouping of the log or a list of transcript digests.

Write E for failure of this condition or of the original witness check on a repeat, and R for a redirect. The theorem also compares distributions. For any test of the observed data, its probability in the real experiment is at most its probability in the simulation restricted to successful extraction and no redirect, plus the stated loss. This gives simulation extractability. Finding a compatible tape efficiently from the real client's log alone is a different problem.

With M = 2<sup>256</sup>, let L be the [campaign privacy bound](lean436/Priv/P14/Measure.lean#L2440) evaluated at (n, Q, 0, 0), since Q already includes verification. Write G for the event of a recorded violation of the assumed semantic games on the simulation tape. The formal premise is an upper bound P on its probability. Let Δ be the simulated probability of successful batch extraction and a redirect outside G. I obtained

    s = Q + 1124n
    H = factor × 659 / (1000 × 2¹³³)
    J(s) = (3s² + s) / (2M)
    A = L + 1369ns/M + sH + J(s)
    B = A + P
    Pr[E] ≤ min(1, A)
    Pr[E ∪ R] ≤ min(1, B + Δ).

Here 1 ≤ factor < 1 + 2<sup>−95</sup>. The [interactive analysis](BCHLINK.md) gives the 0.7 × 2<sup>−133</sup> limit. In the adaptive reduction I used the finer bound H per registered read from [forward refinement](REFINE8.md). The initial absorption fixes the normalised payment before later challenges. I applied the reduction once to all these registrations, including those for different payments. Charging the same tests again at submission time would duplicate them.

In the [simulation](campaign/Simulation.lean) at most 1,124 disclosed Merkle reads per honest proof enter the pure oracle log. The coupling and the 245 transcript points per proof contribute the term 1369ns/M. The global charge J comprises s(s−1)/2 pairs and s(s+1) early guesses, each divided by M. A competing state producer must be eligible under the transcript parser. I proved that the same clean log already separates these producers. This removes the extra all-pairs charge from the earlier [simulation argument](lean436/Priv/P16/SimSound.lean). No independence between attempts enters either calculation.

## Work and semantic assumptions

I proved a cost of at most 5,912s + 99,014,419,355j operations for [extracting j accepted payments](campaign/Batch.lean) with j ≤ k. This includes indexing the bytes and replaying the transcripts. The units come from the Cost3 arithmetic and memory model. Let U cover all remaining work, including preprocessing, the adversary, simulation, verification, history generation and comparison, and any bookkeeping outside that model. For p = 2<sup>31</sup> − 1 the [five fixed Poseidon2 assumptions](PROOF128.md#L221-L243) give the following candidate P for a reduction satisfying their conditions.

    t = U + 5912s + 99014419355k
    D = p¹⁰,    C = t(t−1)/2,    b = p¹⁴/(p²⁴−t)
    P = min(1, (9C + 7t)b + ht(1/(D−t) + 1/(p¹⁴−t) + b))    for 0 ≤ h ≤ t < D.

Use P = 1 for t ≥ D. The first term covers note, owner and nullifier collisions and the specified path collision or zero target. The last term covers h independent uniform owner keys exposed only through their public digests and functions of those digests. The theorem accepts a predicate G with the stated probability bound. Instantiating it with actual violations requires the corresponding reductions, an authentic indexed history and a work bound. SHA-256 call counts alone do not bound U.

## Numerical results

I used n = 2<sup>20</sup> throughout and chose U = 3840Q following the example in [PROOF128](PROOF128.md#L272). I allowed h = 2<sup>20</sup> additional unexposed targets. These are illustrative allowances independent of the number of honest proofs. The entries give −log₂ of each indicated quantity. The final column gives −log₂(min(1, B)/Q). I used exact fractions for all sums and comparisons and rounded only the logarithms.

| log₂ Q | log₂ k | J | P | A | B before capping | B capped | Normalised |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0 | 127.415037 | 153.327110 | 69.601650 | 69.601650 | 69.601650 | 133.601650 |
| 64 | 20 | 127.415037 | 153.327109 | 69.601650 | 69.601650 | 69.601650 | 133.601650 |
| 64 | 40 | 127.415037 | 151.961639 | 69.601650 | 69.601650 | 69.601650 | 133.601650 |
| 96 | 0 | 63.415037 | 89.327110 | 37.601650 | 37.601650 | 37.601650 | 133.601650 |
| 96 | 20 | 63.415037 | 89.327110 | 37.601650 | 37.601650 | 37.601650 | 133.601650 |
| 96 | 40 | 63.415037 | 89.327110 | 37.601650 | 37.601650 | 37.601650 | 133.601650 |
| 128 | 0 | −0.584963 | 25.327110 | −0.604635 | −0.604635 | 0 | 128 |
| 128 | 20 | −0.584963 | 25.327110 | −0.604635 | −0.604635 | 0 | 128 |
| 128 | 40 | −0.584963 | 25.327110 | −0.604635 | −0.604635 | 0 | 128 |

For positive s the birthday term exceeds sH when 3s + 1 > 2MH, near log₂ s = 121.81. It exceeds all other terms of B combined in exactly the last three rows. There J alone is about 1.5. The normalised 128 follows from dividing a probability bound of one by Q. Before capping, the normalised value is 127.395365 bits.

The table excludes Δ. With only Δ ≤ 1 the full redirect bound is one in all nine cases, giving zero probability bits and the uninformative normalised figures 64, 96 and 128 respectively.

## Joint premises and limits

I instantiated the premises together in [Checks.lean](campaign/Checks.lean) with the V2 withdrawal of 100 and fee of 37, its arithmetic trace, the concrete V2 field encoding, packing and geometry, and the real scaled layout. At n = k = 2<sup>20</sup> and Q = 2<sup>96</sup> the client reads an honest response, constructs the initial absorption for a changed destination, repeats the query after another request and continues adaptively. The remaining calls and offers are arbitrary. I proved the full allocation fits, the original witness remains valid after changing the destination, the public bytes differ and A ≤ B < 2<sup>−37</sup>.

For this consistency check I used the empty event of recorded game violations, so every extracted redirect stays in Δ. This supplies a joint instance of the formal premises without assuming a successful semantic reduction. The [public withdrawal check](refine/rev/check_fixture.py) separately reproduced the ordered request digest, 86 state producers, 104 distinct coin reservations, both folds and the 33 semantic lanes. I have no Lean proof of positive probability of an accepting run in this instance or of a nonempty semantic game with the intended reduction.

For the [translated verifier](campaign/Forward.lean) I separately proved the bound QH + J(Q) for failure to extract any batch of matching successful calls on a pure logged oracle. This uses validated payments, matching public bytes and statements, and successful reservations of 64 and 60 elements preserving the empty vector. It uses the same global failure event. Applying it to real verification interleaved with honest payments requires a connection from those executions to ordered acceptance on the client's log. In particular, the simulation can answer from programmed points, whereas the forward argument uses a clean lift of the pure log.

Target not yet established. [The owner preimage assumption](PROOF128.md#L221) excludes a previous proof or a disclosed nullifier from the targeted key. To bound Δ for those keys requires an authorisation argument that allows these disclosures. A complete result also needs the reduction to the five games within the stated work allowance, the interleaved execution connection, and the [remaining implementation obligations](V2-PIN.md) for the prover, entropy, runtime and settlement. I made no change to the one-transaction design and measured no new compute-unit costs.

## Where this comes from

I used V2-PIN-1, verifier ELF `86bd5702` and translation `d43f8547`. The formal sources are on `v2-128-campaign` at `26f6c0fa222`. I used the Cost3 byte extractor from `v2-128-xcost3` at `df723a1a58d`. The [input hashes](campaign/inputs.tsv) identify the direct imports and additional cost modules. The [full statements](campaign/statements.txt) use `pp.all`. The [axiom results](campaign/axioms.tsv) for the main theorem and joint instance contain only propositional extensionality, classical choice and quotient soundness. The translated result additionally uses three host hash declarations and two allocation declarations.

I compiled the eight [individual targets](campaign/runs.tsv) sequentially with Lean 4.36.0-rc2. Their recorded wall times total 33.62 seconds. The highest measured peak RSS was 4,560,988 KiB, with zero swaps and exit status zero for each target. Each scope had MemoryHigh = 6 GiB, MemoryMax = 8 GiB and MemorySwapMax = 0.

Run the following commands from the repository root. The [grid](campaign/grid.csv) includes a SHA-256 digest of each exact B, encoded as the reduced numerator and denominator in lower-case hexadecimal separated by a slash.

    python3 -B docs/v2-128/campaign/evaluate.py --check
    python3 -B docs/v2-128/campaign/evaluate.py --exact
    python3 -B docs/v2-128/refine/rev/check_fixture.py

For a focused replay use [replay.sh](campaign/replay.sh) from an empty build directory. Set LEAN_BIN_DIR to the pinned toolchain bin directory and AENEAS_LEAN to the prepared Lean backend. Set BCHLINK, FORWARD, COST, COST2, PRIV, COST3 and COST2REF to the corresponding prepared cache roots containing src and lib. The script regenerates the transfer argument from the pinned P16 source, checks the hashes and compares the statements and axioms. Use `bash "$REPO/docs/v2-128/campaign/replay.sh" --check` to verify the local sources and arithmetic without invoking Lean.
