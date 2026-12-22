# Reservations in the joint wallet experiment

I proved that the chance of repeating a reserved seed in at most \(2^{20}\) requests from an empty ledger is below \(2^{-211}\), including retries. I counted earlier reservations for other statements as well. The wallet can keep its duplicate check. I charged this event once in the privacy comparison.

For the monitored payment model I obtained a distance below \(2^{-130.24}\) from the simulator, including this charge. For the translated wallet I obtained a bound of \(R+\varepsilon\), where \(R<2^{-130.24}\) and \(\varepsilon\) is the probability of a discrepancy in a reached attempt outside the two failure events. I have no numerical bound on \(\varepsilon\).

## One table for all requests

I used the sequential wallet and successful durable reservations of [COUPLING6](COUPLING6.md). Fix the menu, client and initial file before sampling. The file contains distinct pairs and has \(h\) distinct seeds. I draw independent uniform masters and one uniform table containing the model keys and all possible retry inputs. The client can choose the next payment after seeing earlier replies. If earlier requests used this same table, include them in the campaign unless the conditional law of the remaining table is known.

For \(n\) requests, allocate all eight attempt slots per request, even after the client or prover stops. Write \(N=2^{256}\), \(m=8n\) and \((a)_m\) for the falling factorial, with value zero when \(m>a\). The exact probability that **some allocated slot** repeats a seed or hits the initial set is

\[
B(h,m)=1-\frac{(N-h)_m}{N^m}\leq\frac{mh+\binom m2}{N}.
\]

To prove the [joint law](coupling7/RetryLaw.lean#L90), I first fixed the masters. If two coincide, both the actual experiment and the comparison with independent retry draws already have a repetition. Otherwise the \(7n\) retry keys are distinct, since the master and the one-byte index can be recovered from each key. Projection of the uniform table onto these keys gives independent uniform words. I then applied the [injection count](coupling6/Birthday.lean) and proved the [upper bound](coupling7/Charge.lean) by induction. For the empty file and \(m=2^{23}\) the upper bound is \(2^{-211}-2^{-234}\).

I [followed the ledger](coupling7/LedgerLaw.lean#L40) through each reached prefix, including the first terminal attempt. Up to the first repeated seed the wallet takes the same branches as the driver. Thus a reached repetition implies a repetition among the allocated slots. The upper bound also applies to the [distance between wallet and driver](coupling7/Branch7.lean#L91), assuming successful creation of the two shared point tables.

I [restated RefinesUntilFailure](coupling7/Monitor7.lean#L47) with a mark for either a private sampling failure in the model or a reached seed repetition. On an unmarked sample the client law must agree. Testing for the mark gives a [bound on its probability](coupling7/Failure7.lean#L49) from the same comparison with the simulator. At the budgets of \(2^{20}\) payments, \(2^{96}\) external queries and two further allowances of \(2^{20}\) each, let \(L\) be the [previous model bound](COUPLING3.md#privacy-calculation). I used \(R=L+2^{-211}\) and proved [the integer-power inequality](coupling7/ComposeCoupled.lean#L25)

\[
64(2^{130}R)^{25}\leq64(846/1000)^{25}<1.
\]

## Witnesses, observations and publication

For a well-formed physical trace satisfying the payment relation, I [constructed a witness](coupling7/Witness7.lean) by clearing free cells and balancing the last row. This preserves every payment lane and copy equation. The translated noise loop overwrites those free cells and recomputes the balance, so the raw and cleaned inputs give [identical field values](coupling7/NoiseWitness.lean) in all 27 columns and 1,024 rows. I derived the [8,246 noise draws](coupling7/Draw7.lean) from the live expansion and the tag seed.

The order of the field draws matters for a fixed table. For example, the first constant in the selected mask uses row 1 of the third column. Reading position \(2366+270\) directly would use row 588. I [extended the coordinate assignment to a permutation](coupling7/FieldOrder.lean) and [matched the values](coupling7/FieldValues.lean) at the 2,366 spare and 280 selected positions, preserving the availability test on all 3,072 draws.

I proved [membership for every normalised witness](coupling7/Lower7.lean#L89) whenever all 27 free column ranks equal the balanced rank. For each column, replace each raw observation vector on an inactive row by its difference from the vector at row 1,023. The sum of the inactive witness entries is zero, so this replacement preserves the observation. Equality of dimensions then identifies the balanced span with the free span. This argument works at every passing rank. I also proved that the [permutation of the 21 query nodes](coupling7/Publish7.lean) preserves the [raw, balanced and free column ranks](coupling7/RankOrder.lean).

For each live publication in the model I [recovered the earlier log at every event](coupling7/Clock7.lean) and proved that disclosure preserves every encoded byte, including the paths through all three trees. The [replay input](coupling7/Replay7.lean) has 64,472 bytes, followed by 480 certificate bytes and 420 bytes of inverse hints. Each opened leaf ends in its 32-byte salt and each of the 21 indices is below \(2^{21}\).

## The remaining comparison

I used the translated fingerprints and [checked the context encoding](coupling7/Context7.lean). After the initial statement hash and a successful reservation, the attempt hashes the statement again. In the pinned prover translation at lines 39759–39824 the next four inputs correspond to private slots 1, 4, 2 and 3. This order differs from numerical slot order on every sample. The same four inputs give the corresponding four answers under the shared table. I used this order in the [composition](coupling7/ComposeCoupled.lean#L157). A duplicate reservation retains the retry query, if any, and issues no body queries.

The [journal](coupling7/Log7.lean) retains the ledger, client queries, statement reads, retry and body calls, and the [settlement verifier calls](coupling7/Settlement7.lean). The verifier replay uses the SHA specification and termination of the supplied calls. For privacy I project to the sampled key, the client's recorded queries, requests and result, and an execution function of that record. The internal log stays private.

In the composition I replaced the global coupling premise by an explicit error term. I [characterised the discrepancy](coupling7/Live7.lean) on the adaptive model path. Outside both marks, a live attempt must return the required rejection, the transcript error on scan failure, or success with the entire specified byte vector. The probability that any of these comparisons fails, averaged over the key law, is \(\varepsilon\). The [numerical wallet corollary](coupling7/ComposeCoupled.lean#L127) still assumes these branch and byte equalities.

Target not yet established. I still need to derive the public fields, 2,037 encoded bytes and trace validity from the wallet builder, and identify the translated replay buffer, preparation, arithmetic and certificate with the model values. The model also tests equality with the unrestricted raw rank. For passing lower ranks I have yet to place the raw vector at row 1,023 in the balanced span as required by [the rank criterion](coupling5/LowerRank.lean). The remaining body queries are parameters, as are the execution and settlement call maps. The complete translated order, pool interleaving and common budget remain open. I found no non-negligible counterexample to privacy. The overall target above 128 bits of classical security without grinding also requires the concrete hash bounds, shared campaign analysis and correspondence with compiled verification and settlement including pool operations in one transaction within 1,300,000 CU after staging. I made no on-chain changes or CU measurements.

## Reproduction and trust

I checked V2-PIN-5 and V2-PIN-5R3 on branch `v2-128-coupling7`. The Lean source revision is `00cabd53f6d`. I ran [46 focused checks](coupling7/runs.tsv) with Lean 4.36.0-rc2 on BUILD_HOST using one 6 GiB high, 8 GiB maximum scope at a time with swap disabled. All successful targets exited zero in 120.80 seconds of summed wall time with peak process RSS 5,304,028 KiB and zero swaps. An earlier witness check reached its elaboration limit after 48.23 seconds at 4,796,552 KiB. I used the checked edge and lane congruences to avoid reducing the copy pattern. The resulting check took 2.57 seconds.

I recorded [153 axiom reports](coupling7/axioms.tsv). For the joint count, witness arithmetic, normalised membership, model publication and numerical inequality Lean reported only `propext`, `Classical.choice` and `Quot.sound`. The wallet comparison also uses 33 translated external declarations. The logged composition includes three further Solana hash declarations. No report includes `sorryAx`.

Use the [PROVER9 environment](PROVER9.md#reproduction) with matching PIN-5 objects and a new absolute directory on a case-sensitive filesystem. The [script](coupling7/check.sh) writes its own objects and reads the cache through `LEAN_PATH`.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
V2=$PWD/docs/v2-128
mkdir "${FRESH:?}"
cd "$FRESH"
bash "$V2/coupling7/check.sh"
```
