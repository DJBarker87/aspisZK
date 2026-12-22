# Payment encodings and the last 900 proof bytes

I obtained a privacy bound of \(R+\varepsilon\) for the translated driver with reservations, where \(R<2^{-130.24}\). I used the empty initial ledger and the [campaign of COUPLING7](COUPLING7.md), with at most \(2^{20}\) payments, \(2^{96}\) external queries and two further allowances of \(2^{20}\) each. I proved that \(R+3\cdot2^{-130}<2^{-128}\). This gives a sufficient upper limit for the probability of a discrepancy.

In the [comparison](coupling8/ComposeCoupled.lean#L59) I used valid payment traces, the library specifications for reversing a 32-bit word and testing a result for an error, and a finite oracle table covering the experiment. I derived the two shared point tables of lengths 1,024 and 256 and used the pinned fingerprints. I allowed the two attempts to differ on the event below.

The [remaining probability](coupling8/Attempts8.lean#L60) is the probability of at least one discrepancy in a live attempt of a reached payment, averaged over the key law. I exclude samples on which the model marks a private sampling failure or the wallet repeats a reservation. For a rejection I compare the translated return with `Rejected`, and for a failed scan I compare it with `Transcript`. For a publication I require a successful return and compare the prefix and the result of two translated computations on reconstructed inputs. I proved [equivalence to the original discrepancy](coupling8/Assembled8.lean#L92) on each sample.

## From a payment to the replay buffer

For every valid model withdrawal or transfer I [constructed a translated statement and trace](coupling8/Builder8.lean). I recovered each witness cell in logical order. The two payment encoders use different tags and differ at the recipient field. I checked [both variants](coupling8/Payment8.lean) and the [two 848-byte tree states](coupling8/Trees8.lean). The translated public encoder returns exactly the 2,037 model bytes, so hashing its result gives the statement component of the reservation key.

For a live winning attempt, split the 65,372 publication bytes after byte counts 64,472 and 64,952. In the first part the final folding frame occupies the half-open interval \([10392,12952)\). I proved [the frame identity](coupling8/Final8.lean) by grouping 640 field words into 64 groups of ten. I then applied the [translated field decoder](coupling8/Read8.lean#L71) to every group. Thus I recovered the first input vector of the certificate loop from any matching prefix. I used no recorded coefficients.

For the second vector I [identified the two weight sums](coupling8/Dual8.lean). In the query sum the prover starts at the first lane in each group of four. Two applications of \(x\mapsto 2x^2-1\) give the same coordinate for all four lanes. Since the low two bits of \(4j\) vanish, the eight-bit evaluation at index \(4j\) equals the six-bit evaluation at index \(j\) on that coordinate. In the relation sum I interchanged the eight weights and sixteen positions and retained both fold factors. These identities apply to every position below 64 and use the serialised query order.

I checked the 80-byte encoding of the two model claims and [the seven triples of oracle inputs](coupling8/Calls8.lean), one for the claims and one for each subsequent round. On the reconstructed inputs the [translated certificate loop](coupling8/Certificate8.lean) gives the six 80-byte frames. For all 21 model indices the [translated geometry calculation](coupling8/Suffix8.lean#L46) gives the five inverse words per index, totalling 420 bytes. These are separate calls to the decoder, certificate loop and geometry routine.

## Rank and stopping

Write \(v_j\) for the 119 raw observations at row \(j\), and \(B\) for the balanced span. Let \(h\) be the dimension of the span of the first 35 coordinates of the raw vectors and \(d\) the number of distinct query nodes. The other 84 coordinates repeat four values for each distinct node. I [factored the raw vectors](coupling8/Rank8.lean#L25) through a space of dimension \(h+4d\). Consequently balanced rank at least \(h+4d\) implies \(v_{1023}\in B\). With 20 distinct nodes, for example, balanced rank 115 suffices.

At every rank I proved that \(v_{1023}\notin B\) if and only if some linear functional takes value one on every inactive raw vector and zero on every active one. In one direction I took the quotient by \(B\) and chose a functional taking value one on the image of \(v_{1023}\). In the other direction the functional vanishes on every balanced generator. If no such functional exists and every free column passes the balanced test, I [proved membership for every unrestricted trace](coupling8/Guard8.lean#L32). Given a successful circle draw and scan and the basis and joint tests, the model then publishes.

## Query order and open obligations

For fixed payment, coins and oracle, I proved that there is [exactly one model log](coupling8/Events8.lean) satisfying the local equations for all tree vertices and all 245 transcript slots per attempt. This includes skipped events and rejected attempts. I used only the earlier replies needed for each [tree and transcript body](coupling8/Schedule8.lean). The leaves of the second commitment use replies before slot 13 and those of the folded commitment use replies before slot 200. I also proved that [projecting the journal](coupling8/ComposeCoupled.lean#L52) gives the same client law for any supplied internal logging lists with the same execution function.

Target not yet established. I have no bound on \(\varepsilon\) and found no non-negligible counterexample. The [wallet builder](wallet/src/local_payment_v2.rs#L370) constructs the trace and statement before calling the [R3 driver](pin8/client.rs#L29). The pinned prover translation takes these as arguments at line 39737. I still need to identify the wallet outputs with the constructed inputs, derive the actual prefix, challenges, query order and claims at the replay call, and establish the translated stopping decisions. For the remaining rank case I have to exclude or bound the inactive indicator functional at balanced rank below \(h+4d\). The actual Rust body order, execution map, settlement calls, pool interleaving and common query budget also remain to be established. The [overall objective](README.md) above 128 bits of classical security without grinding requires the concrete hash bounds, the shared campaign analysis and correspondence with compiled verification and settlement including pool operations in one transaction within 1,300,000 CU after staging. I made no on-chain changes or CU measurements.

## Reproduction and trust

I checked the on-chain V2-PIN-5 and client V2-PIN-5R3 gates. The proof source revision on `v2-128-coupling8` is `9784f0b5580`. I used Lean 4.36.0-rc2 on BUILD_HOST and one scope at a time with 6 GiB high watermark, 8 GiB maximum and swap disabled. The [82 retained checks](coupling8/runs.tsv) all exited zero, with 299.18 seconds of summed wall time, peak process RSS 5,666,676 KiB and zero swaps. After two kernel timeouts on the transcript calculation, I proved a separate congruence for the packet with an abstract body function. The final check took 2.75 seconds. I recorded [selected development failures and replacements](coupling8/diagnostics.tsv).

Of the [323 axiom reports](coupling8/axioms.tsv), those for public encoding, trace recovery, field decoding, certificate arithmetic, rank, model log uniqueness and the numerical inequality use only `propext`, `Classical.choice` and `Quot.sound`. The geometry calculation also uses the external result test. The comparison mentions 33 translated external declarations, and the journal projection mentions three additional Solana hash declarations. No report includes `sorryAx`.

Use the [PROVER9 environment](PROVER9.md#reproduction) and matching PIN-5 objects on a case-sensitive filesystem. Set `FRESH` to a new absolute directory. The [script](coupling8/check.sh) stages the pinned sources, writes to its own object directory and checks the source digests against the receipts.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
V2=$PWD/docs/v2-128
mkdir "${FRESH:?}"
cd "$FRESH"
bash "$V2/coupling8/check.sh"
```
