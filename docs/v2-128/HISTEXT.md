# Recovery and checkpoint history for a B3 campaign

I proved a conditional bound for a campaign of \(n=2^{20}\) requests and \(k=2^{40}\) offers with a caller budget of \(Q=2^{96}\). A client may keep the last proof reply and use it directly in any offer. Outside the failure event, one simulation tape accounts for all accepted offers and every spend in the ledger refers to an occupied commitment at a published checkpoint. This includes spends before the campaign.

I kept [V2Model.B3.Together.joint96](joint/Limits.lean) and proved [V2Model.B3.Hist.joint96](histext/Joint.lean) for the extended model. In both statements I bound the sum of a real failure probability and the absolute difference in the acceptance probabilities of any randomised binary test on the real and simulated transcripts. The test sees the offers in both experiments. The separate bounds on failure to recover witnesses and on distinguishing advantage remain \(\min(1,A)\) and \(D(n,r)\), respectively, for \(r\le Q\) external reads.

| Part of the statement | Before | After | Effect on the joint bound |
|---|---|---|---|
| Recovery | Supply a batch extractor, its correctness on good tapes and the exceptional probability. | Supply the recorded verifier checks, their transfer to the shared log and the comparison of views. I derive one vector of rows, its cost and the exceptional probability. | Keep \(A\) once and add the extraction allowance to the work of each search. |
| History | Supply distinct deposit positions, prior spends and distinct markers. There is no test of the historical source. | Supply a run of the append, checkpoint and spend rules. I derive prefix roots and uniqueness, and require authentication on the same tape as recovery. | Add three history searches for the whole ledger. |
| Replies | Offers depend on the initial view, query log, requested indices and disclosures. | Allow the final client state as a further argument. Compare the joint distribution including that state. | No extra privacy or recovery term. |
| Routing | Require equality of the projected laws for every test. | Require a one-sided comparison for one prefix match event. | Add the comparison error \(\epsilon\) once. |

## From a reply to the accepted rows

In the [submission rule](histext/Adaptive.lean) the client can retain all previous results, including failures, in its final state. I attach this state to each recorded request after the interaction. Erasing the labels preserves the requested notes and the inventory. At least one request is necessary to recover the label this way. Ignoring the new argument recovers the old offers.

In a [one-request example](histext/Checks.lean) I forward the proof bytes of the last reply. A failed request and a reply containing one byte give different offers with identical old arguments. This separates the two interfaces as functions. I proved the privacy comparison for the example without assuming both replies occur or pass verification. The client chooses queries and requests adaptively and produces the indexed list of offers at the end. The model supplies no intervening feedback from settlement.

I use the [sampled interaction](b3couple/Interface.lean) for privacy. For recovery, put \(s_r=r+1124n\). For each key vector and each event on the labelled view, I require that its simulated probability be at most its replay probability plus \(1124ns_r/2^{256}\). The replay must have \(n\) requests on supported tapes. Exact equality of the labelled laws suffices for both requirements, as I proved by counting requests in the [simulated dialogue](histext/Entries.lean). Equality on the old view alone is insufficient. An arbitrary random final state need not be reproducible on the finite replay tape.

I proved the remaining transcript collision bound \(245ns_r/2^{256}\) for the [tape simulator](histext/Oracle.lean). After fixing the simulator coins, I apply the shared random oracle estimate once to the padded byte log, with the prefix reader fixed before the oracle draws. I use the proved proximity estimate in [XCOST3](XCOST3.md). On a separated log outside the transcript collision event, every fresh acceptance must transfer to a recorded script with readable coins, a successful parse, the opening nodes, query order and coverage, the [ordered verifier tests and their registration](histext/Online.lean). From these conditions I derive the authenticated paths and a solution of the algebraic equations on the completed leaves.

The [batch solver](histext/Batch.lean) indexes the log once and replays each offer against that index, including rejected offers. On the good event the recovered rows satisfy the 31 B3 lane equations and the [138 enabled-link implications](b3model/Paths.lean) for every fresh acceptance. I used the scaled decoder and the [D1 solver](D1SOUND.md) through solution readout. I establish validity from the equations. A candidate outside the good event carries no validity guarantee.

For an accepted replay I use the first requested payment with matching public bytes. Public validation and equality of the normalised statements justify using its saved rows. Only the ledger construction needs that private menu. The candidate list for routing uses the public solver. For each accepted index I proved agreement of the ledger entry with the public payment, input key, input salt and both output salts of the selected rows. The existence proof for the remaining spend fields uses classical choice.

## What a checkpoint authenticates

I start the [pool model](histext/Checkpoint.lean) with eight empty lanes and an empty archive. An append adds one pair to a lane below capacity. A deposit needs a positive value, the prescribed salt and the current position. A checkpoint publishes the root and the number of prior appends. A spend needs a valid witness, a matching publication and a nullifier absent from the earlier spends.

By induction, each publication remains the root of the corresponding prefix after any later appends. Each append strictly increases the length of its lane, so the [deposit positions are distinct](histext/Ledger.lean). The local nullifier check implies uniqueness across the ledger. I require the spend list to consist of the previous entries followed by the entries for exactly the accepted indices in settlement order. The journal can depend on the simulation tape. The earlier [pool interface](b3model/Pool.lean) chose deposits and slots from the keys and view alone. Matching the journal to the actual pool history is therefore essential.

For each spend I reconstruct the [sibling path](histext/Tree.lean) from its checkpoint. Above the slot bit, the low twenty bits give the pair index and the next three give the lane, in little-endian order. Folding the historical leaf with these siblings gives the published root. If the submitted leaf digest differs, the two paths contain a node collision with computed children. If the digests agree at an unused position, the submitted pair gives a preimage of zero. At a used position, different pairs give a witnessed pair collision.

In the remaining case I identify an [earlier append](histext/History.lean) in the named prefix, the pair, the selected commitment and its occupancy. A change note of value zero can occupy a slot in this model. Authentication concerns commitment equality. Equality of every private opening with the originating note requires a further binding argument. I proved [inclusion of the old failure event](histext/Reduction.lean) on the extended view with this ledger. The same supporting tape must now account for every historical source as well as the earlier conservation, authorisation, settlement and single-consumption conclusions in [JOINT](JOINT.md).

## Work and probability

Following [XCOST](XCOST.md) and the [shared-index cost analysis](REFEREE-XCOST.md), I charge for one byte index and \(k\) solves. Write \(s=Q+1124n\). The solver costs at most \(5912s+99014419355k\) model operations. For [replay selection](histext/Select.lean) I allow two reads and a comparison per byte of each 2,037-byte public string, one index read per request and two reads per offer. The additional allowance is \(k(6112n+2)\). I proved the following upper bounds.

| Off-chain calculation | Model operations |
|---|---:|
| Solver on every tape | 468396896893198269258311244185600 |
| Solver and selection on supported tapes, \(W\) | 468396896900244925496667316158464 |

I reserve one unit per model operation in each reduction. The [work records](model4/ReductionWork.lean) count SHA-256 compression blocks and width-24 permutations. Each execution must admit a record with caller cost at most \(Q\), separate auxiliary cost and batch calls bounded by that sample's solver cost plus the selection allowance. I derive a uniform batch allowance of \(W\). This conversion is a premise about the recorded primitive calls. The operation count assumes serialised inputs and excludes allocation, memory writes and the construction of a full executable spend witness. It gives neither elapsed time nor Solana CU.

Let \(u=3036n+62k=68172904398848\) be the [FRONT allowance](FRONT.md) for the original searches, and let \(v\) be the auxiliary allowance for each history search. Put \(t_0=Q+u\), \(t=t_0+W\) and \(b=Q+v+W\). I use the [JOINT definitions](JOINT.md#additive-bound) of the privacy term \(D\) and the sampling factor \(f\). With \(p=2^{31}-1\), \(h=m=n\) and \(d=h+5m\), the terms are

    A       = D(n,Q) + 1369ns/2^256 + sf·659/(1000·2^133) + (binom(s,2) + s(s+1))/2^256
    K(x)    = (2dx + 1 + kh)/p^6
    P_M(x)  = 2C_M(x+4) + 3C_M(x+6)
    H_M(x)  = C_M(x+52) + C_M(x+6) + C_M(x+3)
    Before  = D(n,Q) + min(1, A + K(t₀) + P_M(t₀))
    After   = D(n,Q) + min(1, A + K(t) + P_M(t) + ε + H_M(b))

I model SHA-256 as a shared [public random oracle](https://doi.org/10.1145/168588.168596). For the fixed [Poseidon2 construction](https://eprint.iacr.org/2023/323) I assume \(C_M(x)=\min(1,(x/2^M)^2)\) below \(2^{128}\) calls and use 1 thereafter. I apply the [bounded search formulation](fgred/Reduction.lean) separately to two nullifier comparisons, one D1 salt collision and two commitment opening comparisons. The final checks take four calls for each nullifier comparison and six for each other comparison.

For history I assume the same curve separately for the two-path event, [witnessed pair collision and witnessed zero preimage](b3model/Pair.lean). Checking two paths costs at most \(2(2+1+23)=52\) calls, including the note and pair on each side. Checking two pairs costs six and checking one pair against zero costs three. Each search covers the full history and its record must pay for constructing the candidates, including the historical paths. I used a union bound without independence. The [generic scales](PROOF128.md#poseidon2-assumptions-and-generic-bounds) do not justify these fixed-permutation curves.

For [routing](histext/Routing.lean), a full key match implies a match on the six projected limbs. I applied the [ideal permutation list estimate](d1route/Owner.lean) to each weighted experiment. I need only that the probability of a prefix match in the fixed model be at most its ideal probability plus \(\epsilon\). The earlier exact law implies this with zero error at the same work budget. I proved that the exact law cannot follow from the candidate type alone. With one key, one row, one candidate and budget 100, the type permits returning a private input, giving success one while the ideal bound is smaller. This example concerns the interface. For the actual public solver the comparison remains a cryptographic assumption.

## Numerical illustration

I took \(v=u\) and \(\epsilon=0\) for the [exact fraction calculations](histext/figures.tsv). Both choices are conditional. The history budget would need a justified implementation of the searches. Recomputing a full tree for every payment could exceed that allowance. The final column records [Lean inequalities](histext/Checks.lean) for the formula. I rounded the calculated columns to the nearest displayed digit.

| Level \(M\) | Previous bound | History contribution | Revised bound | Proved upper bound |
|---|---:|---:|---:|---:|
| 128 | 4.79485643 × 10⁻¹² | 5.68613662 × 10⁻¹² | 1.99579472 × 10⁻¹¹ | 2.743000000 × 2⁻³⁷ |
| 155 | 4.79485616 × 10⁻¹² | 3.15643990 × 10⁻²⁸ | 4.79491625 × 10⁻¹² | 0.659008280 × 2⁻³⁷ |

Charging extraction raises the key term from \(1.01644\times10^{-20}\) to \(6.01021\times10^{-17}\). At level 128 the five original searches now contribute \(9.47689\times10^{-12}\). At level 155 the largest term is the algebraic estimate of \(4.79486\times10^{-12}\). These are bounds for a fixed campaign.

## Scope and remaining obligations

Target not yet established. More than 128 bits of classical security without grinding still requires resolving the SHA-256 birthday limit and justifying the fixed-permutation bounds and routing comparison. The ideal readers, causal wallet routes, candidate projections and complete execution records remain to be constructed. The model requires independent uniform keys and fresh masters, valid normalised menu rows for every key, the labelled replay comparison, public validation and transfer of fresh acceptances to the registered tests. In particular, the [B3 copy equations](B3MODEL.md) still need a concrete registration in the D1 ordered test framework.

I used the [PIN-4](V2-PIN-4.md) D1 byte reader with the [B3 occupancy model](V2-PIN-5.md). I checked in Lean that the imported magic prefix contains ASPIS5F4 and differs from the ASPIS5F5 prefix. This leaves acceptance of the candidate bytes open. A concrete pool refinement must match the archive cuts to published account sequences, validate the earlier spends, implement the local marker and append rules, identify settled slots and establish both directions of wallet registration. Custody, compiler and runtime correspondence and the single transaction limit of 1,300,000 CU for verification and settlement including pool operations after staging remain implementation obligations. I made no CU measurement.

## Reproduction

On branch `v2-128-histext` I compiled the [manifest](histext/sources.sha256) at source revision `4f39c5fa66b547b3b8ce2711a437bb4fd62ba78a` with Lean 4.36.0-rc2 using the cached [joint library](joint/sources.sha256) and its dependencies. The 14 [individual checks](histext/checks.tsv) exited zero with no warnings. I measured 33.58 seconds of summed wall time, 4,963,452 KiB peak RSS and zero swaps. The 60 [axiom reports](histext/axioms.tsv) contain only propext, Classical.choice and Quot.sound or no axioms. I recorded the [hashes](histext/results.txt) alongside the checks.

The PIN-4 and PIN-5 gates passed 35/35 and 38/38 respectively. Run both gates and verify the numerical calculation at the repository root.

```sh
bash docs/v2-128/pin_check4.sh .
bash docs/v2-128/pin_check5.sh .
python3 -B docs/v2-128/histext/figures.py --check
```

In a fresh Linux Lake workspace with the pinned libraries on LEAN_PATH, copy the Lean sources to `src/histext` and place the manifest, [one.sh](d1sound/one.sh) and [receipts.py](b3couple/receipts.py) at the workspace root. Each target runs in its own scope with a 6 GiB high threshold, an 8 GiB limit and zero swap.

```sh
set -eu
export LEAN_PATH="$PWD/lib:$LEAN_PATH"
sha256sum -c sources.sha256
while read -r digest path; do
    target=${path#src/}
    bash one.sh "${target%.lean}"
done < sources.sha256
python3 -B receipts.py 4f39c5fa66b547b3b8ce2711a437bb4fd62ba78a
```
