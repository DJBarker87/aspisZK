# Adaptive routing for the PIN-5 reader

I proved a one-sided comparison for adaptive submissions in Lean. The attacker can choose the next query after seeing the previous answers, and choose the offers after seeing the wallet disclosures and final response. The probability loss depends on how many different inputs to the batch reader can arise as the account keys vary. In the [two-payment example](extract7/Example.lean) I proved a loss of at most `1/p¹⁰ + 2/p⁶`, where `p = 2³¹ − 1`. The number of queries and offers alone gives no comparable small estimate in the unrestricted game.

## What the comparison counts

Draw `h` independent ten-limb account keys uniformly over M31 and draw the simulation tape independently. The wallet aborts if any key is zero. I charged the full abort probability, at most `h/p¹⁰`, without conditioning on success. I proved [equality for one account](extract7/Fresh.lean). The first six limbs of each account remain jointly uniform under the original draw.

For a fixed tape, vary all the keys. At each view the [public reader](extract7/Adaptive.lean) indexes the corresponding oracle log and processes the complete vector of `k` offers. The reader can return a candidate even on a rejected offer, so I include every returned candidate. For each fresh, accepted offer on a ready tape I proved that the candidate consists of the secret key and salt of the corresponding ledger entry. I used the equality between the saved row selector and the batch result on a fresh offer, followed by the B3 row constraints.

The routing event occurs if a candidate and an honest account agree on their first six limbs. In the ideal experiment the reader sees the public outputs from the same account prefixes under a uniformly random permutation. Call an input to the batch reader *covered* at a given key vector if, for every permutation, the ideal reader lists every returned candidate prefix. The position in the list can depend on the permutation. Count distinct pairs of a log and an offer vector for which coverage fails at some non-aborting key vector. Let `L` be the maximum count over tapes. The count involves no test for agreement with the secret key.

On a covered input, a match persists for every ideal permutation. On the remaining inputs I collect at most `Lk` additional candidates before sampling the keys, by taking the union over possible key vectors at the fixed tape. For each candidate the probability of a match with any account is at most `h/p⁶`. Averaging over tapes gives the [comparison](extract7/Routing.lean)

    Pr[real prefix match] ≤ Pr[ideal prefix match] + h/p¹⁰ + Lkh/p⁶.

The ideal term remains in the inequality. Independence is required between the original keys and tape. The actual log, disclosures, offers and candidates may depend on the keys. The enumeration defines a probability bound and adds no search to the extractor.

For `r` oracle queries, `n` wallet requests and `k` offers, suppose the complete reader input can be reconstructed at each fixed tape from at most `b` choices per query, `a` per wallet reply and `s` per offer. I proved `L ≤ bʳaⁿsᵏ` under this encoding hypothesis. The reconstruction must include any information from the initial view. In particular, a single reply can disclose many bits. Without a bound on the possibilities, even a single disclosure can make the estimate exceed one.

For a metered ideal reader with `m` spend rows, put `d = h + 5m`. Write `Q` for the work budget before extraction and `u` for auxiliary work. In the [count bound](extract7/Counts.lean) I used the existing extended reserve and the ideal-reader bound. With natural-number subtraction the result for a full key match is

    t = Q + u + 8769(Q + 1124n) + 141981181480k + k(18334n + 3)
    Pr[full key match] ≤ (2d(t − d) + 2d² + 1 + kh + Lkh)/p⁶ + h/p¹⁰.

The reserve is an analytical allowance. The earlier batch operation count excludes memory writes and public serialisation.

## Two adaptive branches

The wallet transfers 600 from 1,000 and pays 37 in fees. The next withdrawal spends the occupied second slot of the transfer, withdraws 250 from 363 and pays another 37, leaving 76. I proved both B3 spend relations for every account key. The client queries byte zero, repeats the query on a zero reply and otherwise queries byte one. A repeat returns the cached answer. The client requests both payments and selects a submission according to the second oracle answer and a limb of the disclosed withdrawal nullifier.

The selected slot contains the recorded transfer or withdrawal. The other slot has empty proof bytes. I proved that the selected offer passes the model verifier on the recorded 2,517-entry exchange and that the pinned reader returns a candidate on the corresponding 1,762-entry log. For every account, two supported tapes give different second queries, ordinary submissions, labelled submissions, solver logs and answer vectors. The [interpolation argument](extract7/Selected.lean) establishes the existence of an answer for any enumeration of the fibres. Identifying the answer with the recorded witness requires the equations below.

The first ideal guess is the transfer candidate and the second is a public serial prefix. I proved `L ≤ 1` because only the withdrawal input can remain uncovered. The additive gap is below `2⁻¹⁸⁴`. Including the ideal term at the example's reader budget of `2⁶⁰` gives an upper bound below `2⁻¹²¹` for this event.

The example retains the two oracle answers in the client label. For acceptance I supplied the recorded exchange separately from the client's two queries. I have not proved that the exchange and the selected log arise jointly from the running simulator. The recorded offers are public fixtures, independent of the sampled wallet apart from the branch selection.

## Privacy and the ledger

In the [joint theorem](extract7/Joint.lean) I construct the routing comparison from the ideal reader, its budget and the count above. For a wallet request, a [link](extract7/Privacy.lean) requires a supported tape with the identical labelled view and an accepted offer for which the ledger selector returns that request. The selector takes the first byte match. The privacy transcript projects the input salt, change salt and optional recipient salt from the replay entry. I proved equality for every possible link, including when several tapes give the same view. An unmatched request still has a delivery, so I decode its saved wallet rows as a B3 entry. Fresh attacker offers have no matching wallet delivery.

I proved pointwise equality with the original privacy transcript, including the ordered disclosures and final offers. The joint bound therefore retains the original privacy distance. The joint theorem still requires the journal, completeness, comparison of view laws, replay inputs, security assumptions and metering receipts.

## The authenticated subset

For the same pinned batch and spend conclusion as [the earlier result](extract6/Chain.lean), I replaced agreement with a short log and coherence across every successful fibre by a [check on the selected fibres](extract7/Subset.lean). Replay must reach the recorded first root. The reader must select 256 successful fibres, the three leaf encodings at each selected index must be canonical and the recorded coefficients must satisfy all 108 equations at each index. The indices come from the reader's scan. Identifying the indices can still require inspecting earlier failures. No equation is required on an unselected success.

I proved the check for both short logs with the explicit scan beginning at fibres 0 through 255. For the complete recordings and the pinned enumeration, the selected-subset check remains open. SHA-256 recomputation and the correspondence between the packed archives and the model logs also remain external to Lean.

## Scope and reproduction

Target not yet established. More than 128 bits of classical security without grinding requires a useful uniform routing loss for the implemented disclosures, adaptive replay and readiness, the full-log checks, eight metered reductions, the SHA-256 birthday and Poseidon2 assumptions, and the remaining [implementation and settlement obligations](REFEREE-EXTRACT6.md). Verification and settlement must fit in one transaction within 1,300,000 CU after staging. I changed no on-chain code and made no new CU measurements.

The [PIN-5 gate](pin_check5.sh) passed 38 of 38 checks. I checked the [translation hashes](pin5/pin5-lean.sha256) before loading the PIN-5 dependencies. I compiled the files at revision `58e2b93322f` on branch `v2-128-extract7` with Lean 4.36.0-rc2. I measured 316.88 seconds summed across 22 successful single-file checks, peak RSS 5,648,340 KiB and zero swaps. The nine new files accounted for 22.76 seconds. Of the 35 new [axiom reports](extract7/axioms.tsv), 30 list only propositional extensionality, classical choice and quotient soundness. Five also depend on native evaluation of the recorded fixture checks or the distinction between the two log heads.

Run `bash docs/v2-128/pin_check5.sh .` from the repository root first. In a fresh Lake workspace on BUILD_HOST, copy the two source directories from `docs/v2-128` and put the verified PIN-5 dependencies of [EXTRACT6](EXTRACT6.md#reproduction-and-trust) on `LEAN_PATH` read-only. Start with an empty private object directory. In [table order](extract7/lean.tsv) run `bash extract6/one.sh MODULE` for the dependencies and [`bash extract7/one.sh MODULE`](extract7/one.sh) for the new files. Each command runs a single Lean process with one worker in a scope with a 6 GiB high threshold, an 8 GiB maximum and no swap.
