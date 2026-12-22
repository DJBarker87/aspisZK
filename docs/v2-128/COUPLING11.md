# Privacy with the balanced rank test

Target not yet established. I proved a privacy bound below \(2^{-201}\) for the independent reports of up to \(2^{20}\) adaptively chosen payments. I used the balanced rank test on both sides of the comparison. For the wallet with a shared hash oracle I obtained the following [bound for a fixed binary observer](coupling11/Wallet11.lean).

\[
\operatorname{Adv}_{\rm wallet}\le R+\varepsilon_{\rm rank}+\varepsilon_{\rm stop}+\varepsilon_{\rm bytes}+\delta_{\rm PRF}+\delta_{\rm rng}.
\]

Here \(R\le620901/10^{45}+2^{-211}\). I use the [three disjoint failure events](coupling9/Mass9.lean) of [COUPLING10](COUPLING10.md), the empty reservation ledger, eight attempts per payment and at most \(2^{96}\) external queries. The observer sees the retained key and the public client output. The internal hash history and the final pool state lie outside this projection.

If the three failure probabilities together are at most \(3\cdot2^{-130}\), the first four terms total at most \(2.824952908\cdot10^{-39}\), rounded upwards. This leaves about \(1.138\cdot10^{-40}\) for the two computational terms before reaching \(2^{-128}\). I have no unconditional estimate of that sum for the wallet.

## Why the two exceptional representations can be included

In the earlier comparison the simulator checked an additional rank condition on the unbalanced rows. A discrepancy can occur when a linear combination of their coordinates equals the inactive indicator. The two outstanding cases were a representation with no query nodes and one with at most ten query nodes and no circle coefficients.

For independent reports I can include both cases without estimating their probabilities. Fix all the points. In each of the 27 columns the span of the allowed balanced mask rows is contained in the full balanced span. If the two ranks are equal, the spaces are equal. A normalised witness has its offset in the full balanced span. Each allowed generator can be realised by a free mask cell, so by [adding the column contributions](coupling7/Lower7.lean#L89) I obtain a preimage of the entire offset. Translation by that preimage preserves the uniform distribution. The argument applies at every rank, including when the indicator has either representation.

I retained the circle, scan, basis and joint checks and used the [balanced column condition](coupling11/Balanced11.lean). I proved equivalence of acceptance with the three translated rank calls under the canonical input, weight, challenge, node permutation and library hypotheses in the [generated decision lemma](coupling11/balanced.py). This equivalence concerns the guards once their inputs have been identified.

For each payment the [report experiment](coupling11/balanced.py) draws fresh words independently of the past. The client can ask oracle questions, see the published outcome and choose the next payment from that history. Conditioning on the first action and applying the one-payment comparison to the remaining strategy gives distance at most \(nL\) for \(n\) payments, where

\[
L=8(3/2^{256}+29591/2^{496})+24576(381116250383543610507298442165971595567872/2^{256})^2.
\]

I [checked the bound in Lean](coupling11/Transfer11.lean) for both variants with valid payment witnesses. At the limit, \(2^{20}L\approx2.791697\cdot10^{-61}<2^{-201}\). This figure covers the report comparison alone.

## The shared oracle and the wallet

The [shared oracle comparison](multirho/RunningPrivacy.lean#L62) uses a permutation of the tape on good executions. Its injectivity, agreement on public replies and probability of the excluded executions depend on the stopping rule. To use the new report estimate for the wallet one must prove these properties with the balanced guard and the corresponding publication schedule. In particular, previously queried inputs and repeated reads must receive consistent replies. The old guard remains in the wallet bound above, so I have retained its rank event. The independent argument gives no upper bound on the probability of a discrepancy with that older guard.

I [identified the fresh tape law](coupling11/Wallet11.lean) with the projected interleaved execution. For a fixed observer I apply it after running the entire adaptive client on a tape consisting of the key, oracle table and payment masters. I charge the change to ideal keys at this induced test by \(\delta_{\rm PRF}\), then the change to independent masters and table by \(\delta_{\rm rng}\). The triangle inequality gives the displayed bound. Applying a computational assumption requires that the induced test fall within its work and query limits.

The [R3 client](pin8/client.rs#L75) draws the proof master from the platform entropy source. The [retry driver](coupling7/RetryLaw.lean#L31) uses the master and the attempt index under the same hash oracle. Under the [adopted uniformity assumption](TRUST-V2.md#L11) the generator cost for those masters is zero. If the two experiments retain the same arbitrary key distribution, no key replacement is needed either. For a comparison that changes the key law, the [adopted HKDF inequality](compose/Withdrawal.lean#L89-L95) covers one user's redirect event. It does not supply the inequality for the induced privacy test. Even if extended to that test, its allowance \(4(t+q)/2^{128}\) is at least \(4\cdot2^{-128}\) when \(t+q\ge1\). This lower bound concerns the allowance, not the distinguishing advantage.

## From a payment to published bytes

For every valid witness of the model relation I [matched the public fields](coupling11/Fields11.lean) for withdrawals and transfers, including both twenty-level frontiers. I [identified the physical coefficients](coupling11/Execution11.lean) on the consecutive R3 tape and derived the successful sum call with its sum conditions on each live attempt under the pinned prover contracts. The [COUPLING9 reconstruction](coupling9/Wallet9.lean) applies to a physical trace with canonical cells and a valid decoded relation. The wallet trace builders lie outside the prover translation. One still needs to derive those properties from every successful builder return, including the path, range, permutation and copy constraints.

I derived the [log equations and scan indices](coupling11/Publication11.lean) for those witnesses. Starting at slot 192 with the payloads for rows 31 to 34, determinism of the scalar and query calls identifies the returned list. When the encoder uses that list, injectivity of the line numbering identifies all 21 indices with the model indices. The remaining publication obligations are to derive the entry state and payloads, the encoder's use of the returned list, equality of the prefix and certificate, and agreement of the return branches. The [execution argument](coupling11/Execution11.lean) also requires a 64,472-byte replay input, bounded queries and the prepared verifier and arithmetic identities for the padded buffer. I have retained the stopping and byte events for these obligations.

## Pool histories

From the adopted runtime rows and a history of committed pool events I [extracted the ordered verifier calls](coupling11/History11.lean) for all spends, preserving the funds invariant. The verifier uses at most 1,369 hash reads per terminating invocation. I counted repeated inputs separately.

There are four surrounding calls on the full terminal path. The pool hashes the delivery carrier and the marker seed before invoking the adapter. After verification the adapter hashes the return binding and the pool recomputes it. The earlier count included only one binding read. I checked the [six direct paths](coupling11/sites.tsv), including the two dispatches, against the pinned translations with a [source traversal](coupling11/sites.py). This count concerns explicit hash calls and excludes SDK internals.

I [proved the ordered bound](coupling11/Campaign11.lean) for any interleaving of those spends with terminating aborted paths. For \(m\) terminal invocations the increase is at most \(1373m\). With \(m\le2^{20}\), at most \(2^{96}\) initial reads and \(b+4m\le2^{28}2^{20}\) for the other reads and the surrounding calls, the combined count is at most \(2^{96}+1369\cdot2^{20}+2^{28}2^{20}\).

A rollback in the [history definition](funds10/Sequence.lean#L8) records no attempted reads. The formal count quantifies over the [possible prefixes](coupling11/Order11.lean) with arbitrary outer input bytes. Applying it to the full runtime requires matching the actual paths, including aborted invocations, to those prefixes and accounting for every other use of the allowance. I have no new compute measurement for verification and settlement in one transaction after proof staging.

## Where this comes from

I used branch `v2-128-coupling11` at proof revision `165fbd64e2c`. The [on-chain pin](V2-PIN-5.md) and [R3 client pin](pin8/client.sha256) passed. I changed only the experimental proofs and documentation. I ran no full manifest replay, Rust build, simulation or deployment.

For the [focused check](coupling11/check.sh) use an empty build directory with the pinned Lean, Aeneas and BCH environment. Set `MAIN` and `ATTEMPT` as in COUPLING10 and `THREE` to the COUPLING3 source package. The script checks source hashes and the target list with `--check`. Without that flag it also compiles in four separate object directories, one scope at a time, with 6 GiB high, 8 GiB maximum and swap disabled. I separated the two client and prover encoding namespaces, used symbolic span and joint lemmas to avoid deep reduction and packaged the dependent witness before specialising the report theorem to avoid an elaboration timeout.

The [122 retained runs](coupling11/runs.tsv) took 389.45 seconds in total. Peak RSS was 5,375,168 KiB. All exit statuses and reported swap counts were zero. I [checked](coupling11/audit.py) all 380 [axiom reports](coupling11/axioms.tsv). The independent report comparison and its numerical bound use propositional extensionality, classical choice and quotient soundness. The translated decision, wallet and history results also depend on the imported declarations listed with each theorem.

| File | SHA-256 |
|---|---|
| Wallet11.lean | 3dd78f3d958e4fb6b00423c9c8dd8d47a86a8663bbc2cd0b755fa3557c225633 |
| runs.tsv | 82096fa825ea328d13ecf5749d5f6dee35fa8df0d4b6c9da24ebf21c8be9d81b |
| axioms.tsv | b2d1080f2f201b97d52992859c82d14e08a361afc7da492e7d32ffb13e85e669 |
| sites.tsv | bdfe30c683d79bdae804ef5cdfcf26fbabf734a446ab0dfac70906914fe4d267 |
