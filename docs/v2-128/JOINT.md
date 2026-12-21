# Soundness, settlement and privacy in one B3 campaign

I proved a conditional bound in Lean for a single adaptive client making \(n=2^{20}\) payment requests, up to \(Q=2^{96}\) external hash queries and \(k=2^{40}\) submissions. For every randomised binary test \(T\), [V2Model.B3.Together.joint96](joint/Limits.lean) bounds the sum

\[
\Pr_{\rm real}[\mathrm{bad}]+|\Pr[T(\mathrm{real})=1]-\Pr[T(\mathrm{simulated})=1]|\le L_M.
\]

The calculated upper bounds are \(4.794856430277\times10^{-12}\) at design level \(M=128\) and \(4.794856159227\times10^{-12}\) at \(M=155\), rounded upwards. The distinguishing advantage alone is at most \(D(n,r)\le D(n,Q)<2^{-130}\), where \(r\) counts the external queries. The second summand compares two distributions. A privacy advantage has no interpretation as a failure flag on an individual payment.

## The campaign and the failure event

The [client](redirect3/Game.lean) can choose each query or payment after receiving the preceding answers, including the prover's result and any delivery to the recipient. The client can retain the full dialogue in its final output. The submission function takes the initial public view, the recorded queries and replies, the requested indices and the corresponding disclosures. The function has no separate argument for the final output or the proof replies. A reply can affect submission through a later query or request. Extending submission to arbitrary private client state would require a stronger replay theorem.

I attached the same submission function to both [transcripts](joint/Campaign.lean). The comparison retains the key vector, the query log and request indices, the client output and the chronological history of payment disclosures and salt openings. Inclusion of the keys strengthens the distributional comparison. The public simulator receives the public payment family and the compiled client. Privacy concerns what the proof reveals beyond the public payments and agreed disclosures.

Outside the failure event, one supported simulation tape reproduces the query and request log and accounts for every acceptance. A tape specifies the simulator randomness and shared oracle answers. On the same tape the following statements hold.

* Every accepted offer has a validated public payment and a spend witness satisfying the B3 relation. The witness includes the input key, salt, values, owners and authentication path. A replay can reuse the requested rows after public byte validation. A fresh acceptance requires batch extraction.
* The pool records every accepted index, and every new recorded slot refers to an accepted offer. The ledger has distinct deposit positions and nullifiers. No two spend entries consume the same input commitment, including entries before the campaign. For each spend, input equals output plus change plus fee over the integers. I also summed the equations across the ledger in [Bound.lean](joint/Bound.lean).
* Distinct note origins have distinct salts. The submitted pair of openings cannot establish equal nullifiers for two spendable notes of different origins.
* An accepted use of a protected input commitment or nullifier requires a requested instruction for the same origin with identical public bytes. A changed payment with a requested nullifier counts as a redirect in the absence of conflicting requests. If the wallet requested two different instructions for the same origin, either authorised replay is permitted. Comparing against every instruction would require adding the probability of [conflict](model4/Redirect3.lean).

For the privacy comparison I applied the [sampled prover coupling](b3couple/Running.lean), including the running counter and retries, with the [B3 rank certificates](B3RANK.md). The four minor orders are 91, 319, 209 and 119. The [adapter](b3couple/Interface.lean) supplies the same real and simulated laws to adaptive recovery. No additional tape matching or assumed privacy distance occurs in the hypothesis list.

I used the batch construction of [adaptiveOfAir](b3model/Model.lean) to obtain the spend entries. The original [settlement theorem](b3model/Settlement.lean) fixes the nullifier and salt curves. I applied its pointwise reduction and summed the six search probabilities with variable prices. For the original curves I also applied both secureD1Adaptive and Settlement.combined directly to the same experiment in [Campaign.lean](joint/Campaign.lean). Neither calculation assumes independence between searches.

## Additive bound

I took \(h=m=n\) for the number of wallet keys and the number of spend rows in each ideal permutation experiment. I adopted the [FRONT allowance](FRONT.md) \(u=3036n+62k=68\,172\,904\,398\,848\) as a premise for each reduction. The caller pays for SHA-256 compression blocks and width-24 permutations, including preprocessing, retries and verifier work. Each recorded SHA-256 request costs at least one block, so \(r\le Q\). The query limit alone does not pay for \(Q\) long messages.

Write \(p=2^{31}-1\), \(U=2^{256}\), \(s=Q+1124n\), \(t=Q+u\) and \(d=h+5m\). Here \(d\le t\) and \(t+6<2^{128}\). With \(a=\lceil U/p^5\rceil/U\), \(c=a/(1-pa)\) and \(f=\max(1,(ap^5)^{58},(c(p^5-p))^3)\), the terms are

    SHA birthday    J = binom(s,2)/U
    Marked queries  W = s(s+1)/U
    Recovery        A = D(n,Q) + 1369ns/U + sf·659/(1000·2^133) + J + W
    Key recovery    K = (2dt + 1 + kh)/p^6
    Collision curve C_M(v) = min(1, (v/2^M)^2)
    Five searches   P_M = 2C_M(t+4) + 3C_M(t+6)
    Joint bound     L_M = D(n,Q) + min(1, A + K + P_M)

The two nullifier comparisons cost four final permutation calls each. The salt search and two commitment opening comparisons cost six each. I used the same illustrative curve for all five searches. The separate six-limb key estimate follows from a projected ideal permutation law. Changing \(M\) changes only the five collision assumptions.

The [B3 privacy calculation](b3model/grid.py) allows 29,599 base draws per attempt and 151,520,128 internal calls per payment. Recovery includes one privacy comparison to transfer a bad event to the simulator. Adding the distinguishing advantage as a separate objective costs a second comparison. I charged the recovery term once for the entire union of safety failures. The separate probability of an acceptance without a witness is at most \(\min(1,A)\).

| Design level | Calculated five-search sum | Calculated joint bound | Proved upper bound on the formula |
|---|---:|---:|---:|
| 128 | 2.7105054312 × 10⁻¹⁹ | 4.7948564303 × 10⁻¹² | 0.659000100 × 2⁻³⁷ |
| 155 | 1.5046327691 × 10⁻³⁵ | 4.7948561592 × 10⁻¹² | 0.659000014 × 2⁻³⁷ |

I calculated the [terms](joint/figures.tsv) with exact fractions before rounding. The algebra term is about \(4.7948560677\times10^{-12}\), the SHA-256 birthday term about \(2.7105054312\times10^{-20}\) and the privacy distance bound about \(6.2090038396\times10^{-40}\). The latter corresponds to 130.242761972 bits of statistical distance. The negative base-two logarithm of the joint bound is about 37.60 at either design level. These quantities describe a fixed campaign. Dividing by the query budget would change the metric.

## Premises and scope

The table expands the [campaign hypotheses](joint/Limits.lean). **Crypto** denotes a cryptographic assumption. **Open** denotes a model-to-code refinement still open, including the mathematical work needed to supply the concrete instance. No adopted runtime row occurs in this model theorem. The [runtime rows](FUNDS2.md) concern a separate implementation argument. The choice of a default entry for rejected indices and the finite type of ideal experiments are bookkeeping parameters.

| Premise | Class | Meaning |
|---|---|---|
| Shared oracle | Crypto | Model SHA-256 as one public [random oracle](https://doi.org/10.1145/168588.168596) with consistent replies for repeated inputs. |
| Wallet keys and masters | Open | Supply independent uniform ten-limb keys and fresh uniform 32-byte masters independent of the oracle, including the behaviour on entropy failure. |
| Game and report | Open | Match the actual public initial state, adaptive dialogue, disclosures, inventory, serials, submissions, acceptance decisions and reported pair to the model. |
| Menu validity | Open | Construct valid B3 rows for every key and request with the selected input key and path salt, including the 138 copy links. |
| Normalisation | Open | Prove zero inactive sums in coefficient order and match the sampler's free-cell writes, retries, errors and byte encodings. |
| Batch validation | Open | On every good tape, validate the public data of all accepted submissions. |
| Fresh batch extraction | Open | Recover valid B3 rows for every fresh acceptance from the public plan and tape, with a justified extractor cost. |
| Replay projection | Open | Prove equality of the simulated query and request law with the recovery view for each key vector, including duplicates and rejected calls. |
| Replay failure | Open | Bound the mass of exceptional recovery tapes for each key by the coupling, algebra, birthday and marked terms in \(A\). |
| Caller meter | Open | Project the instrumented executions to the real campaign, match every recorded SHA-256 reply and charge at most \(Q\) on every supported path. |
| Pool history | Open | Authenticate positive deposits at distinct valid positions with the prescribed salts and verify earlier spend witnesses. |
| Slots and markers | Open | Match accepted spends and new slots in both directions on good tapes and enforce distinct nullifiers across the entire ledger. |
| Registration | Open | Back every requested or inventoried note by a ledger note with matching origin, owner and salt. |
| Completeness | Open | Register every ledger note owned by a wallet key under the corresponding index and path salt. |
| Ideal reader and routing | Open | Construct weighted ideal experiments with stable permutation logs, causal funding choices, balanced values, consistent ownership and no reused input in the wallet route. |
| Route meter and guesses | Open | Charge all ideal reader and auxiliary work within \(t\) and produce the candidate list from each public view and reader output. |
| Projected law | Crypto | Assume the exact joint law of the six key limbs and candidate projections in the [D1 ideal permutation model](d1route/Owner.lean) for the fixed [Poseidon2 construction](https://eprint.iacr.org/2023/323). |
| Nullifier resistance | Crypto | Bound the [collision game](https://eprint.iacr.org/2004/035) for distinct key and salt inputs to the nullifier by \(C_M\). |
| Salt resistance | Crypto | Bound equal salts from distinct valid deposit or output tags by \(C_M\) in the [D1 family](fgred/Reduction.lean). |
| Opening resistance | Crypto | Bound equal note commitments from different key and salt inputs by \(C_M\) in the [opening game](redirect3/Consumption.lean), including owner collisions. |
| Execution relations | Open | Justify the three relations describing permitted searches and their full work records, including any work inside callbacks. |
| Five work records | Open | Supply caller, auxiliary and batch logs for the serial search, reported pair, salt search, protected openings and settlement scan, each within \(Q\) and \(u\). |

For all three collision assumptions I specialised the [standard collision game](https://eprint.iacr.org/2004/035) to the [V2 encodings](PROOF128.md#poseidon2-assumptions-and-generic-bounds) of the fixed [Poseidon2 permutation](https://eprint.iacr.org/2023/323). No cited result supplies these exact probability curves or the projected law for the fixed permutation. I assumed the curves only below \(2^{128}\) calls. The level 155 calculation approximates the generic ten-limb birthday scale \(p^5\) by a design parameter. Even \(p^5\) is slightly below \(2^{155}\).

The ledger equations express conservation within spends. Establishing the origin and value of every historical input additionally requires authenticated anchors and the [pair and path comparisons](b3model/Paths.lean), including node collisions and the empty-leaf preimage case. Custody and actual balance changes require correspondence with the compiled verifier, pool, compiler and runtime. Lean does not enforce the cost of arbitrary functions or establish that every program execution admits the assumed records.

## Instances

In the [one-query example](joint/Dialogue.lean) the client queries the empty string, requests a withdrawal and retains both the digest and prover result. The [unconditional instance](joint/Example.lean) supplies the caller meter, replay law, valid rows, registration and all six bounds at the input checkpoint. I proved that a supported outcome contains one query and an accepted offer. I also proved validity, conservation and single consumption for the ledger after adding that spend.

In the [settled instance](joint/Settled.lean) I included the new change in the protected inventory whenever the wallet owns the change. I proved both registration directions and applied the same joint theorem to the updated ledger. Three estimates remain conditional for this instance, covering the nullifier search, salt search and protected opening comparison.

The [B3 example](b3couple/Total.lean) recognises replays of the public withdrawal by construction. The acceptance rule does not verify proof bytes and is independent of the prover reply. The rows encode input 137, withdrawal 100, fee 37 and zero change. The PIN-5 builders reject zero change. For a separate byte-level check I reused [D1REPLAY](D1REPLAY.md) on the shared 2,535-query trace and derived the distinct marker condition for the two [linked offers](joint/Linked.lean). Acceptance of the PIN-4 transfer and withdrawal under a B3 verifier remains an explicit premise.

Target not yet established. More than 128 bits of classical security without grinding still requires resolving the SHA-256 birthday limit, justifying the cryptographic premises and completing the refinements above. The implementation objective remains verification and settlement together in one Solana transaction within 1,300,000 CU after staging. I made no new CU measurement.

## Reproduction

The PIN-4 and PIN-5 gates passed 35/35 and 38/38. I compiled the seven new files individually with Lean 4.36.0-rc2 at source revision `aaf418f03c24afc375bdd178f9937ae3465d9943`, reusing the B3MODEL, B3RANK, B3COUPLE and D1REPLAY libraries. I measured 17.83 seconds of summed wall time, 4,955,996 KiB maximum peak RSS and zero swaps. All seven [checks](joint/checks.tsv) exited zero without warnings. The 22 [axiom reports](joint/axioms.tsv) contain only propext, Classical.choice and Quot.sound. The [summary](joint/results.txt) records the hashes.

Run the gates at the repository root and check the calculations with Python.

```sh
bash docs/v2-128/pin_check4.sh .
bash docs/v2-128/pin_check5.sh .
python3 -B docs/v2-128/joint/figures.py --check
```

In a fresh Linux Lake workspace with the pinned dependencies on LEAN_PATH, copy the Lean files to `src/joint`, the [manifest](joint/sources.sha256) to the workspace root, and [one.sh](d1sound/one.sh) and [receipts.py](b3couple/receipts.py) alongside the manifest. The script runs each file in a separate 6 GiB high, 8 GiB maximum, zero-swap scope.

```sh
set -eu
export LEAN_PATH="$PWD/lib:$LEAN_PATH"
sha256sum -c sources.sha256
while read -r digest path; do
    target=${path#src/}
    bash one.sh "${target%.lean}"
done < sources.sha256
python3 -B receipts.py aaf418f03c24afc375bdd178f9937ae3465d9943
```
