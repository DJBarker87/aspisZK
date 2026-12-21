# Which note did a payment spend?

The pool publishes each payment's change commitment. An observer can therefore identify the payment that created a given public change commitment whenever the commitment occurs once. For two fixed payments with distinct change commitments, I proved statistical distance one even after adding arbitrary random transcripts and delivery data to each payment. The public field alone distinguishes the payments.

A different question concerns the later spend of a change note. I proved a bound for distinguishing two ways of assigning earlier notes to later spends in the [D1 model](SALT-OPTIONS.md). The observer may receive every transfer. Both histories must agree on observable facts such as the amount paid to a recipient who discloses the payment. A recipient who receives different amounts can distinguish the histories by reading the amount.

## What the recipient learns

In the [public encoding](lean436/P10/Public.lean#L35-L45) the wallet writes the nullifier, the recipient commitment or withdrawal details, and then the change commitment. The [spend relation](funds/UtxoConservation24.lean#L106-L124) requires the published change commitment to equal the commitment to the witness opening. I verified the equality for either salt rule. The [distance calculation](unlink/Limits.lean) applies to arbitrary distributions for all the additional observations. A spend also has no ambiguity if the public history admits only one eligible input. A recipient who controls the spent key and knows the note salt can compute the note's own nullifier.

For PIN-3 let c denote the change salt, r the recipient salt and d the fixed public offset. The wallet computes r = c + d in ten field coordinates. In [the PIN-3 consistency theorem](unlink/Public.lean) I proved that r − d = c and that the commitment equality for any proposed owner and amount with r − d is exactly the equality with the actual change salt. The correct opening satisfies the equality. Uniqueness of an opening would also require binding.

For D1 the wallet adds a different domain constant for each output to word zero of the final nullifier state. The wallet permutes each resulting state and reads words 10 to 13 followed by words 0 to 5. I verified the [connection to both packed salts](unlink/Campaign.lean) when a later payment consumes the change. The D1 comparison covers different hidden change amounts as well as different spend assignments.

## The two histories

Let p = 2³¹ − 1. I sample a uniform permutation of 24 field words and independent uniform six-word prefixes for n spending keys. The four remaining words of each key may be fixed. The wallet draws a separate key for each of the n spends. The wallet can choose the order after observing earlier results. The model permits public salts, including deposit and received salts, and salts of earlier private change notes.

The observer sees the owner digests, nullifiers, change commitments, every recipient salt and the first four words of every change salt. I disclose eighteen of the 24 words of each private reply, including extra internal words. The observer and the public part of the wallet can query the same permutation forwards and backwards. The observer can stop on any branch and decide after seeing the history. A decision can include choosing which spend to classify. I fix the other independent coins first and average over a common finite distribution afterwards.

In both histories the same public algorithm computes the observations from the disclosed words, the independent coins and the recorded replies. Replaying the recorded permutation pairs must reproduce the observations. The wallet may select different input notes and change amounts in each history. The model also permits different first commitment blocks. Each choice may depend only on earlier replies. I proved existence and uniqueness of the private replies for every permutation and key draw, including repeated endpoints.

The public algorithm can compute deposit records, commitments to received notes, roots and public account changes. An application must include fees, anchors, slots, visible errors, timing, retries, delivery data and recipient plaintexts in the comparison whenever observable. If a wallet rejects or branches on a hidden value, the application must justify the common public algorithm or charge the discrepancy separately. The formal routing conditions enforce chronology and distinct key slots. A ledger application must also establish ownership, balance, eligibility and settlement in both histories.

In [a three-transfer example](unlink/Swap.lean) two depositors each deposit five units. Each transfer pays the same recipient one unit with zero fee. The first transfer spends the first deposit and creates four units of change. In one history the second transfer spends the other deposit and returns four units of change. In the other history the second transfer spends the first change and returns three units. The third transfer consumes the remaining input. The recipient sees both deposit commitments and all three recipient commitments, and may make q further adaptive queries. I counted 18 private calls and 15 public calls before those queries, so the note calculation costs q + 33 units. The example covers the note calculation alone.

## Probability and work

For an event E of the complete model observation define the distinguishing gap as the absolute difference of the two probabilities of E. With equal prior probabilities for the histories the excess probability of a correct binary guess over one half is at most half the gap. The gap bound applies to the whole campaign.

I followed [WORK.md](WORK.md) and the [ideal permutation regime](REFEREE-WORK.md). Total reduction work t = Q + u must be below 2¹²⁸. Each width-24 permutation or raw SHA-256 compression costs one unit. A complete SHA-256 request of b bytes costs 1 + floor((b + 8)/64). Q includes preprocessing, repeats, retries, rejected prefixes, verifier and pool work. The allowance u must cover all other primitive calls, including setup and simulation. Count each call once across the public log, private rows and additional receipts. The bound requires a cap for every path, including simulated paths. I give no credit for grinding.

For n ≥ 1 there are m = 6n private calls. Per spend I count the owner hash, two nullifier blocks, both salt permutations and the second change commitment block. The first change commitment block depends on the owner digest and the four disclosed salt words, so the public algorithm can evaluate the first block. I allow up to t − m public permutation calls. For t ≥ m I proved the following bound in [the campaign theorem](unlink/Bound.lean).

    gap ≤ L(n,t) = (2m(t − m) + 2m² + 1) / p⁶ = (12nt + 1) / p⁶.

To count observations, I first replace all private replies by independent uniform words. For fixed disclosed words and a fixed public dialogue, I vary the secret key prefixes and six hidden words of each private reply. Equality of a private endpoint with a public endpoint fixes at most one value of a six-word coordinate after fixing the others. For pairs of private inputs that share a coordinate, the owner and nullifier tags differ, as do the two salt tags. I verified the [coordinate calculation](unlink/Rows.lean) for the chosen routing. The two sides of the permutation account for the factors of two. I retained the unused final guess allowance of one from [FGRED](FGRED.md).

I restricted the [permutation completion count](unlink/Events.lean) to an arbitrary event. Write P for the event probability under independent replies. In each history I obtained a lower bound of (1 − L)P for the real event probability. Apply the lower bound to E in the first history and its complement in the second. Their probabilities sum to at least 1 − L. Exchanging histories gives the [absolute gap bound](unlink/Distance.lean) with a single L.

## Transcripts and delivery

Write D(n,Q) for the [PRIV3 campaign distance](PRIV3.md) with zero extra request allowances. Let K bound the change in acceptance probability when replacing honest X-Wing encapsulated keys, and let A bound the remaining change when replacing protected messages by opaque equal-length delivery data. Both are per-history campaign bounds for the actual test. Recipients retain all authorised decryptions. The comparison must preserve public metadata, delivery digests, corruption rules and permitted decryption queries. The delivery bound must account for HKDF-SHA256, ChaCha20-Poly1305 and the change view tag. Message confidentiality alone does not imply recipient anonymity.

In [the combined theorem](unlink/Combined.lean) I assume the transcript distance D for each D1 history, the two delivery bounds and equality of the final opaque experiment's test probability with the corresponding public model probability. By the triangle inequality I proved

    gap ≤ L(n,t) + 2(D(n,Q) + K + A).

**Proved conditional example.** For n = 2²⁰ and Q = 2⁹⁶, D lies between 620900/10⁴⁵ and 620901/10⁴⁵, or about 2<sup>−130.24</sup>. With an illustrative additional allowance u = 2⁶⁴, I verified in Lean that the combined gap is below 1.01644 × 10⁻²⁰ + 2(K + A). The public term is about 2<sup>−66.415</sup>. These exponents describe probability bounds. I have no measured receipt for the illustrative allowance.

## Remaining obligations

Target not yet established. Full unlinkability of a public change commitment from its creating payment is false. For hidden openings and later spends, applying the result to the wallet requires the fresh-key law, the common observation algorithm for valid ledgers, and complete primitive receipts. A wallet that reuses a spending key needs a separate argument. [CryptoAssumptions](model/Hypotheses.lean#L1132-L1140) contains three Poseidon2 assumptions. The [envelope assumptions](REFEREE-PRIV3.md#L51) remain external. I have no reduction from named primitive games to K and A or verified implementation of the opaque experiment. The existing PRIV3 result concerns the PIN-3 relation. D1 needs the corresponding rank and simulator argument for adaptive histories with derived input salts. The ideal permutation calculation gives no bound for the fixed Poseidon2 implementation. The overall objective remains more than 128 bits of classical security without grinding, with verification and settlement together in one transaction within 1,300,000 CU after staging.

## Reproduction

I worked on branch `v2-128-unlink` through `c97976cf60c`. All 34 PIN-3 checks passed. I compared the D1 specification with the candidate overlay at archive snapshot `8016c5cea64` (SHA-256 `a136f41c7b052291d667475f9b23ea1775b9a75a20b41025e69f6187e53014c7`). I changed no implementation or pin.

**Measured.** The nine final single-file Lean 4.36.0-rc2 compilations took 21.90 seconds in total, with peak RSS 4,737,436 KiB and zero reported swaps. I reused the cached dependencies and verified [27 axiom reports](unlink/axioms.tsv) against the logs. Only propext, Classical.choice and Quot.sound occurred. The [receipts](unlink/checks.tsv) record each source revision, hash and measurement. I ran no package-wide compilation or runtime suite.

From `docs/v2-128` verify the source manifests and receipts with

```sh
python3 -B replay/build_manifest.py --check
shasum -a 256 -c fgred/manifest.sha256
shasum -a 256 -c unlink/manifest.sha256
python3 -B unlink/audit.py
```

For a focused replay on BUILD_HOST stage `unlink` as `src/unlink` in a fresh Lake workspace with the PIN-3 model, model.Bounds and FGRED caches on LEAN_PATH. Each file runs in a separate user scope with 6 GiB high, 8 GiB maximum and no swap.

```sh
bash src/unlink/check.sh Public Events Distance Campaign Rows Bound Combined Swap Limits
```

Pass the resulting log directory to `python3 -B unlink/audit.py --logs` in the source checkout to compare source digests and axiom reports.
