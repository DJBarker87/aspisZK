# Extracting a spend from a PIN-3 payment proof

## Proved in Lean

For a fresh payment accepted by the 139-link verifier, outside the campaign failure event I can recover a trace from the byte log and construct a spend with the prescribed output salts. The same simulator tape suffices for every fresh accepted batch of at most the submission limit. For repeated public bytes I use the disclosed payment's honest witness. In both cases the input commitment and every occupied output commitment have a nonzero final limb.

The distinction between the two verifiers matters. A PIN-2 proof can leave the four sentinel cells on row 1019 unconstrained. For instance, setting the two inverse cells to zero would violate both new equations. I therefore use the PIN-3 acceptance predicate, including the public output checks in [the specification](FAERIE-V2.md#31-empty-slot-value-and-sentinel-rule), throughout the extraction and probability arguments. I make no inference from PIN-2 acceptance alone.

### Copy equations and the error bound

I extended the [AIR](model/Bridge/Air.lean) by the six endpoint pairs in the [PIN-3 layout](lean436/Pin3/generated/Pin3/Layout.lean). The tag is the constant coefficient of each endpoint polynomial. On links 135 and 136 the producer coefficients include the four and six corresponding recipient offsets. The [terminal evaluation](model/Bridge/Terminal.lean) uses the same offsets. I checked that the active rows cover every endpoint and that no two producers or two consumers share a slot on a row.

For each helper, away from poles, the cleared row equation gives the signed sum of the reciprocals at that row. Subtracting the inactive sum from the total gives the sum over all active rows. In the two [LogUp equations](model/Bridge/Copy.lean) I retain the denominators of disabled links in the pole test. Their weights in the signed sums are zero. For a broken enabled link, distinct constant tags exclude an identical polynomial at any other consumer. After specialising the first challenge, equal poles can coincide within a side. I group them with their multiplicities, which are smaller than the characteristic. This gives a nonzero numerator when the chosen producer misses all enabled consumers.

Of the 139 links, each of the 20 append levels disables one of a distinct pair. Thus at most 119 links contribute to the comparison and to each side of the numerator. This improves on counting all 139 links at every step in [the design calculation](FAERIE-V2.md#33-copy-link-schedule-133-to-139-links-and-patterns-13-to-16).

| Polynomial | Proved upper bound on degree | Existing limit |
| --- | ---: | ---: |
| Comparison with enabled consumers | 119 × 24 = 2,856 | 3,192 |
| Pole test including the zero challenge | 1 + 2 × 139 = 279 | |
| Reduced numerator | 2 × 119 − 1 = 237 | |
| Pole test times numerator | 279 + 237 = 516 | 532 |

By the [degree calculation](model/Bridge/Schedule.lean), the original trial space suffices. With the same maximum field atom a, the charge for two tests over the joint list is still 469(3,724a)². The change in the certified upper bound is exactly zero. I have kept the slack in the existing limits. The [sumcheck degree](model/Bridge/Degree.lean) is at most 27 in each variable. The two inverse equations are quadratic before row selection, and each copy helper has degree at most 18 including its active selector. There are still 33 lanes, so the mixing polynomial has degree at most 32.

I used the original [read and submission limits](lean436/Sound/Charges.lean), respectively 0.659 × 2⁻¹³³ and 0.7 × 2⁻¹³³. These are exact-field bounds. The [ordered verifier](model/Bridge/Ordered.lean), [transcript argument](model/Bridge/Book.lean) and [batch extractor](model/Bridge/Batch.lean) use the same query distribution, proximity theorem and work terms. The full byte-log failure bound retains the separate oracle charges.

### From a trace to a ledger

The generic Lean interface has 133 positions for the extraction predicate. I store the same zero indicator of the conjunction of all enabled polynomial equalities in each position. The two verifier helpers operate on the full list of 139. I [project](model/Bridge/Projection.lean) the resulting equations onto the old relation to justify the final check in the existing metered solver. The stronger validity result follows from the recovered trace's equality to the IOP solution.

The [capacity calculation](model/Bridge/Capacity.lean) identifies all 24 words of row 427 after the two nullifier blocks. Links 133 and 134 copy words 14 to 23 into the change salt. On transfers, links 135 and 136 add the fixed offset to obtain the recipient salt. Links 137 and 138 copy the input and first output sentinel limbs to row 1019, where lanes 14 and 15 require inverses. On a transfer the change sentinel follows independently from row 1018. I reconstructed the [spend](model/Bridge/Spend.lean) including both amounts and change, the fee, ownership, the selected pair slot and the 24-level authentication path. I use classical choice for the model's [entry](model/Bridge/Entry.lean). The byte extractor's operation count covers trace recovery. The cost of the ledger reductions remains an explicit work premise.

In [the ledger argument](model/Bridge/Ledger.lean), I prove `V2Model.Bridge.extracted_pin3_valid` for every accepted submission on a good tape. In [the composed theorem](model/V2Model.lean), `V2Model.secure_bridge_pin2` has the same five bounds and no `Pin2ToPin3RelationBridge` argument. I specialise to the concrete salt function, since an arbitrary function can disagree with the capacity words. Honest inputs must satisfy the extra PIN-3 equations. This condition applies only to disclosed witnesses and is used for replay, where equality of public bytes preserves the transfer flag. Fresh batch extraction requires no honest witness premise. The former conditional statement remains available as `secure_conditional`, and the source and translation variants retain their original premises.

### Non-vacuity

I checked the [concrete transfer](model/Pin3Witness.lean) with input 200, recipient amount 120, change 70 and fee 10. The [fixture](model/Bridge/Fixture.lean) places its actual salts and nonzero sentinel limbs in the cells needed for all six links and both inverses, with the recipient links enabled. The [closed instance](model/Bridge/NonVacuity.lean) uses two deposits and this prior transfer, four created notes, one oracle request, no honest payment requests and one invalid submission. Its meters admit algorithms with zero advantage. The failure event contains an unreachable empty log. These checks establish consistency of the premises and the added equations. A full accepting PIN-3 byte transcript remains outside this example.

## Measured

I compiled the changed files individually on Linux with Lean 4.36.0-rc2 and cached dependencies. The 30 recorded commands exited zero with no swaps. The largest peak RSS was 4,959,204 KiB for the generated transfer lemma. The composed file took 4.45 seconds and reached 4,613,584 KiB. I checked all 16 declarations associated with this page together. Each depended only on `propext`, `Classical.choice` and `Quot.sound`. The pre-existing translated theorem retains its separate host axioms.

## Scope

Target not yet established. The [campaign model](MODEL.md) still reaches the SHA-256 birthday ceiling at 2¹²⁸ queries and assumes bounds for the fixed permutations and accounting for the reductions. For the 8,246-cell prover I now prove the [PIN-3 privacy bound](PRIV3.md) directly in `V2Model.secure`. Establishing PIN-3 implementation security requires correspondence for the revised prover, verifier and pool, including the runtime and compiler, and a new authorised pin. The limit of 1,300,000 CU for verification and settlement in one transaction after staging still needs measurement on that implementation. I used no grinding.

## Where this comes from

The Lean sources are on branch `v2-128-bridge` at `d8c2ce387d0`. I checked both [PIN-2](V2-PIN-2.md) fixtures before starting and left the release artefacts unchanged. The [run records](bridge-runs.tsv) give the target, source revision, SHA-256, exit status, elapsed seconds, peak RSS in KiB and swap count. The [axiom records](bridge-axioms.tsv) list the declarations for each command. For the generated transfer lemma I used `campaign/transfer.py --pin3`. For the combined audit I imported `model.Bridge.NonVacuity`, printed the axioms of the declarations for this page in [manifest order](replay/HEADLINES.tsv) and checked the type of the running theorem.

Each focused compile used its own scope with the staged source tree and compiled cache available through the replay environment.

```sh
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f '%x %e %M %W' lake env lean -j1 -M7000 -DElab.async=false \
  -R src -o "lib/$target.olean" "src/$target.lean"
```

I checked all nine numerical rows with `python3 -B model/evaluate.py --check`. I regenerated the manifest with `python3 -B replay/build_manifest.py --write`, then ran its `--check` mode and `bash replay/verify-v2.sh unused --check-only`. The manifest covers 1,179 modules and 295 headlines. I used focused compiles and manifest validation, without a full replay.
