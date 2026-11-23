Proved: (1) the decoder `decFinal` rejects every LEAF read of a verifier pass at every table (`decFinal_leaf`, `AspisRRKS5Leaf.lean:120`), and a NODE read can decode only if byte 31 of its left child is 0 and byte 0 of its right child lies in 161..199 (`node_class`, :133); (2) the per-origin weight `camp_weight_origin2` (`AspisRRKS5Weight.lean:243`): `weight <= advReads*capMax + n*(verifierCharge40 + 909*capMax)`, and the campaign theorem `campaign_attacker_count2` (`AspisRRKS5Campaign.lean:57`): `campaignWin <= kappa (Q+(k+1)*1111) + (Q*capMax + k*(verifierCharge40 + 909*capMax)) + k*2^-126`; (3) D4 `campaignWin <= (Q+k)/2^100` for `26 k + 1 <= Q` (`campaign_D4_attacker2`, :101); for `1 <= k` and `Q < 24 k` the derived bound exceeds `(Q+k)/2^100` (`bound5_exceeds_work`, `AspisRRKS5Numeric.lean:96`).
Not proved (stays open): that the node reads are rejected. No proof that `decFinal` rejects every tail read exists in this round, and no table and proof were constructed at which a node read decodes, so the node class is an upper bound that is neither shown empty nor shown inhabited. The regime `24 k <= Q < 26 k + 1` is undecided by this bound; the contract's campaign figure for `Q_tot < 26 k + 1` stays owed. Out of scope: the real program; any bit figure.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed"): the per-submission term falls from `verifierCharge40 + 1111*capMax` (about 31.5 units of `2^-100`) to `verifierCharge40 + 909*capMax` (between 25.8 and 25.9 units). Status: target not yet established.

# RR-KS round 5

Five new modules in `lean/refine/`: `AspisRRKS5Decode`, `AspisRRKS5Leaf`, `AspisRRKS5Weight`, `AspisRRKS5Numeric`, `AspisRRKS5Campaign`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads; the only budget premise is a bound `Q` on the adversary's own reads.

## Item 1: the decoder against the tail reads

A verifier pass is the 40 transcript rows (at most 136 reads, charged `verifierCharge40` together) followed by the decision's reads, which are the reads of `verifyMergedAll`: per merged slot the 22 leaf reads `0x10 :: tag :: packed ++ salt`, then parent reads `0x12 :: left ++ right` (65 bytes); at most 66 leaf reads and 909 parent reads per pass (`mergedAll_budget`).

- `decFinal_shape` (`AspisRRKS5Decode.lean:125`): if `decFinal a T` decodes at some table, then the first byte of `a` is 85 (the first byte of the public-initialisation domain separator) or `a` has the absorb shape: length at least 34, byte 32 equal to 0, byte 33 (the label) in 161..199. Route: R1's dispatcher decodes an initialisation frame or an absorb frame of row 1..32 (`unified_shape`, the row-0 component decodes only an initialisation frame by `UnifiedInitialDecoder.decode_sound`, rows 33 and above are rejected by `component_none`); `finalRow` gives labels 193..199. `decFinal_none` is the contrapositive.
- `leaf_label_lt` (`AspisRRKS5Leaf.lean:76`): for a proof whose wire has length 55815 and passes the canonical-limb `scan`, byte 33 of every leaf frame (the top byte of limb 7 of the packed region, for all three trees) is below 128. `parseSummed` runs this scan before any Merkle read (`parseSummed_scan`, `AspisRRKS5Weight.lean:176`), and `dV_aspisR33` reads only after `parseReachedS` succeeds. `decFinal_leaf`: therefore `decFinal (leaf p tree pos) T = none` for every table.
- `node_class`: for `c : Children`, if `decFinal (nodeInput c) T` decodes then `c 0 31 = 0` and `161 <= c 1 0 <= 199`. The children are oracle outputs or proof-supplied bytes (`decodeState` has no canonicality check), so these conditions are satisfiable by inputs; no rejection lemma exists.

Class and count per pass: the decodable tail reads are at most the node reads satisfying `node_class`, counted by the parent-read budget, at most 317 + 317 + 275 = 909 (`merged_weight`: `mergedCapacity kind + 21` per slot; the 22 leaf reads of each slot weigh 0). Round 4 charged 1111 reads; the 136 row reads were additionally charged `capMax` there although `verifierCharge40` already covers them, and the 66 leaf reads are now rejected.

## Item 2: weights and the campaign theorem

`weight_zero_of_none`, `hashLeaves_addr`, `leaves_weight_zero`, `merged_weight` (:98), `short_cons_weight`, `mergedAll_weight` (:153: at most `909*capMax`), `dV_weight` (:187), `pass_weight2` (:207: at most `verifierCharge40 + 909*capMax`), `original_weight2`, `camp_weight_origin2` (:243). `camp_hit_mass_origin2`, `campaign_attacker_count2`, `campaign_attacker_count2_scan` (`campaignWin + k*queryScan(2^18) <= campRhs5 Q k`), `campaign_D4_attacker2` use round 3's `camp_pointwise` and `camp_collision_mass` and round 4's `budget_of_adv` unchanged, with the new hit mass.

## Item 3: numerics and D4 with `t = Q_tot + k`

`perSub5 = verifierCharge40 + 909*capMax + 2^-126 + 2^-454`; `perSub5_le`: at most `25.9 / 2^100`; `perSub5_ge`: at least `25.8 / 2^100` (`AspisRRKS5Numeric.lean:27, 36`). `campRhs5_le`: for `Q, k <= 2^100`, `campRhs5 Q k <= (3/100 Q + 26 k + 1/10)/2^100`; `campRhs5_le_work`: if also `26 k + 1 <= Q`, `campRhs5 Q k <= (Q+k)/2^100`. The contract allows 1 unit per submission and `capMax` is about 0.0283 units per own read; the regime `26 k + 1 <= Q` is where the slack of the own reads pays for the passes. For `Q < 24 k` the derived expression exceeds the contract figure (a property of the bound, not an attack). Remaining condition for D4 with no lower bound on `Q_tot`: the node reads must be shown rejected (or counted by a smaller class); with them charged `0` the per-submission term is `verifierCharge40 + 2^-126 + 2^-454`.

Premises of the D4 derivation: (1) `D` an arbitrary decoder, `A` an arbitrary adaptive adversary (a deterministic program), decision `dV_aspisR33`; (2) `hadv`: the adversary's own reads over the campaign number at most `Q` for every oracle; (3) `26 k + 1 <= Q`; (4) `k = 0` is `campaignWin_zero`; (5) the model endpoint's own premises through `camp_pointwise`, unchanged from round 3; (6) the failure event is the model's extraction failure. Not covered: the source-to-model refinement of the real program; redirect resistance of observed proofs; any bit figure.

## Hypotheses of the new theorems

`decFinal_shape`, `decFinal_none`, `dec_shape`, `unified_shape`, `finalRow_shape`, `parseAbsorb_shape`, `canonical_top_byte`, `node_class`, `short_cons_weight`, `weight_zero_of_none`, `hashLeaves_addr`: none beyond their displayed arguments. `leaf_label_lt`, `decFinal_leaf`, `leaves_weight_zero`, `merged_weight`, `mergedAll_weight`: the wire length 55815 and `scan p.wire`, both consequences of `parseSummed b = some p` (`parseSummed_scan`, `parsedSummed_length`); `dV_weight` and later weights have no such premise. `campaign_attacker_count2`, `_scan`: `hadv`. `campaign_D4_attacker2`: `26 k + 1 <= Q`, `hadv`. `campRhs5_le`: `Q <= 2^100`, `k <= 2^100`. `bound5_exceeds_work`: `1 <= k`, `Q < 24 k`.

## Counterexamples

None compiled. The statement that `decFinal` rejects every tail read was neither proved nor refuted; it is false only if some table makes a node frame decode, and no such table was constructed.

## Receipts

`RR-KS-ROUND5-RECEIPTS.json` (search path in `RR-KS-ROUND5-LEAN-PATH.txt`; `origin/future-version` merged, source revision ed44a469084). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-ks-R5Dec-a4`/`e1`, `rr-ks-R5Leaf-a2`/`e1`, `rr-ks-R5Wt-a2`/`e1`, `rr-ks-R5Num-a1`/`e1`, `rr-ks-R5Camp-a1`/`e1` (check, emit). Replaced attempts (compile errors, not cited): `rr-ks-R5Dec-a1`, `a2`, `a3` (type ambiguity, a rewrite, a `let`), `rr-ks-R5Leaf-a1` (missing opens), `rr-ks-R5Wt-a1` (a closing step). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]` or a subset. Modules reused, not recompiled: every import.

## Obligation list after RR-KS round 5

D4 campaign theorem: attacker-count form DONE at the model's single-pass endpoint for `Q_tot >= 26 k + 1` (`campaign_D4_attacker2`); OWED for `Q_tot < 26 k + 1`. Next deliverable: either a table and proof at which a node read decodes (fixing the class as inhabited), or a lemma rejecting node frames (for example a bound on the decoded first-read weight of node reads through the chain walk of the row decoders); with the latter the per-submission term drops to about `0.15 / 2^100`.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
