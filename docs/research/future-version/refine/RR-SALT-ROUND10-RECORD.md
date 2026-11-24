# RR-SALT round 10: the vf-collision term and the TouchLab bound without injectivity conjuncts; the fixed-oracle counterexample for NodeHit

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Proved (two new modules, X20 environment; every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` or a subset; no axiom, no `sorry`, no `native_decide`). No earlier file is edited.

Item 1 (delivered) - `AspisRRSalt10Collide.lean`:

1. `vf_not_inj (N)`: `mean (fun vf : Fin N -> State => if Injective vf then 0 else 1) <= C(N,2) / 2^256`. This is round 196's `seeds_not_injective` at the carrier `State`; the staged value field of the oracle (`vf`, the oracle answers at the derivation addresses, i.e. the salts) has `NF S = n * nAtt * nFam * 262144` coordinates.
2. `touch_mass3_free` (every `S : CampaignShape3 n` with `ShapeOK S`, background oracle `H`, campaign `C`, decoder `D`, call `m`, count `Q` on the view length): the mean over seeds, salts and labels of `TouchLab3` ALONE (no injectivity conjunct in the event) is at most
   `nAtt*Q/|Car| + Q*(nAtt*nFam*262144)/2^256` (round 9's `touch_mass3`) `+ C(nSeed,2)/|Car|` (round 7's seed-collision term, `seeds_not_inj_gen`) `+ C(NF S,2)/2^256` (the vf-collision term).
   Proof: the pointwise inequality `[T] <= [inj sigma and inj vf and T] + [not inj sigma] + [not inj vf]`, then round 9's `touch_mass3`. Before / after: round 9's event was `Injective sigma /\ Injective vf /\ TouchLab3`; this event is `TouchLab3`; the conclusion gained exactly the two collision terms; no hypothesis was added; the budget `Q` is a count of view entries and nothing restricts what is submitted or queried.
3. `genN_touch_free` (model: `nSeed = n`, `NF = 262144 n`): `Q/2^256 + 262144 Q/2^256 + C(n,2)/2^256 + C(262144 n, 2)/2^256`.
   `genR2_touch_free` (real run: `nSeed = 8n`, `|Car| = 2^256 - 1`, `NF = 6,291,456 n`): `8Q/(2^256-1) + 6,291,456 Q/2^256 + C(8n,2)/(2^256-1) + C(6,291,456 n, 2)/2^256`. It keeps round 9's payload premise `WOK` (removed only in item 3).

Terms in units of 2^-100 (exact rational arithmetic, scratch script not committed; per call the touch terms, once per experiment the two collision terms; the n-call column multiplies the per-call touch term by n):

| shape | n | Q | touch per call | touch, n calls | seed collision | vf collision |
|---|---|---|---|---|---|---|
| real run | 1 | 1 | 6.9e-41 | 6.9e-41 | 3.1e-46 | 2.2e-34 |
| real run | 1 | 2^40 | 7.6e-29 | 7.6e-29 | 3.1e-46 | 2.2e-34 |
| real run | 1000 | 1 | 6.9e-41 | 6.9e-38 | 3.5e-40 | 2.2e-28 |
| real run | 1000 | 2^40 | 7.6e-29 | 7.6e-26 | 3.5e-40 | 2.2e-28 |
| model | 1 | 1 | 2.9e-42 | 2.9e-42 | 0 | 3.8e-37 |
| model | 1 | 2^40 | 3.2e-30 | 3.2e-30 | 0 | 3.8e-37 |
| model | 1000 | 1 | 2.9e-42 | 2.9e-39 | 5.5e-42 | 3.8e-31 |
| model | 1000 | 2^40 | 3.2e-30 | 3.2e-27 | 5.5e-42 | 3.8e-31 |

Each entry is a multiple of 2^-100 far below 1. The vf-collision term does not depend on Q; the touch terms are linear in Q. For the real run at n = 1000, Q = 2^40 the largest single term is the touch term over all calls, 7.6e-26 of 2^-100. These are the terms of this event only; no bit figure is derived.

Item 2 (partly delivered; the probability half of `NodeHit` is NOT proved) - `AspisRRSalt10Fixed.lean`, a compiled counterexample:

4. `famNodesT_const`, `Kst3_const_node`, `nodeHit_const_oracle`, `nodeHit_const_mass` (any `S : CampaignShape3T n`, any node tag, any constant `c`): the staged oracle over the constant background `fun _ => c` answers `c` at every node address (node addresses are neither derivation nor leaf addresses); every tree value above the leaves is `c`; so `NodeHit3T` holds for the one-entry list `[(nodeAddrT tag c c, c)]` at every seed, salt vector and label vector, and the mean of its indicator over seeds, salts and labels equals 1. Consequence: no bound of the form "mean over seeds, salts and labels, for a fixed background oracle `H`, small" can hold for `NodeHit3T`; the probability half must also average over the oracle's answers at the node addresses (the lazy chain). This confirms the scope stated in round 9 and is retained as a failed approach. It says nothing about what a campaign can produce.

Open, and where this round stopped:

* The probability half of `NodeHit` for the real run's shape. The counting half (`node_guess3T`, multiplier `nAtt*nFam*262143`, i.e. 6,291,432 for the real run, 262,143 for the model, per list entry over 2^256) is unchanged, and it is the term the probability half is expected to equal in the sampled-cell form of round 201's `nodeHit_partial`. What is missing is the bridge from the real oracle to the sampled cells. Stopped before it because it needs, in this order: (a) a program `genR3` that queries the trees of all attempts and all three families at value level (genR2 queries only the family-0 tree and none of the rejected attempts' trees; this is item 3's `genR3`, not yet written); (b) its decomposition into stages `mid` / tree (the analogue of round 201's `genN_chain`, which is specific to genN's perfect tree at the tag 0x12 and to its sampler); (c) `chain_law` / `chain_lawH` of rounds 200 and 201, which are generic in `mid`, `addr`, `upd` and need only be instantiated; (d) the transport of `PartialTree` (round 176-179, node address `Fixed.nodeAddress`, tag 0x12) to a parametric tag, since `nodeHit_partial` is stated at that tag. An alternative considered and not started: pre-sampling the node cells level by level with `adaptive_presampling` (round 166), which is generic in the address map but needs 18 nested stages and a per-stage injectivity branch charged to the collision terms.
* Item 3: the removal of `WOK` (payload words that depend on the oracle through the call's own chain) and `genR3` querying all three trees: not started.
* The non-injective branches of the node addresses (two tree positions with equal child pairs) are not treated.
* Out of scope: the real program; any bit figure.

## Hypotheses

`ShapeOK S` (proved for the two instances in round 9); `WOK W` for `genR2_touch_free`; the count `Q`. Nothing restricts what the adversary submits or queries.

## Obligation note

Advances RR obligation 15 (transport to the real per-attempt derivation: the vf-collision term, so that the TouchLab term is stated for the event without injectivity conjuncts) and, for TouchLab, obligation 14. Closes none of obligations 13, 14, 15: the `NodeHit` probability half, the lazy chain over a shape, and the oracle-dependent payloads remain.

## Compiles

Search path: `RR-SALT-ROUND10-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the round 9 environment). Source revision of the compiled tree: a5b7c11162d plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND10-RECEIPTS.json`. Each module was compiled against the objects of the earlier modules by reference; no earlier object was recompiled. Each module has one check compile and one emit compile of the identical source; the first check compile of `AspisRRSalt10Collide` (attempt `rr-salt-s10-c1-d1`, exit 1: a heartbeat timeout on a direct instantiation of the birthday count at `State` and a motive error in a rewrite of `nSeed`) and the first two of `AspisRRSalt10Fixed` (missing import; argument order of the tag inequalities) are development compiles, not evidence; the replacements are the use of round 196's `seeds_not_injective` and an equality goal after `refine le_trans`.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt10Collide (check) | f5e2f30f6c20baefffc5e0194095bfde33618d2c1343be400e60f97389c142b0 | rr-salt-s10-c1-d2 | 0 | 0:02.51 | 4774752 | 0 |
| AspisRRSalt10Collide (emit) | f5e2f30f6c20baefffc5e0194095bfde33618d2c1343be400e60f97389c142b0 | rr-salt-s10-c1-e1 | 0 | 0:03.36 | 4794440 | 0 |
| AspisRRSalt10Fixed (check) | 6bcb08d4e49c98b3148572de8a42fce83bd8844dba688400c98761c99bfb7c92 | rr-salt-s10-f1-d3 | 0 | 0:02.64 | 4769980 | 0 |
| AspisRRSalt10Fixed (emit) | 6bcb08d4e49c98b3148572de8a42fce83bd8844dba688400c98761c99bfb7c92 | rr-salt-s10-f1-e1 | 0 | 0:02.29 | 4779732 | 0 |

The check compile `rr-salt-s10-c1-d2` of `AspisRRSalt10Collide` ran on a source that differed from the emitted one only in one deprecated lemma name (`if_false` for `ite_false`); the emit compile `rr-salt-s10-c1-e1` is of the committed source.

## Landing check

`review_landing.py HEAD origin/future-version` (head 36f85fa52be): landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
