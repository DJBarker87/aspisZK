Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers part of item 1 (the node-answer freshness law for a chain of `n` trees, and the charge of the node-address event on round 197's carrier). Item 2 (trees-first reorder) and item 3 (`terminal_N` and its plug) were not reached. The `terminal` premise stays a premise.

# Round 200

Two new modules in `lean/refine/` (`AspisRR200Chain`, `AspisRR200NodeHit`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. The only budget is a bound on the length of the view before a call. No counterexample was found. Status: target not yet established.

## Item 1a: node answers of call `m` given the view before it (any number of calls)

`AspisRR200Chain.lean`. Round 179's `tree_at_cache` replaces one honest tree, at its chronological position and with the cache of every earlier read, by independent cells `PartialTree.Samples` on the branch where the tree's log is `PartialFresh`; `interleaved_tree_product` is the case of two trees. This round iterates it for any number of trees.

- `lazyF T installed mid addr upd k y cur fin` (Chain:33): the lazy law of `k` stages. Stage: an arbitrary program `mid y` (adversary reads, sampler of the call), then the honest tree `T` at the leaf addresses `addr y z`, with its freshness indicator `PartialFresh installed u l.1` against the cache `u` of the view so far, then the state is updated by `upd y z root`; `fin` is an arbitrary function of the final state and cache.
- `sampF` (Chain:47): the same, with the tree of every stage replaced by `PartialTree.Samples` drawn after the view before that stage.
- `chain_law` (Chain:61): for every `T`, `installed` with no node-address cell (`noParents`), `mid`, `addr`, `upd`, `k`, `y`, `fin`, and `cur` extending `installed`: `lazyF ... k y cur fin = sampF ... k y cur fin`. Proof by induction on `k`: `lazyMean_eval_congr` reduces the program stage to a complete oracle, `extends_reads` and `extends_partial` keep `installed` inside the cache, and `tree_at_cache` rewrites the tree stage.

What it establishes: conditioned on the view before call `m` (and on the fresh branch of every earlier tree), the node answers of call `m` are uniform independent cells, for every call index. What it does not: the equality is on the fresh branch only; the failure branch is bounded separately (item 1b for node addresses in the view). It is stated for `PartialTree.Samples` with installed leaves, not yet connected to `genN`'s lazy structure (`VisitTrace.game`) or to the `XN` carrier.

## Item 1b: the charge of the node-address event

`AspisRR200NodeHit.lean`, on round 197's carrier of one tree (labels `L`, non-dependent sample `FullTree tree`, leaf values `lv`). `nodeInputsG lv tree x` (NodeHit:36) lists the internal node addresses `nodeAddress left right` under the sample.

- `suffix_node` (NodeHit:42): the last 32 bytes of `nodeAddress l r` are `bytes r`.
- `nodeHit_one` (NodeHit:50): for a fixed address `x` and `hl : forall p, Uni (fun q => lv q.1 p q.2)`, `mean [x in nodeInputsG] <= internal tree / 2^256`. Union over the internal nodes; each node's event forces its right child's value to a fixed value (`sub_uniform_guess`).
- `nodeHit_view` (NodeHit:113): for a fixed list `vw`, `mean [exists x in vw, x in nodeInputsG] <= vw.length * internal tree / 2^256`.
- `nodeHit_call` (NodeHit:157): with `internal tree = 262143` and `vw.length <= Q`, at most `Q * 262143 / 2^256`.

Charging table (rows for the `N`-call terminal arm; each charged once):

| Term | Event | Source | Status |
|---|---|---|---|
| `C(n,2) / 2^256` | two calls draw the same seed | round 196, `seeds_not_injective` | existing |
| `sum_m (Qv m + 262144 Qv m) / 2^256` | derivation address or salt leaf of call `m` read before call `m` | round 196, `average_outside` | existing |
| `Round159.collisionEps Q` | compression collision (covers the salt coincidence and duplicate honest reads) | round 159 / round 199 | existing |
| `sum_m (Qv m + 262142 Qv m) / 2^256` | `TouchLab` | round 199, `touch_any` | existing (round 199) |
| `sum_m Qv m * 262143 / 2^256` | `NodeHit`: a read of the view before call `m` is an internal node address of call `m`'s tree | this round, `nodeHit_call` | NEW row, bounded on the `FullTree` carrier, not yet attached to a consumer |

Overlap, stated not subtracted: a node address in the view also gives a guard-decoder hit in `kernel_XN` when the decoders cover node addresses; the table is conservative. What item 1b does not establish: transport of the bound from `FullTree` to `PartialTree.Samples` with installed leaves (the event `not PartialFresh` on the staged law), the in-tree alias branch of `PartialFresh` (to be contained in `Collision` as in round 199's item 2, not proved for `N` calls), and independence of the view from the labels and samples of call `m` (round 199's `fresh_coord_labels` for the labels and salts; `chain_law` for the samples).

## Not reached

Item 2 (the trees-first reorder for `n` calls onto the carrier of `kernel_XN`) and item 3 (`terminal_N`, its plug into `RR_end_collision_partition_N_average`). The next deliverable: express `genN` as a chain in the shape of `lazyF` (sampler, published code, tree phase, semantic phase, openings), connect `PartialTree.Samples` over the staged table to `XN`'s `FullTree` carrier, then apply `chain_law` and `nodeHit_call`.

Hypotheses of the new theorems: `noParents` (the installed table has no node-address cell; it holds for round 198's staged table because installed cells are derivation addresses and `LA` leaf addresses), `Extends installed cur`, and for `nodeHit_*` the uniformity of the leaf values `hl` (satisfied by round 197's `leaf_uni`). None restricts the adversary.

## Receipts

`RR-LEAN-ROUND200-RECEIPTS.json` (search path in `RR-LEAN-ROUND200-LEAN-PATH.txt`). Accepted attempts: `rr-r200-Chain-a2` (check, exit 0) and `rr-r200-NodeHit-p10` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Replaced attempts (no result claimed): `Chain-a1` (exit 1: an ambiguous name and a no-progress tactic) and `NodeHit-p1` to `p9` (exit 1, each repaired in the next attempt; `p1` carried a placeholder). `#print axioms`: `chain_law`, `nodeHit_one`, `nodeHit_view`, `nodeHit_call`: `[propext, Classical.choice, Quot.sound]`. Imports are earlier rounds' emitted objects, reused, not recompiled.

## Obligation list after round 200

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals for `n` trees DONE (`kernel_XN`); interleaved phase law, two-stage pre-sampling, label freshness, `TouchLab` charge, salt-collision branch, seed-and-salt freshness DONE (rounds 198, 199); node-answer freshness law for a chain of `n` trees DONE (`chain_law`); `NodeHit` charge on the `FullTree` carrier DONE (`nodeHit_call`); open: `genN` as a chain, carrier transport `Samples` to `FullTree`, in-tree alias branch, `terminal_eligible_window` and first-bad domination for `genN`, the trees-first reorder onto `XN n tree`, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
