Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers item 1 (`genN` as a chain of stages), item 2 (transport of the `NodeHit` bound to `PartialTree.Samples`, and the structure of a `PartialFresh` failure) and item 3 (the in-tree alias branch lies inside `Collision`). Item 4 (first-bad domination for `genN`, the trees-first reorder onto `kernel_XN`'s carrier, `terminal_N` and its plug) was not reached. The `terminal` premise stays a premise.

# Round 201

Four new modules in `lean/refine/` (`AspisRR201Chain`, `AspisRR201Run`, `AspisRR201NodeHit`, `AspisRR201Alias`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. No counterexample was found. No new term enters the charging table. Status: target not yet established.

## Item 1: `genN` as a chain

Round 200's `lazyF` lets the update see only the root of a tree. The real run needs the view of the tree stage (the tree log enters the code after the tree) and the whole log in its final score, so the chain is stated with a view-seeing update. `AspisRR201Chain.lean`:

- `lazyH T installed bad mid addr upd k y cur fin` (Chain:34), `sampH` (Chain:58): the chain of round 200 with `upd : Y -> View Z -> View State -> Y` and the value `bad` on a non-fresh tree stage. `chain_lawH` (Chain:107): for `noParents`, `Extends installed cur`, every `k`: `lazyH ... = sampH ...`. Round 200's `chain_law` is the case `bad = 0` and an update that reads only the root; `tree_at_cache_bad` (Chain:74) is round 179's one-tree law with the value `bad`.
- `lazyG T mid addr upd k y cur fin` (Chain:47): the same chain with NO freshness indicator. `lazyG_le_one` (Chain:144), `lazyG_le_split` (Chain:167): for a final score at most 1, `lazyG <= lazyH 0 (fin) + lazyH 1 (fin = 0)`, the fresh chain plus the mass of "some tree stage is not fresh" (value 1 on the non-fresh branch, final score 0).

`AspisRR201Run.lean` identifies the experiment with the chain `lazyG`:

- Pieces (Run): `St` (states `fresh C ..`, `ready f ..`, `after f .. tr`), `adv0` (adversary reads of the campaign up to the sampler of the next honest call, `Run:127`), `postN` (the code of a call after its tree, `Run:136`), `runC`/`runS` (the rest of the run from a campaign or state, ending in the verifier, `Run:151`, `Run:164`), `midS` (`Run:173`), `addrS` (leaf addresses `indexedAddress (saltsN tape hx) (baseN hx.replies.length)`, `Run:182`), `updS` (`Run:186`), `TT = perfect 18 0`.
- `callCodeN_split` (Run:201): `callCodeN tape seed fixedPublic hx = bind (capture (program (indexedAddress ..) TT)) (postN tape hx)` as programs. `call_split` (Run:214), `dec_fresh` (Run:230), `dec` (Run:248): `runS y` has the same evaluation at every oracle (`Eqv`) as `bind (midS y) (stage)` for every state with at least one call left, where `stage z = bind (capture (program (addrS z) TT)) (fun tr => runS (updS z tr))`. `midS_ready` (Run:295): for such a state the program `midS y` ends, at every oracle, in a `ready` state with one call fewer.
- `real_runC` (Run:322), `erase_genN` (Run:340): `erase (genN tape C D)` has the same evaluation at every oracle as `runS tape D (fresh C 0 [] [] 0 initial)`. The proof is by recursion on the campaign; the sampler's public value is `fixedPublic` at every oracle (`sampleN_eval`), which is the only place a value is substituted.
- `stage_lazy` (Run:363), `chain_run` (Run:372), `genN_chain` (Run:407): for every `n`, tape, `C : CampN n`, decoder `D`, table `cur`, and every `F : View (Outcome x Bool) -> Q`,
  `lazyMean (erase (genN tape C D)) cur F = lazyG TT midY addrY updY n (fresh C 0 [] [] 0 initial, []) cur (finY tape D F)`,
  with `finY y cur = lazyMean (runS y) cur (fun s => F (log(y) ++ s.1, s.2))`; the chain state carries the log of every earlier stage. No hypothesis: the tape, campaign, decoder, table and score are arbitrary.

What this establishes: the lazy law of the real `N`-call run is the chain `lazyG` of `N` (program, honest tree) stages with the actual honest tree `perfect 18 0` at the actual leaf addresses of each call, and chain laws for `lazyG`/`lazyH` (`chain_lawH`, `lazyG_le_split`) now apply to it. What it does not: the node answers of call `m` are replaced by independent cells only on the fresh branch (`chain_lawH` needs `Extends installed cur` and `noParents`, taken from the staged table of round 198 at the point of use); the connection of the chain to the staged table and to the `XN` carrier is item 4. `lazyF` itself is not literally the chain, because `upd` there sees only the root; `lazyH` with `bad = 0` and an update that reads only `l.2` is `lazyF`.

## Item 2: transport of `NodeHit` to `PartialTree.Samples`

`AspisRR201NodeHit.lean`.
- `nodeInputsP a t tree s` (NodeHit:38): the internal node addresses of the tree under a sample `s` of `PartialTree.Samples a t tree` (the node entries of `PartialTree.log`). `nodeInputsP_proj` (NodeHit:44): on `projS a t tree x` (round 186) they are round 200's `nodeInputsG lv tree x`, given `forall p in tree.leaves, forall x, (t (a p)).getD x = lv p x`.
- `nodeHit_partial` (NodeHit:57): for `lv`, `hl : forall p, Uni (fun q : L x State => lv q.1 p q.2)`, leaf addresses `a`, installed tables `inst : L -> Table` with `forall l, forall p in tree.leaves, forall x, (inst l (a p)).getD x = lv l p x`, `internal tree = 262143` and a list `vw` of at most `Q` addresses:
  `mean over l : L of mean over s : Samples a (inst l) tree of [exists x in vw, x in nodeInputsP a (inst l) tree s] <= Q * 262143 / 2^256`.
  Proof: `mean_proj` (round 186), `nodeInputsP_proj`, `mean_prod`, then round 200's `nodeHit_call`. The bound is an average over the labels `l`; for one fixed installed table it does not hold in general (an installed leaf value can equal the suffix of an address of `vw`), so the labels of the installed hidden leaves enter as the sampled coordinates, as on round 197's carrier. This is the round 200 charge `Q * 262143 / 2^256` per call, now on the partial sample; no new term.
- `not_fresh_cases` (NodeHit:87): if `PartialFresh installed cur L` fails, `L = L1 ++ e :: L2` with either an installed address answered differently from its installed value, or a non-installed address `e.1` that is a key of `cur` or the address of an earlier entry of `L` (`e.1 in L1.map Prod.fst`). The two non-installed cases are the cache hit (view and earlier reads) and the alias inside the tree's own log.

## Item 3: the in-tree alias branch lies inside `Collision`

`AspisRR201Alias.lean`. `good_call_block` (Alias:31): for a good block list, every call block `S ++ CL` has `CL = jointLog (saltsN tape v.history) (baseN k) 18 K fixedPublic` with `k = v.history.replies.length`. `alias_in_collision` (Alias:47): for every `n`, tape, campaign `C : CampN n`, decoder `D`, oracle `K`, `iv`, `Q`, the consumer's first-read budget `firstReads emptyTable (eval K (erase (genN tape C D))).1 <= Q`, every call block of the canonical run, with the salts of the call injective on the `2^18` leaf positions: if the tree log of that call has a repeated address, then `Round56.Collision iv Q (run K (genN tape C D))`. Proof: round 176's `indexed_inputs_nodup` (repeated address implies two read inputs with equal answers and different addresses, given injective salts), `HashedInputCollision`, and round 170's `hashed_input_collision_included`. The alias branch therefore lies inside round 170's `Collision` term and adds no term. The complementary case (two leaf positions of the tree with equal salts) is the salt coincidence of round 199 (`salt_noninj_collision`, inside `Collision`); the link from per-call leaf-position injectivity to round 199's `Injective (tauEquiv n tau).2` on the staged carrier is not proved in this round.

Not covered: an address of call `m`'s tree already in the cache because of an EARLIER call's honest log (a cross-call alias): `alias_in_collision` is stated for the log of one call block. The adversary-view part of that cache hit is `NodeHit` (nodes) and `TouchLab`/`average_outside` (leaves).

## Charging table after round 201

| Term | Event | Source | Status |
|---|---|---|---|
| `C(n,2) / 2^256` | two calls draw the same seed | round 196 | existing |
| `sum_m (Qv m + 262144 Qv m) / 2^256` | derivation address or salt leaf of call `m` read before call `m` | round 196 | existing |
| `Round159.collisionEps Q` | compression collision (covers the salt coincidence, duplicate honest reads and the in-tree alias branch) | rounds 159, 199, `alias_in_collision` | existing |
| `sum_m (Qv m + 262142 Qv m) / 2^256` | `TouchLab` | round 199 | existing |
| `sum_m Qv m * 262143 / 2^256` | `NodeHit` | round 200, `nodeHit_partial` | existing; now stated on `PartialTree.Samples` (averaged over the labels) |

## Not reached

Item 4: first-bad domination for `genN` (`terminal_eligible_window`), the trees-first reorder onto `kernel_XN`'s carrier, `terminal_N` and its plug into `RR_end_collision_partition_N_average`. The next deliverable: instantiate `chain_lawH` along `genN_chain` at the staged table of round 198 (`Extends installed cur`, `noParents`), bound the non-fresh mass by `lazyG_le_split` with `nodeHit_partial`, `alias_in_collision`, `TouchLab` and the cross-call alias, then reorder the `Samples` of the `N` trees onto the carrier of `kernel_XN` (`projS`, `mean_proj`).

## Hypotheses of the new theorems

`genN_chain`: none. `chain_run`: the state has the stated number of calls left and is a start state (`fresh` or `after`). `chain_lawH`: `noParents`, `Extends installed cur`. `nodeHit_partial`: `hl` (satisfied by round 197's `leaf_uni`), `hinst`, `internal tree = 262143`, `vw.length <= Q`. `alias_in_collision`: the consumer's first-read budget, salts injective on the call's leaf positions, a repeated address in the tree log. None restricts the adversary.

## Receipts

`RR-LEAN-ROUND201-RECEIPTS.json` (search path in `RR-LEAN-ROUND201-LEAN-PATH.txt`). Accepted attempts: `rr-r201-Chain-a5` (check, exit 0), `rr-r201-Chain-a6` (emit, exit 0), `rr-r201-Run-a16` (emit, exit 0), `rr-r201-NodeHit-a2` (check, exit 0), `rr-r201-Alias-a3` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Replaced attempts (no result claimed): `Chain-a1` (exit 0 on an earlier version of the file), `Chain-a2` to `a4` (exit 1), `Run-a1` to `a15` (a1 to a14 exit 1; a15 exit 0 on a source that differed from the final one only in `#print axioms` lines), `NodeHit-a1` (exit 1, missing dependency object), `Alias-a1` (missing dependency object), `Alias-a2` (exit 1). Dependency objects of earlier rounds' unchanged sources were emitted so that the new modules could import them: `rr-r201-dep200Chain-e1`, `rr-r201-dep200NodeHit-e1`, `rr-r201-dep199Collide-e1`. `#print axioms`: all theorems above, `[propext, Classical.choice, Quot.sound]`, except `nodeInputsP_proj`, `[propext]`.

## Obligation list after round 201

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals (`kernel_XN`), interleaved phase law, two-stage pre-sampling, label freshness, `TouchLab`, salt-collision branch, node-answer freshness (`chain_law`, `chain_lawH`), `NodeHit` (`nodeHit_call`, now `nodeHit_partial`) DONE; `genN` as a chain (`genN_chain`) DONE; in-tree alias branch inside `Collision` (`alias_in_collision`) DONE; open: cross-call alias, instantiation of the chain at the staged table, `terminal_eligible_window` and first-bad domination for `genN`, the trees-first reorder onto `XN n tree`, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
