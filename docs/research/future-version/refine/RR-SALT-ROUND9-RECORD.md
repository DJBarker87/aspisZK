# RR-SALT round 9: the node tag as a parameter of the tree grammar; the staged oracle `Kst3`, `touch_to_ref` and the probability half of `TouchLab` over a shape, with the real run's terms

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Proved (six new modules plus one dependency emitted; X20 environment; every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` or a subset; no axiom, no `sorry`, no `native_decide`):

1. The node tag as a parameter (`AspisRRSalt9Trees.lean`). `nodeAddrT τ l r = [τ] ++ bytes l ++ bytes r` (`τ : Fin 256`; `nodeAddrT_default`: at `0x12` it is `Fixed.nodeAddress`), `famValueT`, `famLogT`, `famNodesT` (round 8's grammar with `nodeAddrT τ`); `famValueT_default`, `famLogT_default` (at `0x12` they are round 8's `famValue`, `famLog`). For every tag: `famLogT_length_18` (524,287), `famNodesT_length`, `nodeAddrT_suffix` (a node address ends in its right child), `nodeAddrT_inj`, `famLogT_congr`, `famNodesT_suffix`, `famNodesT_mem_log`; kind separation `famAddr_ne_nodeT` (premise `τ ≠ 16`), `nodeAddrT_ne_frame` (premise `τ ≠ 97`), `nodeAddrT_ne_of_tag`. `CampaignShape3T n` is `CampaignShape3 n` with the field `nodeTag` and those two inequalities; `withNodeTag`, `shapeN3T`, `shapeR3T` (any admissible tag), `shapeN3T0`, `shapeR3T0` (tag `0x12`); `treeLogT`, `nodeAddrsT`, `NodeHit3T`, `treeLogT_length`, `hidAddr_ne_nodeT`, `nodeT_ne_derive`, `treeLogT_default` (at `0x12` it is round 8's `treeLog`), `node_guess3T` (counting half of `NodeHit3` for any tag, multiplier `nAtt * nFam * 262143`). The `gen` field is still the underlying experiment, whose program builds its tree with `0x12`; for another tag the program that queries the tree changes (a later round), so the tag parameter models the tree and its addresses only.
2. The view under two oracles over any shape (`AspisRRSalt9View.lean`): `canonS_prefix_oracle`, `viewS_oracle`, `viewS_consistent`, `viewS_ref` (round 195's lemmas for any sampler and code family).
3. The staged oracle over a shape (`AspisRRSalt9Stage.lean`). Index `Ix S = Fin n x Fin nAtt x Fin nFam x Fin 262144`; `DA` (derivation address), `HA` (leaf address `0x10 || tag || payload || salt` for salts `vals`), `stagedT3`, `Kst3` (derivation answers, then leaf labels, then the background oracle); `DA_inj`, `HA_inj`, `DA_ne_HA`, `staged_ans`, `Kst3_off`, `hidAddr_staged` (the shape's `hidAddr` on the staged oracle is `HA`), `shape_stage_law` (round 166's adaptive pre-sampling at the shape's address maps, for a tape with injective seeds). `ShapeOK S` (three facts about the tables: `deriveF` reads the tape through the call's slot; the payload does not depend on the oracle; it reads the tape through the call's slot).
4. The reference view and `touch_to_ref` (`AspisRRSalt9Touch.lean`). `Rrest` is the oracle that answers the other calls' derivation and leaf addresses and the background elsewhere; it is a function of the coordinates outside call `m` (`Rrest_congr`), so `Wref` (the view before call `m` under it) does not depend on call `m`'s seeds or salts (`Wref_congr`); no Hilbert-choice replacement coordinate is needed. `Kst3_ref`: off call `m`'s addresses `Kst3` is `Rrest`. `touch_to_ref`: for injective seeds and salts, if the view before call `m` on the staged oracle contains a leaf address of call `m` (`TouchLab3`), the reference view contains a derivation or leaf address of call `m`.
5. The probability half of `TouchLab` (`AspisRRSalt9Mass.lean`, `AspisRRSalt9Real.lean`). `touch_mass3`: for every shape with `ShapeOK`, background oracle `H`, campaign `C`, decoder `D`, call `m` and view-length count `Q`, the mean over seeds, salts and labels of "seeds injective, salts injective, `TouchLab3` on `Kst3`" is at most `nAtt * Q / |Car| + Q * (nAtt * nFam * 262144) / 2^256`. Real-run terms: `genN_touch_mass3` gives `Q/2^256 + 262144 Q/2^256`; `genR2_touch_mass3` gives `8 Q/(2^256 - 1) + 6,291,456 Q/2^256`, for every payload table `W` with `WOK W` (oracle-independent, reads the tape through the call's seeds). `shapeN3_ok`, `shapeR3_ok`. The seed half and the leaf half are one-coordinate guesses (`seed_one`, `leaf_one`, round 7's `adaptive_guess_gen`) summed over the `nAtt` seed and `nAtt * nFam * 262144` salt coordinates of call `m`. The budget `Q` counts log entries; it does not constrain what is submitted or queried.

Open:

* The probability half of `NodeHit` is not proved. For one fixed oracle table the event can have mass 1 (a table answering every node address with a constant), so the statement is an average over the lazily sampled node answers, which is round 201's `chain_law` over a shape. The counting half and its real-run multiplier (6,291,432 per list entry over `2^256`, `genR2_node_guess`, round 8; `node_guess3T` for any tag) are unchanged.
* The lazy chain and `chain_law` over a shape (rounds 200 to 201) and a `genR3` that queries all three trees: not started.
* Payload tables that depend on the oracle (the challenge-dependent words of the second and folded commitments of the real prover): the leaf addresses then depend on oracle answers and the two-stage law does not apply; `WOK` excludes them. This needs the chain.
* The non-injective branches (two seeds, or two oracle-answer salts, coincide) are not part of the event; they are the seed-collision term (round 7) and round 170's Collision term.
* Out of scope: the real program; any bit figure.

## Hypotheses

`ShapeOK S` (model facts about the address and payload tables, proved for the two instances; not a security premise); `WOK W` for the real run's payload table; the count `Q`. Nothing restricts what the adversary submits or queries.

## Obligation note

Advances RR obligation 15 (transport to the real per-attempt derivation: the node tag as a parameter; the staged oracle, the reference view and the `TouchLab` probability half over a shape, with the real run's terms) and, for `TouchLab`, obligation 14. Closes none of obligations 13, 14, 15: `NodeHit`, the lazy chain and oracle-dependent payloads remain.

## Compiles

Search path: `RR-SALT-ROUND9-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the round 8 environment). Source revision of the compiled tree: 1700fa1c729 plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND9-RECEIPTS.json`. Each module was compiled against the objects of the ones before it; earlier modules and RR-LEAN objects were reused by reference. `AspisRRSalt7Seeds` (unchanged round 7 source, receipted there as a check compile) had no object and was emitted once as a dependency.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt9Trees | 9d1f9f98665427e5f19e1a5985a9e82fc3c1377fd18a97aa51780688d63dff1f | rr-salt-s9-t1-e1 | 0 | 0:02.78 | 4814984 | 0 |
| AspisRRSalt9View | 92f34b6b312abd357fa23c64c93102770a4fcf318a400fd5c8381243bca8f8bb | rr-salt-s9-v1-e1 | 0 | 0:01.82 | 4781592 | 0 |
| AspisRRSalt9Stage | 34a65bcdf6029077118a148e8e956afaf6fae502d0bb82705cd9baa75467b65c | rr-salt-s9-g1-e1 | 0 | 0:01.95 | 4795480 | 0 |
| AspisRRSalt9Touch | d6bb14bb289549a597b7b89dd2b0d7eb3ededd95868bd9904a46785e257dd403 | rr-salt-s9-r1-e1 | 0 | 0:01.99 | 4788048 | 0 |
| AspisRRSalt9Mass | c9196019bd71cf9b5f8899dc2e2f07804a32dae9fe1fc15153147e3a5e779bf1 | rr-salt-s9-m1-e1 | 0 | 0:02.13 | 4809620 | 0 |
| AspisRRSalt9Real | 0c440425314e4d07de1d964b6251290034864e81c5178f995e1b1e1d4ab78c82 | rr-salt-s9-x1-e1 | 0 | 0:01.87 | 4789664 | 0 |
| AspisRRSalt7Seeds (dependency) | 33b898a46e38374929135132347b6f250da49285c21a369da867b478ccd9e39c | rr-salt-s9-dep-seeds-e1 | 0 | 0:02.70 | 4805816 | 0 |

Development compiles that failed (a missing import, a decidability-instance mismatch, heartbeat timeouts in a `calc` over `let`-bound terms; the replacement was top-level lemmas `seed_one`, `leaf_one`) are not evidence. No raised limits in any module.

## Landing check

`review_landing.py HEAD origin/future-version` (head c7198a92811): landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
