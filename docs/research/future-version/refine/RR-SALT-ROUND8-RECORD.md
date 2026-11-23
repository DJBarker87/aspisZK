# RR-SALT round 8: the trees of all three salt families in the shape; `CampaignShape3`; a generic `saved_exact`; the counting half of `TouchLab` and `NodeHit` with the real run's multipliers

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (read with `git show` only; no source is changed).

## What was proved, what stays open

Proved (five new modules, all compiled together in the X20 environment as one chain; `#print axioms` = `propext`, `Classical.choice`, `Quot.sound` or a subset for every theorem named below; no axiom, no `sorry`, no `native_decide`):

1. The trees of the three families, at the level of oracle addresses and answers (`AspisRRSalt8Trees.lean`).
   * `famAddr` (`:68`), `famValue` (`:72`), `famLog` (`:79`): the leaf input `0x10 || tag || payload || salt`, the node input `0x12 || left || right` and the log of the perfect tree of height 18 (`HashTree.perfect 18 0`, the model's honest tree) for a family `f` with payload table `pay` and salt vector `sigma`. `payFam` (`:63`) is the pinned payload grammar: four rows for C1 and C2, the folded tree's 128-byte value with 128 zero bytes from leaf `2^16` on. `famT` (`:57`) maps the family index to the tree (C1, C2, folded), whose tag is `RoundSalt2.famTag` (`famT_tag`, `:131`).
   * `famLog_length_18` (`:96`): 524,287 queries per tree (262,144 leaf and 262,143 node). `famAddr_suffix` (`:103`): a leaf address ends in its salt. `famAddr_family_ne` (`:135`): the three families have distinct leaf addresses for every payload and salt. `famAddr_ne_node` (`:144`) and `famAddr_ne_frame` (`:152`): leaf (first byte 0x10), node (0x12) and derivation (0x61) addresses are three disjoint kinds.
   * `famLog_zero_eq` (`:165`): with the model's zero payload (480 zero bytes) the family-0 tree is `Round163Core.indexedLog`/`indexedValue`, so the model's honest tree is the family-0 instance of `famLog`. `famLog_congr` (`:182`): the tree depends on the salt vector only at its own leaves.
   * `realSalts`, `realTree` (`:207`, `:212`), `realTree_length`: the salt vector of family `f`, attempt `k` of call `m` (the oracle answers at `addrR P m s k f u`) and the log of that tree, for every family and every attempt. `genR2_tree_family0` (`:227`): the tree the real run's published code builds after the sampler segment is the family-0 `realTree` at the attempt where the sampler stopped.
2. `CampaignShape3` (`AspisRRSalt8Shape3.lean:40`), `CampaignShape2` extended by `nFam` (1 to 3), the family-indexed derivation addresses `deriveF t m k f p` (family 0 is `derive`, `deriveF_zero`; each ends in the seed of its attempt, `deriveF_suffix`; `deriveF_inj`: the family, the leaf and the seed are determined; first byte 0x61, `deriveF_head`) and the payload table `pay`. Defined over a shape: `salt`, `hidAddr` (leaf input of leaf `p`), `treeLog`, `IsHid`. Theorems: `hidAddr_suffix`, `treeLog_length` (524,287), `hidAddr_ne_derive`, `hidAddr_ne_node`, `hidAddr_family_ne`.
   * Instances: `shapeN3 n` (`:152`, for `genN`: one attempt, one family, zero payload; `asShape3` `:119` builds a one-family shape from any `CampaignShape2`), `shapeR3 P acc n W` (`:224`, for `genR2`: eight attempts, three families, `deriveF t m k f p = addrR P m (tapeOf t m) k f p`, payload `payFam f (W t H m f)` for an ARBITRARY word table `W`). `shapeN3_gen`, `shapeR3_gen`: their experiments are `genN (extTape t)` and `genR2 P acc (tapeOf t)`. `shapeR3_treeLog` (`:246`): the shape's tree of attempt `k`, family `f` is `realTree`.
3. Generic `saved_exact` and the inventory (`AspisRRSalt8Saved.lean`). `canonS_call_hist` (`:37`): every call block of `canonS smp cd H k C h` carries the data of one call index in `[k, k + n)` (round 7's `canonG_call_hist` for any sampler and code). `shape2_saved_exact` (`:78`): for ANY `CampaignShape2`, every honest save of the experiment is a leaf of a call `m < n`, tree C1, the instance of call `m`, position below 262,144, whose salt is the oracle answer at the derivation address `derive t m (stop t H m * 262144 + position)`, which with its answer is in the log; a call that does not publish saves nothing. It uses only `cd_pub`, `cd_nopub`, `callRec_events`, `salt_stop`, `smp_mem`. `shape2_inventory` (`:131`): `ShapeInventory S.toCampaignShape` for every `CampaignShape2`; `shapeN2_inventory` and `shapeR2'_inventory` are its two instances (round 7's `shapeR2_inventory` is the second). `shape3_published_tree` (`:165`): for any `CampaignShape3` whose family-0 payload is zero, the tree that the published code builds after call `m`'s sampler segment is `treeLog t H m (stop t H m) 0`.
4. `TouchLab` over a shape, counting half (`AspisRRSalt8Touch.lean`). `TouchLab3 S t H m W` (`:48`): some entry of the view `W` has as its input a leaf address `hidAddr t H m k f p` of some attempt `k < nAtt`, family `f < nFam`, leaf `p < 262144` of call `m`. `suffix_guess` (`:60`, round 199's `hid_guess` for any finite index type): for a uniform vector `w` of salts and ANY family of addresses `A w c` that end in the salt of their coordinate (`A` may depend on all of `w`, in particular on payload tables that depend on the salts), the mass that a fixed list `qs` contains one is at most `|qs| * |iota| / 2^256`. `hid_guess3` (`:148`): for a shape, `nLeafC = nAtt * nFam * 262144` coordinates, the bound `|qs| * nLeafC / 2^256`. Instances: `genR2_hid_guess` (`:186`): `6,291,456 |qs| / 2^256` (8 attempts times 3 families times `2^18` leaves); `genN_hid_guess` (`:203`): `262,144 |qs| / 2^256`.
5. `NodeHit` over a shape, counting half (`AspisRRSalt8Nodes.lean`). `famNodes` (`:37`), `famNodes_length` (`2^n - 1`), `famNodes_suffix` (`:53`: a node input ends in the value of one cell of its tree), `famNodes_mem_log` (`:78`), `node_ne_derive`. `NodeHit3` (`:121`): the view contains an internal-node address of some attempt and family of call `m`. `node_guess3` (`:125`): the counting lemma with the node index type, `|qs| * nNodeC / 2^256`; `genR2_node_guess` (`:152`) has `nNodeC = 8 * 3 * 262143 = 6,291,432`; for the model `262,143`.

Multipliers (per call, per list entry, over `2^256`): hidden-leaf addresses of the real run 6,291,456 (the old model bound counted 262,142: positions `p >= 2` of one family); internal-node addresses of the real run 6,291,432 (model 262,143); the seed half (round 7, `genR2_touch`) 8 over `2^256 - 1`. `TouchLab3` counts the leaves 0 and 1 as well, so the guess half of round 206's `LFe` for `p < 2` is inside it. These are counting bounds on fixed lists; no bit figure is claimed.

Open:

* The probability bound for `TouchLab3` and `NodeHit3` under the real experiment is NOT proved. `hid_guess3` and `node_guess3` are the counting halves: they take the salt (or cell) vector as the uniform measure. What is not restated for a shape: the staged oracle `Kst` that pre-samples the derivation answers and the hidden labels of all attempts and families (rounds 198 `Kst`, `stagedTau`, `tape_stage_law`, `average_mass_staged`), the reference view (`Wst`, `tauStar`, `Kst_ref`, `touch_to_ref`, round 199) and its freshness (`fresh_coord_labels`), and round 200/201's `chain_law` (the cells of a fresh tree are independent uniform coordinates).
* `genR2`'s program queries only family 0's tree (the model's published code keeps one tree with the zero payload). The trees of families 1 and 2, and of the rejected attempts, are addresses and answers of the model (`realTree`), not queries of the program; the real prover builds them (prover.rs 321, 456-458, 465-472), so the program of the real run does not yet contain their oracle queries.
* The payload table is arbitrary: the values of the committed words (and their dependence on the oracle through the challenges) are not modelled. Every theorem above holds for every table.

## Pinned prover lines followed (881b95545d0)

* prover.rs 321: `let (c1_salts,c2_salts)=(Some(derive_private_salts(&reserved,context,hash,merkle::C1_TAG)?),Some(derive_private_salts(&reserved,context,hash,merkle::C2_TAG)?));`; 411-422: `derive_private_salts` derives `FIBRE_COUNT` salts, one per leaf index; 456: `let folded_salts=derive_private_salts(reserved,context,hash,0x72)?;` 457: `folded_leaves`, 458: `BinaryTree::new(hash,leaves)`.
* host_commitment.rs 117-161 (`Commitment::build`): `tag` is `merkle::C1_TAG` or `merkle::C2_TAG` (147-148; merkle.rs 15-16: `0x71`, `0xf1`), `salted_leaves(hash, tag, &lanes, &words, salts, &mut leaves)` (151), `BinaryTree::new(hash, leaves)` (160). 369-378 `leaf_row_bytes` (a lane contributes 4 bytes below lane 26 and 16 bytes otherwise), 380-388 `leaf_bytes` (four rows), 390-397 `salted_leaves`: `leaves[u] = aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(hash, tag, &bytes[..at], salts.get(u))`.
* prover.rs 571-585 `folded_leaves`: the 128-byte `values` hold `word[4u+s]` for `u < 1<<16` and stay zero otherwise; `private_leaf_hash_with_digest(hash,0x72,&values,salts.get(u))`.
* state_only_private_merkle.rs 40-47: `hash.digest(&[&[DOM_LEAF, tree_tag], value, salt])` with `DOM_LEAF = 0x10` and a 32-byte salt. multiproof.rs 21 and 49-51: `BINARY_NODE_TAG = 0x12`, `hash.digest(&[&[BINARY_NODE_TAG], left, right])`, 18 levels over `2^18` leaves (`LEAF_BITS`, 18).

## Obligation note

This round advances RR obligation 15 (transport to the real per-attempt derivation: the trees of all families, `CampaignShape3` and its two instances, and the generic `saved_exact` that gives the inventory of any shape) and obligation 14 (the generic `shape2_inventory` replaces the per-run proofs). It closes none of obligations 13, 14, 15: the terminal-arm probability bounds for the real run still need the staged oracle and the chain law over a shape.

## What remains before `RR_end_N_comp_F` (RR-LEAN round 217) can be stated for the real run

Available for the real run now: the END partition `shape_end_le` (round 6) with the census as an upper bound; `ShapeInventory` (`shapeR2'_inventory`); the seed collision and the derivation-address touch (round 7); the counting halves above.

Still to be done, in dependency order:

1. The staged oracle on a shape: a `Kst3` that answers the derivation addresses of all attempts and families with the salt coordinates and the leaf and node addresses with label coordinates (round 198's `stage_law`/`staged_answers` need the derivation, leaf and node address sets pairwise disjoint and each injective on a good tape; `hidAddr_ne_derive`, `hidAddr_ne_node`, `deriveF_inj` and `famAddr_family_ne` are those facts). Then `touch_to_ref`, `Kst_ref` and the reference view over the shape, which turn `TouchLab3` on the staged oracle into the fixed-list event of `hid_guess3`.
2. The lazy chain over a shape (round 201's `chain_law`, `postN`, `lazyH_root`), with the tree of every family in the chain: the real run's program must then query all three trees of the accepted attempt (and the trees of rejected attempts that the prover builds before rejection), which changes `genR2` (a `genR3`) and every theorem that names its call record.
3. `LFe`, `ALe` and the alias/duplicate terms of rounds 205 and 206 over the shape (the repeated-address events of the three trees; the family-separation lemmas are in place), the `Pal` and birthday row for 3 trees per attempt, and round 207's `RR_end_N_of_fresh` (the average over tapes) with `nSeed` and `nAtt` in the collision and touch terms.
4. The terminal and outside estimates (round 211/214's `RR_end_N_composed` components), the FreshKS term with the real census (`n * (8 * 786432 + 1)` sampler reads), and the compression bookkeeping of rounds 214 to 217 with the real counts.
5. Out of scope here (named): the real program; any bit figure.

## Hypotheses

None added. `CampaignShape3` is a list of model facts, each a theorem about one honest experiment; it is not a hypothesis of any security theorem and has no field stating a probability or a security conclusion. `suffix_guess`, `hid_guess3` and `node_guess3` take the address-family property (`A w c` ends in `w (e c)`) as a premise; it is a theorem for the instances (`famAddr_suffix`, `famNodes_suffix`). Nothing restricts what the adversary submits or queries; the view is a fixed list of any length.

## Proof hygiene and compile notes

First compiles of each module failed once or twice on elaboration details and were corrected before the receipted compile: `famT` as an `if` under the classical decidability instance blocked `rfl` (replaced by a `match`); the first-byte fact for the 138-byte frame uses `Round123.salt_domain` (a direct `decide` on the ascii constant does not reduce); structure-valued goals mentioning `(shapeR2' P acc n).Tape` blocked `rw` (replaced by stand-alone lemmas on `Fin (8 n) -> NZ`, `r3_zero`, `r3_suffix`, `r3_inj`, as in round 7); an unused `if_congr` rewrite was replaced by `congrArg mean (funext ..)`. No raised recursion limit in any module. Those failed attempts are not evidence.

Reused, not recompiled: every module of rounds 1 to 7 and of RR-LEAN, by reference (the lane's own objects first, then the main RR lane's overlay, read only).

## Landing check

`review_landing.py HEAD origin/future-version`: exit status recorded in the commit message and the handoff that follow it.

## Receipts

`RR-SALT-ROUND8-RECEIPTS.json`; path-list file `RR-SALT-ROUND8-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the same environment as round 7). Source revision of the compiled tree: ca14a3cf366 (origin/future-version merged into the round 7 tree) plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. The five compiles below are one chain, each module against the object of the one before it.

| module | source sha256 | attempt | kind | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|---|
| AspisRRSalt8Trees | 43a06ddd08007129aec3e13f3a14c8917cbe0d51d101f8e38eb8da85cd0d814f | rr-salt-s8-t5-b1 | emit | 0 | 0:03.00 | 4781380 | 0 |
| AspisRRSalt8Shape3 | f77fe728f8f4b74c91d0a26e40e61fd1551eafe5a5471e387b7e75440e778fee | rr-salt-s8-s5-b1 | emit | 0 | 0:03.26 | 4798756 | 0 |
| AspisRRSalt8Saved | 90729fce0581b793c7b48eb88222051dfb96d1a496d0f00f2d557a76413cada4 | rr-salt-s8-v5-b1 | emit | 0 | 0:02.11 | 4785368 | 0 |
| AspisRRSalt8Touch | 87c4286d9bc9ed4867658626f9625d09ccc544b994b4e1967e7b178db285afd3 | rr-salt-s8-h5-b1 | emit | 0 | 0:02.39 | 4792708 | 0 |
| AspisRRSalt8Nodes | 5c0770ff5d6b38de30f74976e3c8b6c3348e431d1307b385e4ea3a4b74721df2 | rr-salt-s8-n5-b1 | check | 0 | 0:02.11 | 4783248 | 0 |

Out of scope: the real program; any bit figure.
Status: target not yet established.
