# RR-SALT round 6: the END partition with the sampler census as an upper bound; the block decomposition of the real run `genR2`; an interface `CampaignShape` that `genN` and `genR2` both satisfy

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0. No client or prover source is read or changed in this round.

## What was proved, what stays open

Proved (all compiled in the X20 environment, `#print axioms` = `propext`, `Classical.choice`, `Quot.sound` for every theorem):

1. `AspisRR.RoundSalt6.RR_end_collision_partition_le` (`AspisRRSalt6Partition.lean:117`): round 170's `RR_end_collision_partition` with the premise `forall H, Round75.samplerReads H T = Q_S` replaced by `forall H, Round75.samplerReads H T <= Q_S`. Every other premise and the conclusion are those of round 170. The equality is used in exactly one place at mass level, round 119's / round 165's `accepted_residual_bound`, pointwise in `H`, to bound a constant integrand by `Q_H + Q_S + 1111`; there an upper bound suffices (`operational_count_le`, `accepted_residual_bound_le`, `residual_bound_one_le`). Equality is not essential anywhere. The other modules of rounds 75 to 170 that carry the equality are not called by this composition, so none of them was ported.
2. The block decomposition of `genR2` (`AspisRRSalt6Blocks.lean`): `canonG`, `GoodG`, `canonG_facts` (:146), `genR2_blocks` (:222), `call_blockG` (:239), `call_shapeR2` (:294), `call_block_shapeR2` (:316), `entry_classification` (:329), `viewB` (:352), `viewB_eq`, `viewB_congr`, `viewB_update`.
3. `CampaignShape` (`AspisRRSalt6Shape.lean:94`), generic block decomposition and census (`AspisRRSalt6Generic.lean`), `shapeN` (`AspisRRSalt6ShapeN.lean:22`), `shapeR2` (`AspisRRSalt6ShapeR2.lean:37`), and a table of the 224 `genN`-specific theorems (`RR-SALT-ROUND6-TABLE.tsv`).

Open: `ShapeInventory (shapeR2 P acc n)` (the fresh-salt inventory of the real run); the value-level model of the trees of families 1 and 2 and of the tree queries of rejected attempts; the terminal arm, alias, leaf and node terms for the real run; the uniform-tape (mean) form of seed independence for the real run's carrier; the real program; any bit figure.

Where this round stopped: after all three items; item 3 is complete as an interface, with the real run's inventory named as the first blocker.

## Obligation note

This advances RR obligation 13 (the END composition: the final bound now takes the sampler count as an upper bound, which the real run needs) and obligation 15 (transport to the real per-attempt derivation: an interface both runs satisfy, and a block decomposition of the real run). It closes none of obligations 13, 14, 15.

## Item 1: the partition with `samplerReads <= Q_S`

`operational_count_le`: for `samplerReads H T <= Q_S` and the hash budget, `Round117.gateCount (Round72.cuts H T [] []) <= Q_H + Q_S + 1111`. Proof: round 119's `operational_count` at `Q_S := samplerReads H T` (with `rfl`), then `omega`.

`accepted_residual_bound_le`, `residual_bound_one_le`: statements of round 165's terminal-only `accepted_residual_bound` and `residual_bound_one` with `<= Q_S`; the bodies are those of round 165 with `operational_count_le`.

`RR_end_collision_partition_le`: statement of round 170's `RR_end_collision_partition` with `(forall H, Round75.samplerReads H T <= Q_S)`; body copied, calling `residual_bound_one_le`. Hypotheses: those of round 170 (honest-run classification, first-read budget, hash-call budget, the fresh-salt inventory, the terminal and outside estimates), one weakened.

What it does not show: that the other premises hold for `genR2`; any bit figure.

## Item 2: the block decomposition of `genR2`

A log entry of `genR2` lies in an adversary block (`Blk.adv`, one per read), in the block of one honest call (`Blk.call S CL v`: `S` is the whole sampler segment, all attempts read and the tail read; `CL` is the code's log, empty for an exhausted call), or in the verifier tail `V`. `canonG cc P acc tape H k C h` is defined by recursion on the campaign from round 3's step functions.

* `canonG_facts`: for every code family `cc`, campaign, call index and history, the game's log, origin list and visit list are the flattened blocks, there are exactly `n` call blocks, and `GoodG` holds.
* `genR2_blocks`: the experiment's log is the flattened blocks followed by `V`, the origin list is the flattened origins followed by `V.length` verifier origins, the visit list is the visits with `extendCall V`, there are `n` call blocks.
* `GoodG`: the `k`-th call block has `S = (stepPR ..).1`, public input `fixedPublic`, a history of `k` replies, the call record and `CL` of the code run on that history, and `after` the later blocks' log.
* `call_shapeR2`: the real call has two shapes. If `exhaustedR` holds, `CL = []` and the reply is `none`. Otherwise `CL` is the published log of the accepted attempt's salts and the call record is round 3's `callRecR`. In both, `S` is `loopLog .. 0 7 ++ [([], H [])]` with `786433 <= S.length <= 6291457`.
* `call_block_shapeR2`: the `m`-th call block follows exactly `m` call blocks and has the shape. `entry_classification`: every entry is in an adversary block, in a call block's `S` or `CL`, or in `V`.
* `viewB` is the view before call `m` read from the blocks; `viewB_eq` identifies it with round 4's `viewG`; `viewB_congr` and `viewB_update` give invariance under the seeds of call `m` (round 4's `callCodeR2_congr` is the locality of the code).

What this does not show: any probability bound; `genN`'s `saved_exactN` analogue (item 3).

## Item 3: `CampaignShape`

Design note. The chain of rounds 196 to 211 uses `genN` in two ways. (a) 32 declarations of the foundation layer (modules `AspisRR196_191*` to `196_194*`), referenced directly by the other 187 `genN`-specific theorems: the definitions `genN`, `sampleN`, `callCodeN`, `deriveN`, `baseN`, `saltsN`, `inputsN`, `callRecN`, `Good`, `Facts`, `canonBlocks`, `viewN`, `stepP`, `stepC`; and the theorems `callN_classified`, `deriveN_inj`, `deriveN_split`, `deriveN_congr`, `deriveN_slice`, `sampleN_eval`, `sampleN_length`, `sampleN_congr`, `callN_eval`, `callCodeN_congr`, `genN_blocks`, `canon_facts`, `good_split`, `viewN_congr`, `saved_exactN`, `sampler_entries_narrow`, `RR_end_collision_partition_N`. (b) Everything else is stated through those. The list was computed mechanically (`AspisRRSalt6Audit`, direct-use edges of the closure of `RR_end_N_comp`); the counts below are by statement and direct use, not by re-proving.

`CampaignShape n` (`AspisRRSalt6Shape.lean:94`) is a structure of model facts about one honest experiment given by a tape-indexed sampler family `smp` and code family `cd`:
* seed independence: `smp_local`, `cd_local` (sampler and code of call `k` read the tape only at call `k`);
* `smp_public` (the sampler's public output is `fixedPublic`) and the census `smp_len` (segments of length at most `sampleLen`; an upper bound);
* the structural premises of the generic END theorem on the code: `provider`, `law`, `srcBudget`, `classified`;
* per-call tree addresses: `derive`, `derive_local`, `derive_slice` (the address carries the seed `seedAt`), `derive_inj` (equal addresses have equal positions and equal carried seeds), and `idx_ext` (position and attempt determine the address index).

It is not a hypothesis of any security theorem and has no field stating a security conclusion. Theorems about every shape: `shape_blocks` (block decomposition, via `canonS_facts` and `genS_blocks` of `AspisRRSalt6Generic`, proved for any sampler and code with public output `fixedPublic`), `shape_census` (`samplerReads <= n * sampleLen`), `shape_view_congr` (the view before call `m`), `shape_address_inj` (on good tapes), `shape_end_le` (the END theorem with the census as an upper bound). `ShapeInventory S` (round 160's inventory for every good tape and campaign) is a proposition, not a field.

* `genN` satisfies it: `shapeN n` (tape `Fin n -> State`, `extTape`; census 262145 per call). Every field is an earlier theorem; `shapeN_gen` (the shape's experiment is `genN (extTape t) C D`), `shapeN_good` (good tapes are the injective seed vectors), `genN_census_le`, and `genN_inventory : ShapeInventory (shapeN n)` (round 1's `fresh_salt_inventoryN`).
* `genR2` satisfies every field: `shapeR2 P acc n` (tape `Fin (8 * n) -> NZ`, `tapeOf`; code `callCodeR2`; census `8 * 786432 + 1`; family-0 addresses of the eight attempts with index `262144 * k + position`). `genR2_census_le` and `genR2_view_congr` are its instances. `ShapeInventory (shapeR2 P acc n)` is NOT proved.

Which of the 224 become generic (`RR-SALT-ROUND6-TABLE.tsv`; 37 are foundation-layer theorems, 187 are consumers):
* Foundation layer: 17 are replaced by shape fields or generic theorems; 15 are instance-level helper lemmas (not referenced from outside the layer); 5 are not in the shape (`callN_eval`, `deriveN_split`, `sampleN_eval`, `sampler_entries_narrow`, `saved_exactN`).
* Consumers: with the compiled shape, 58 of 187 depend on the foundation layer only through shape items and become generic; 129 stay `genN`-specific. They are blocked by `saltsN` (20 directly, more through other consumers), `inputsN` with `sampleN_eval` (11), `callRecN` (7), and indirectly. Adding fields for the salt function `salts` and its address rule (`salts t h b i` is the table value at the derivation address of the accepted attempt), the call-record shape of the code, and the sampler's log form would make 157 of 187 generic; adding the address layout (`deriveN_split`) and entry widths, 183 of 187; the last four depend on `saved_exactN`. For `genR2` the salt rule is not `deriveN`'s: `saltsR` reads the family-0 address of the attempt `accIdx` chose, so these fields are history-dependent and are exactly the content of the real run's inventory.

Whether `genR2` can satisfy it: the compiled shape, yes (`shapeR2`). The extended shapes and `ShapeInventory`: not shown; the first blocker is the identification of every honest save of the real run with a leaf of call `m` whose salt is the table answer at the accepted attempt's address (round 4's `saltsR_stop`, `accIdx_coherent` and this round's `call_block_shapeR2` are the ingredients).

What the table does not show: that a consumer classified generic is re-provable over the shape (the classification is by statement and direct use, over the dependency graph of the closure of `RR_end_N_comp`); that the `genR2` fields give any bound.

## Hypotheses

None added. `shape_end_le` and `RR_end_collision_partition_le` keep the premises of round 170 (honest-run classification, budgets, inventory, terminal and outside estimates). No axiom, no `sorry`, no `native_decide`, no structure field carrying a security conclusion.

## Proof hygiene and compile notes

Changed sources that are not receipts: `AspisRRSalt6Partition` a1 (a `let`-unfolding in `omega`); `AspisRRSalt6Blocks` a1 to a6 (a rewrite after `simp only [CampN.toAdv]`, a `rfl` at a structure-valued equality that exceeded the recursion limit and, in a3, a6 and probes, a kernel memory error at the call case of `canonG_facts`: the cause was a `GoodG` goal with projections of an invocation literal checked by structure eta; replaced by `goodG_call_intro` stating the fields as variables, after which the module compiles in 4.9 s); `AspisRRSalt6ShapeN` a1 to a3 and `AspisRRSalt6ShapeR2` a1 (recursion depth at definitional unfolding of `shapeN`/`shapeR2`, replaced by `simp only [shapeN]`-style rewriting); `AspisRRSalt6Audit` a1 to a5. None was rerun unchanged. The kernel-memory attempts peaked at 6.8 GiB resident under the 8 GiB cap and were restructured, not rerun larger.

## Landing check

`review_landing.py HEAD origin/future-version`: exit status recorded in the commit message and the handoff that follow it.

## Receipts

`RR-SALT-ROUND6-RECEIPTS.json`; path-list files `RR-SALT-ROUND6-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2) for all modules except the audit, and `RR-SALT-ROUND6-LEAN-PATH-KS.txt` (sha256 51ec7526892c72b6fa35ad13c84b76564bf2975ceeb17d3296a30633ced5bfe7) for `AspisRRSalt6Audit`. Source revision of the compiled tree: f6c3461251ff5eadeaafbdce9192974302f138cc plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Objects of rounds 1 to 5 and of RR-LEAN (up to round 214) were reused by reference, from sources whose hashes equal the committed files.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt6Partition | edf66e00bbee7536b820fc980e12052f19e6cd3d99024a9532202179d945383b | rr-salt-s6-part-a2 | 0 | 0:05.64 | 4577820 | 0 |
| AspisRRSalt6Blocks | 58c34f824b5043d71ce6765394b0c4b628bd93305745d88a24bdc1a3788cfd7e | rr-salt-s6-blocks-a7 | 0 | 0:04.87 | 4735256 | 0 |
| AspisRRSalt6Generic | 35f184cf67c9709d9ae6614349d1eae7bb9c7c7c7046b7a2154a566aa3bf26b6 | rr-salt-s6-generic-a1 | 0 | 0:03.47 | 4707640 | 0 |
| AspisRRSalt6Shape | 2fd734d3721f3e891fea64e804947cd51bbf3b8ac5608e6569bcae24d7eaa89a | rr-salt-s6-shape-a2 | 0 | 0:06.39 | 4725260 | 0 |
| AspisRRSalt6ShapeN | 8689b754a14a94fdb3f09ab0cd57833de133f787b41942fc87451056faab5ba8 | rr-salt-s6-shapen-a4 | 0 | 0:03.71 | 4700524 | 0 |
| AspisRRSalt6ShapeR2 | 1a1d05c874413dd3a28ac352225a9d683aba3fa8299b6ecaa5dc5499b83bed22 | rr-salt-s6-shaper2-a2 | 0 | 0:03.61 | 4722708 | 0 |
| AspisRRSalt6Audit | 09b1f5c07fcf8cef59ccb5a8594bfa50e053127109796c76ff1d104c4af0a09a | rr-salt-s6-audit-a6 | 0 | 0:06.75 | 4755404 | 0 |

`#print axioms` of every theorem named above: `propext`, `Classical.choice`, `Quot.sound`.

Out of scope: the real program; any bit figure.
Status: target not yet established.
