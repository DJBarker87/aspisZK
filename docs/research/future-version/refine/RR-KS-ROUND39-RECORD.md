# RR-KS round 39: unrestricted merged-level refinement counterexample

Proved a counterexample to the requested all-input value refinement: the item-29 emitted `merged_level` succeeds on the index prefix `[1, 0]` even with an empty sibling slice, while the nodeC model returns `none` on the corresponding live list and empty sibling bytes. Open: a caller-connected refinement on the ordered structural domain, deployed-verifier separation, nodeC cut recovery, word alignment, failure-or-collision transport, and the campaign figure. This advances the D4 campaign theorem obligation by identifying an indispensable domain distinction. The real program and any bit figure are out of scope.

The target is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRRKS39Counter.lean:13` proves `(0#u32 = (1#u32 ^^^ 1#u32)) ∧ ¬ paired 1 0`. The emitted test accepts this descending pair, while the model's `paired` requires an even first index and its successor. `model_unsorted_empty` (:19) states, for every oracle `H` and states `a b`:

```lean
(eval H (level separatedNode 2 [(1,a),(0,b)] [])).2 = none
```

`emitted_unsorted_step` (:26), `emitted_unsorted_loop` (:46), and `emitted_unsorted_merged_level` (:61) establish the emitted body, loop, and dispatch outcomes. Their full statements are in the cited source. The last says that for every `H`, `cur`, `nxt`, and `slot`, under `RuntimeSha256Value.digest H`, there exist `idx'` and `nxt'` such that the emitted `merged_level` on `exampleIdx`, count 2 and cursor 0 returns `.ok (some (1, 0), idx', nxt')`. `exampleIdx` (:23) begins with 1, 0. Taking the slot empty and taking `a` and `b` to represent the first two current digests gives matching inputs with different success/failure outcomes. This is a source-to-model counterexample for the unrestricted function domain; it does not establish that an unsorted list reaches this helper through the deployed caller.

The model and arithmetic results have no propositional hypotheses. The three emitted results use only the named `RuntimeSha256Value.digest H` contract for the SHA-256 value; no premise constrains the adversary. The external constants in their axiom audits are `solana_sha256_hasher.hashv` (RuntimeSha256Value) and `solana_hash.Hash`, `solana_hash.Hash.to_bytes` (SdkTypeModels). No platform-width premise is used.

A corrected candidate refinement needs a structural invariant including strictly increasing live indices and bounds connecting the fixed arrays, count, cursor, and model list. The prior old-layout invariant `AspisMerkleLevelLoop.level_loop_model` explicitly uses ordered pending indices. Its item-29 counterpart, its caller attachment, and failure cases are not proved here. Ordering is a helper-domain condition to be established from the actual caller, not an assumption on what an adversary submits or queries. Value equality alone does not prove equality of oracle traces.

The focused X20 compile with the item-29 on-chain package is recorded in `RR-KS-ROUND39-RECEIPTS.json`; the ordered search path is `RR-KS-ROUND39-LEAN-PATH.txt`. Earlier objects were reused. landing check exits 0.

Stopped in item 1 after the counterexample and identification of the corrected domain. The ordered refinement remains open. Item 2's terminal arm and item 3 were not reached; no recovery or campaign theorem is claimed.

Status: target not yet established.
