Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 191, `RR_end_collision_partition_N`, whose hypothesis `outside : OutsideTarget (genN tape C D) D eps_outside` is the adversary-origin arm named in the brief).
Terminal-arm target: NOT proved for N calls (unchanged from round 191; proved for the two-call campaign in round 188). `OutsideTarget` for N calls is NOT proved: item 4 is not started. This round proves item 1 in full and the two ingredients of item 2 (a deterministic prefix-independence theorem and the product/marginal law of the seed coordinates); their composition for one canonical view function is open. Items 3 and 4 are not started.

# Round 193

Seven new modules under `lean/refine/` (`AspisRR193Blocks`, `Classify`, `Owner`, `Param`, `Prefix`, `Seed`, `Marginal`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: the N-call visited-call classification (proved)

Objects (`AspisRR193Blocks`). `Blk` is one block of the experiment: `adv L` (a run of adversary reads) or `call S CL v` (an honest call: its sampler segment `S`, its simulator segment `CL`, its visit `v`). `Good tape H bs k` asserts, for the `i`-th call block of `bs` (call number `k+i`): `S = (eval H (sampleN tape (k+i) 0)).1`; `v.publicInput = fixedPublic`; `v.history.replies.length = k+i`; `v.call = callRecN tape H v.history (k+i)` (the call record of call `k+i`, computed from the history at the call); `CL = jointLog (saltsN tape v.history) (baseN (k+i)) 18 H fixedPublic`; `v.after` is the log after the block.

Theorems, every one for every campaign `C : CampN n` (every interleaving of adversary reads and honest calls, every reply function), every tape, oracle and decoder:
- `game_call_data` (Blocks:72): the run of one honest call of the game, all four components explicit, for an abstract sampler and code (the concrete instance is not unfolded; an earlier attempt on the concrete terms exhausted the kernel and was replaced by this generic form).
- `game_blocks` (Blocks:150): for `h.replies.length = k`, the log, origin list and visit list of the game from `C.toAdv k` are `bs.flatMap Blk.log`, `.orig`, `.vis` for a block list `bs` with exactly `n` call blocks and `Good tape H bs k`.
- `genN_blocks` (Classify:39): the same for `genN`, with the terminal verifier's log `V` appended (origins `verifier`) and the visits extended by `V` (`Round97.extendCall`); the experiment wrapper is `run_experiment_full` (Classify:26).
- `call_block` (Classify:59), `good_split` (Owner:97): the `m`-th call block follows exactly `m` earlier call blocks (`(pre.filter isCall).length = m`) and carries the data of call `m`.
- `saved_exactN` (Owner:149): every `Round67.HonestSave` of the visits of `genN tape C D` is a leaf of one call: there are `m < n` and a history `h` with `h.replies.length = m`, `l = Round173.callLeaf (saltsN tape h) (baseN m) H 18 l.position`, `l.position < 2^18`, `l.instanceId = (baseN m).instanceId`, `t = Tree.C1`. This is the N-call analogue of round 188's `saved_exact`.
- `entry_ownerN` (Owner:178): every log entry of `genN` is in exactly one of: the terminal verifier's tail; an adversary block (origin `adversary`); the block of call `m < n` with `m` the number of call blocks before it (origin `sampler` on the first `|S|` entries of the block, `simulator` on the rest). The call block's `S` is call `m`'s sampler log and its `v.after` is the log after the block.

What this establishes: which honest call (if any) a log entry or a saved leaf belongs to, for every N and interleaving, as a model-level statement about `genN`. What it does not: any probability bound, the first-read relation of a leaf address (item 4), or the adversary-origin arm itself.

## Item 2: seed independence (two ingredients proved; composition open)

(a) `AspisRR193Param` (the sampler reads one coordinate). `sampleN_congr` (Param:93): for tapes with `tape a = tape' a` the sampler program of call `a` has the same evaluation. `callCodeN_congr` (Param:108): the published code of call `a` run on a history with `a` earlier replies has the same evaluation for tapes that agree at `a`. Reason, checked by induction on the tree height: `indexedLeaf` sets `salt := σ base position`, so every definition applies the salt function only to the call's own base leaf (`leaf_congr`, `value_congr`, `log_congr`, `build_congr`, `events_congr`, `jointLog_congr`, `jointRun_congr`); `saltsN` reads the tape only at `b.instanceId.attempt` (`salts_congr`, `base_attempt`).

(b) `AspisRR193Prefix`/`Seed` (the view before call `m` is computed without seed coordinate `m`). `prefix_agree` (Prefix:178): for any oracle, campaign and two tapes that agree below `m`, there are block lists for the two tapes (with the `game_blocks` facts) whose blocks before the `m`-th call block agree (`BlkEq`: adversary reads, and for calls `0..m-1` the sampler and simulator segments, public input, history and call record; the visit's `after` field is excluded because it contains later calls). `seed_independent_blocks` (Seed:64) and `seed_independent_view` (Seed:118) state this for `genN`: there are a common log prefix `L` and common origin prefix `O` with `|O| = |L|`, the two logs are `L ++ R`, `L ++ R'` and the two origin lists `O ++ OR`, `O ++ OR'`, and for `m < n` the remainder starts with call `m`'s own sampler segment (`R = (eval H (sampleN tape m 0)).1 ++ _`, same for `tape'`). In particular `tape' = Function.update tape m s` gives the same view `L` for every `s`. This is a deterministic statement per oracle. It is not a probability statement.

(c) `AspisRR193Marginal`. `mean_split_coord` (Marginal:19), for every finite nonempty carrier `A` and every `a`: if `V : (Fin a -> A) -> α` satisfies `V (update t i s) = V t` then, for every `G`, `mean_t G (V t) (t i) = mean_t mean_s G (V t) s`. This is the product law: a function of the tape that does not read coordinate `i` is independent of coordinate `i`, which is uniform and fresh. Proved by induction on `a` from `Round102.mean_fin_succ`.

OPEN, the composition of (b) and (c). `seed_independent_view` gives the common prefix `L` as an existential over block decompositions, not as a function of the tape; `mean_split_coord` needs `V` as a function with the update-invariance. Two routes were examined and not written: a canonical block function by recursion on `C` (then `before m` of it is a function of the tape, and `prefix_agree` applies to it), or the visit's history log as the canonical view (needs the invariant `h.log = (earlier blocks).flatMap log` through `game_blocks`). The block boundary cannot be read off the log alone, because an adversary may read a later call's derivation address before the call starts (`first_read_is_sampler_address`, round 191); the composition therefore has to go through the block structure.

## Items 3 and 4

Not started: no fresh-answer lemma, no seed-test or salt-guess arm, no `OutsideTarget` for N calls, no constant. The corrected form recorded in round 192 stands (sum over adversary reads of the number of calls still to come, at most `Qa * N`, times `(1 + 262,144)/2^256`, as an average over the tape); nothing in this round changes it. No counterexample was found to any statement of items 1 to 4 as worded.

Obligation list after round 193:

1. to 8. as after round 186.
9. as after round 191.
10. as after round 186.
11. as after round 189 for two calls. For N calls: sampler-origin arm DONE structurally (round 192); the visited-call classification DONE (`saved_exactN`, `entry_ownerN`); seed-independence ingredients DONE (`seed_independent_view`, `mean_split_coord`); composition into one law, the fresh-answer lemma and the adversary-origin arm OPEN, in the averaged form with `Qa_sum`.
12. as after round 189.
13. as after round 191.
14. as after round 191 (honest-run classification of the N-call visits is now `saved_exactN`; the first-read budget and fresh-salt inventory remain OPEN).

## Hypotheses

None beyond the stated ones: every theorem above has no premise other than its explicit variables (`agree` for tapes in the prefix statements, the `inv` invariance in `mean_split_coord`, `hk` history-length premises of the block lemmas). No structure carries a conclusion.

## What is not claimed

Out of scope: the real program; any bit figure. No probability is bounded. Redirect resistance of observed proofs is not established.

## Validation and receipts

Entry revision `c7325330121`; `origin/future-version` already contained in the branch. Each module compiled in the X20 environment from the committed source (hash in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope (8 GiB max, 6 GiB high, no swap) per compile; modules were compiled in dependency order and each imported module's object was emitted once from the same source. Receipts: `RR-LEAN-ROUND193-RECEIPTS.json`; path list `RR-LEAN-ROUND193-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (the congruence lemmas `leaf_congr` to `jointLog_congr` use propext only or propext with the standard two). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR193Blocks.lean` | `rr-r193-Blocks-a2` | 0 | 0:01.79 | 4644396 | 0 |
| `AspisRR193Classify.lean` | `rr-r193-Classify-a1` | 0 | 0:01.62 | 4628888 | 0 |
| `AspisRR193Owner.lean` | `rr-r193-Owner-a1` | 0 | 0:01.90 | 4639580 | 0 |
| `AspisRR193Param.lean` | `rr-r193-Param-a1` | 0 | 0:01.63 | 4625972 | 0 |
| `AspisRR193Prefix.lean` | `rr-r193-Prefix-a1` | 0 | 0:02.03 | 4645524 | 0 |
| `AspisRR193Seed.lean` | `rr-r193-Seed-a1` | 0 | 0:02.29 | 4636512 | 0 |
| `AspisRR193Marginal.lean` | `rr-r193-Marginal-x2` | 0 | 0:01.51 | 4614140 | 0 |

Earlier attempts (`rr-r193-*-x*`) were against changed sources (elaboration errors, one kernel memory failure on a concrete unfolding, repaired as stated under `game_call_data`) and are not receipts. No proof was rerun with larger limits.

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
