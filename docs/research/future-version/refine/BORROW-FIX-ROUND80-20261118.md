# BORROW-FIX round 80 — lane sequence in positive planning

Status: target not yet established. This is partial work toward the checkpoint join; the requested successful run and composed withdrawal witness are not established.

## Established

[`checkpoint_lane_sequence80`](../lean/refine/AspisCheckpointLaneSequence80.lean:10) is a local source-helper theorem. Its full statement is:

```lean
theorem checkpoint_lane_sequence80
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (expected : Usize) (pool : Array U8 32#usize)
    (master : lane.master = pool)
    (order : core.convert.num.FromUsizeU8.from lane.lane_id = expected)
    (bound : lane.tree.next_leaf_index ≤ 1048576#u64) :
    aspis_statement.pool_v1.pair_forest_accounts.checkpoint_lane_sequence_v1 lane expected pool =
      .ok (.Ok lane.tree.next_leaf_index)
```

The hypotheses say that the lane names the intended master, its lane id matches the position, and its sequence is within the source's capacity. These are the planner's input conditions, not an assumed success of the lane helper. The proof uses the existing `pair_capacity_value3` and equality-on-self results. It covers one arbitrary lane and does not yet apply the result to the eight decoded table entries, prove the pure plan, or establish a source-to-model refinement.

The [compile receipts](BORROW-FIX-ROUND80-20261118-evidence/COMPILES.json) and [ordered path](BORROW-FIX-ROUND80-20261118-evidence/LEAN-PATH.txt) record the X21 environment at pin `25693841f3e`. Two changed-source attempts exited 1: the first left the capacity computation open, and the second left its scalar comparison open. The final changed source exits 0. The failed attempts' printed `sorryAx` reflects unfinished goals, not a committed proof. The final axiom output contains only `propext`, `Classical.choice`, and `Quot.sound`. Existing dependency objects were reused; no unchanged failed compile was repeated. No limit was raised.

## Item 31 scope and stopping point

Stopped in item 0 inside positive pure planning, after the individual lane-sequence check. The eight lane instances still need to be connected to the decoded table; the master validation, canonical global root, checked increment, next-master validation, address derivation, and both encoders must be joined on the same premises. `plan_checkpoint57` and `plan_value60` characterize successful plans and do not establish their existence. No counterexample is claimed.

Item 1, `checkpoint_run_success77`, was not proved. The wire, table, payer, decoder, master, planning, reuse, zeroed-validation and write pieces remain to be joined on one table. Item 2 was not reached: `joint_load64` still requires a successful checkpoint run and its remaining observations, and the later withdrawal stages are not composed over the same table. Item 31 remains suspended. Owner item 32 adopts row R and item 33 adopts the array rows; neither is used by this lane-sequence theorem. No background job remains.

landing check exits 0.

Status: target not yet established.
