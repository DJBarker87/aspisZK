# BORROW-FIX round 117

[checkpoint_routed_lane117](../lean/refine/AspisCheckpointRoutedLane117.lean#L11) is a pure local source-helper theorem. It converts the routed byte into a `Fin 8` index and proves the checkpoint lane at that index has that byte as its lane ID. Its complete statement is:

```lean
theorem checkpoint_routed_lane117
    (lanes : Array LaneState59 8#usize) (routed : U8)
    (range : routed.val < 8)
    (order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from
      (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac))
    (nul : AspisRefine.BorrowFix12.Digest12)
    (route : pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok routed)) :
    ∃ i : Fin 8, i.val = routed.val ∧
      (lanes.val[i.val]'(by simp)).lane_id = routed ∧
      pool_v1_pair_forest_output_lane_v1 nul =
        .ok (.Ok (lanes.val[i.val]'(by simp)).lane_id)
```

The `range` hypothesis is the withdrawal lane range established in the round-60 load witness; `order` is the checkpoint planning lane-order condition; `route` is the round-60 withdrawal witness's nullifier routing equation. The remaining arguments are the lane array, routed byte and nullifier. This theorem uses no external contract. It establishes equality of lane IDs, not equality of the complete lane states or their roots. Items 32 and 33 are adopted; this pure helper uses neither.

An experimental decoder bridge compiled under a premise that the checkpoint-selected lane is the decoder result for the withdrawal lane image. That premise has not been established from the checkpoint and withdrawal runs and effectively carries the missing state connection; the experiment is not a delivered theorem. Two earlier versions failed during elaboration; a changed third version compiled. The experiment is not used as evidence for the requested composition.

The [receipt](BORROW-FIX-ROUND117-20261118-evidence/COMPILES.json) records the focused X21 compile, the parent revision, and the new source hash. The lane runner reports its older stored revision; the receipt identifies the actual source parent. The path-list hash refers to `env/x21/lean_path_joint.txt`. The compile reports only `propext`, `Classical.choice`, and `Quot.sound`; no unchanged compile was repeated.

The remaining A2 obligation is to derive that the selected decoded checkpoint lane and the withdrawal lane are the same state from the runs' own account images and observations. A3, transaction classes, sequence solvency and a joint real-shaped satisfier remain open. Item 31 stays suspended until the composed witness over images written by a real checkpoint run compiles and its premises are audited together.

landing check exits 0.

Status: target not yet established.
