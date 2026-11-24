# BORROW-FIX round 65 — checkpoint root-array prerequisite

Status: target not yet established.

The consumer is the checkpoint plan stage in `joint_load64`. The source-shaped checkpoint run and the composed withdrawal witness are **not established**. Item 31 remains suspended. Owner item 33 adopts the two array rows used below; item 32 adopts row R, which this round does not use to derive physical-call-tree premises.

## Compiled local helper

[AspisCheckpointRoots65.lean](../lean/refine/AspisCheckpointRoots65.lean), line 10, proves the following local emitted-source helper:

```lean
theorem checkpoint_roots65 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (ls : Array LaneState59 8#usize) :
    core.array.Array.each_ref ls = .ok ls ∧
    ∃ roots, core.array.Array.map
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
      ls () = .ok roots ∧ roots.val = ls.val.map (fun x => x.tree.root)
```

The hypotheses are the two adopted item-33 CoreArraySliceOps contracts; `ls` is an arbitrary eight-element array of emitted lane states. The result supplies successful `each_ref` and `map` calls and identifies the roots in lane order. Unlike the reverse implication `roots_of_rows59`, it derives a successful map result from the row. It does not construct the lane states or prove that any account decodes to them; it does not prove a checkpoint plan or run. It is neither a complete source-to-model refinement nor a security theorem. Its printed external declarations `core.array.Array.each_ref` and `core.array.Array.map` are both in the CoreArraySliceOps trust row.

## Item 31 scope

No item-31 witness is proved in this round. The requested V1 common-table composition, including its lane, leaf index, amounts and retained observations, has therefore not been fixed by a compiled statement. The existing `joint_load64` is conditional on a successful checkpoint run and the premises listed in the round-64 record; it does not establish the later withdrawal stages or that their lane image is the deposit's image.

## Stopping point and next step

Stopped within item 1, before a source-shaped run. Inspection of `decode_checkpoint_lanes_box_v1` finds eight individual lane decodes followed by `alloc.vec.Vec.into_boxed_slice` and `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`; both are opaque emitted calls and no contract for either was found under `lean/refine/contracts`. Their Pool trust-map rows are `AllocatorABICompilerSourceToELF + TrustedStd`. A successful source-shaped lane-array construction needs justified contracts for these calls, alongside the individual lane decodes, real roots and the remaining checkpoint plan, account and write observations. This inspection is not a proof that a run is impossible. No source-shaped satisfier, common-table withdrawal witness, `AtSuccessfulSites26`, `AtSitesCk59`, or `history65` is claimed. Next, formulate and justify the two missing external contracts and prove the eight-lane decoder with consistent account observations, then construct the checkpoint plan and handler execution.

[Compile receipts](BORROW-FIX-ROUND65-20261118-evidence/COMPILES.json) and [ordered path](BORROW-FIX-ROUND65-20261118-evidence/LEAN-PATH.txt) record the two distinct attempts in X21, pin `25693841f3e`, with an 8 GiB cap and zero swap. The first failed during elaboration; its printed `sorryAx` reflects the failed declaration and is not present in the successful compile. The source was changed before the second attempt. The successful compilation reused the existing overlay by reference. No unchanged compile was rerun.

landing check exits 0.

Status: target not yet established.
