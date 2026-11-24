# RR-KS round 43: well-formedness gate steps

Proved two local source-helper facts about the emitted well-formedness gate: a successful gate exposes its first read and successful loop, and a continuing loop-body step with a true accumulator compares an adjacent pair in strictly increasing order. Loop-wide ordering, caller invariants across levels, value-level refinement, deployed-verifier separation, cut recovery, word alignment, failure-or-collision transport and the campaign figure remain open. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

These results concern the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS43.body_true_order`, `AspisRRKS43Ordering.lean:7`, has this full statement:

```lean
theorem body_true_order (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ∃ a b, Slice.index_usize indices (Usize.wrapping_sub i 1#usize) = .ok a ∧
      Slice.index_usize indices i = .ok b ∧ a.val < b.val
```

The sole hypothesis is the body execution equation, selecting a continuing step whose accumulator is true. It says nothing yet about every iteration of a successful loop or about preservation across levels.

`AspisRR.RoundKS43.gate_exposes_loop`, `AspisRRKS43Gate.lean:7`, has this full statement:

```lean
theorem gate_exposes_loop (indices : Slice U32)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged indices = .ok true) :
    ∃ first, Slice.index_usize indices 0#usize = .ok first ∧
      aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices
        (first.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val) 1#usize = .ok true
```

Its sole hypothesis is the gate execution equation. Together with round 42, it exposes this loop for each `Done` result; it does not prove the loop's ordering invariant. Neither theorem constrains adversary submissions or queries. Neither is a source-to-model refinement. Compile and axiom receipts are in `RR-KS-ROUND43-RECEIPTS.json` and its path list. landing check exits 0.

Stopped in item 1 at the loop-wide ordering invariant: lift the body fact through the loop, derive the caller domain, preserve it across levels, and establish the refinement with matched failures. Item 2's cut construction and terminal recovery arm remain open; round 40 authenticates only against a separately recorded comparison path. Item 3 was not reached. Round 160's fixed-address salt pre-sampling law alone does not establish the adaptive label transport to the consumer experiment.

Status: target not yet established.
