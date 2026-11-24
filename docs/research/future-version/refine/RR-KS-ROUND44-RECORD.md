# RR-KS round 44: gate loop-body predecessor and bound

Proved two local source-helper facts for the well-formedness gate's loop body: a true continuing step starts with a true accumulator and advances the cursor, and the current index value lies below the leaf bound. Loop-wide ordering, preservation of the caller invariants, value-level refinement and deployed-verifier separation remain open. Cut recovery, word alignment, failure-or-collision transport and the campaign theorem remain open. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

These facts concern the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS44.body_true_predecessor`, `AspisRRKS44Step.lean:7`:

```lean
theorem body_true_predecessor (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ok1 = true ∧ i < Slice.len indices ∧ j = Usize.wrapping_add i 1#usize
```

`AspisRR.RoundKS44.body_true_bound`, `AspisRRKS44Bound.lean:7`:

```lean
theorem body_true_bound (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ∃ b, Slice.index_usize indices i = .ok b ∧
      b.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val
```

The sole hypothesis of each result is its body execution equation; it selects a true continuing step and does not constrain adversary submissions or queries. These are local source-helper theorems, not source-to-model refinements. They do not establish that every step on a successful loop has a true accumulator. Compiles and axiom receipts are in `RR-KS-ROUND44-RECEIPTS.json`, using the committed round-43 path list. landing check exits 0.

Stopped in item 1 at the loop-wide ordering invariant. The next step is to lift these body facts and round 43's adjacent comparison through the partial fixed-point loop, then derive the caller domain and preserve it across levels before proving the value-level refinement. Item 2's cut construction and terminal recovery arm were not reached; round 40 authenticates against a separately recorded comparison path. Item 3 was not reached. No adaptive label transport or campaign figure is established here.

Status: target not yet established.
