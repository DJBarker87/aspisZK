# RR-KS round 45: finite gate-body sequences

Proved an inductive local source-helper invariant for finite sequences of continuing gate-body executions ending with a true accumulator: each recorded cursor reads an ordered adjacent pair and its current index is below the leaf bound. A successful emitted gate has not yet been shown to yield such a sequence. Thus the loop-wide gate invariant, caller invariant preservation, value-level refinement and deployed-verifier separation remain open. The cut-recovery construction, word alignment, failure-or-collision transport and campaign theorem remain open. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The emitted-code target is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS45.Steps`, `AspisRRKS45Steps.lean:8`, inductively records zero or more actual continuing body equations and their cursor list. It is a finite execution relation, not a proof that the emitted fixed-point loop has such an execution.

`AspisRR.RoundKS45.steps_true`, `AspisRRKS45Steps.lean:18`:

```lean
theorem steps_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (finish : Usize)
    (steps : Steps indices b i reads last finish) (hfinal : last = true) :
    b = true ∧ ∀ k ∈ reads,
      ∃ a c, Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val
```

`AspisRR.RoundKS45.steps_start_true`, `AspisRRKS45Steps.lean:43`:

```lean
theorem steps_start_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (finish : Usize)
    (steps : Steps indices b i reads last finish) (hfinal : last = true) : b = true
```

Both are local source-helper results. Their hypotheses are the finite body-execution relation and its final accumulator being true; these describe a particular execution, and impose no proposition on adversary submissions or queries. The proof uses round 43's adjacent order and round 44's predecessor and bound facts, with receipts in `RR-KS-ROUND43-RECEIPTS.json` and `RR-KS-ROUND44-RECEIPTS.json`. It does not establish the initial index bound, ordinary non-wrapping cursor arithmetic, pairwise order, a terminal body equation, or a connection from a successful emitted loop to `Steps`.

The focused compile and axiom audit are recorded in `RR-KS-ROUND45-RECEIPTS.json`, using the committed round-43 path list and the item-29 X20-packaged environment. landing check exits 0.

Stopped in item 1 at the partial-fixed-point-to-finite-execution bridge. A divergence-aware specification that also demands successful evaluation of every body cannot directly justify this bridge because the body may fail; the desired statement needs partial correctness for successful returns, including failure cases. Next derive that bridge, the first-index bound and cursor no-wrap facts, then the full gate invariant and caller preservation. Item 2's cut construction and terminal recovery arm were not reached; round 40 authenticates against a separately recorded comparison path. Item 3 was not reached. No adaptive label transport or campaign figure is established here.

Status: target not yet established.
