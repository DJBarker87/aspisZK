# RR-KS round 46: successful gate execution

Proved that a successful emitted gate has a finite execution of its actual loop body, that its initial index is below the leaf bound, and that every continuing cursor in that execution reads a strictly ordered adjacent pair whose current index is below the bound. Cursor coverage, non-wrapping arithmetic and pairwise ordering are not yet established, so the caller invariants, value-level refinement and deployed-verifier separation remain open. The cut-recovery construction, word alignment, failure-or-collision transport and campaign theorem remain open. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The emitted-code target is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

The finite relation `Execution` in `AspisRRKS46Finite.lean:8` records actual continuing and terminal body equations. It is a local source-helper relation, not a model refinement. The following theorem statements use the namespace and opens in that file.

`successful_admissible`, `AspisRRKS46Finite.lean:18`:

```lean
theorem successful_admissible {α : Type} (P : α → Prop) :
    admissible (fun m : Result α => ∀ y, m = .ok y → P y)
```

This generic fixed-point helper makes no hypothesis about submissions or queries. It does not assert termination or exclude failures.

`loop_execution`, `AspisRRKS46Finite.lean:23`:

```lean
theorem loop_execution (indices : Slice U32) (b : Bool) (i : Usize)
    (last : Bool)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices b i = .ok last) :
    ∃ reads, Execution indices b i reads last
```

The only hypothesis is the successful result of the emitted loop being analyzed. This partial-correctness result permits failing or diverging body evaluations on other executions; it does not prove termination.

`execution_true`, `AspisRRKS46Finite.lean:57`:

```lean
theorem execution_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (h : Execution indices b i reads last)
    (hlast : last = true) :
    b = true ∧ ∀ k ∈ reads,
      ∃ a c, Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val
```

The hypotheses are an actual finite execution and a true final result. This local helper gives adjacent order and bounds at recorded continuing cursors; it does not prove that every position is recorded.

`gate_execution`, `AspisRRKS46Finite.lean:91`:

```lean
theorem gate_execution (indices : Slice U32)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged indices = .ok true) :
    ∃ first reads, Slice.index_usize indices 0#usize = .ok first ∧
      first.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val ∧
      Execution indices true 1#usize reads true ∧
      ∀ k ∈ reads, ∃ a c,
        Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val
```

The hypothesis is that the emitted gate returns true, a branch condition established for verifier `Done` results by round 42; it is not a restriction on adversary submissions or queries. This is a source-helper theorem, not the caller invariant or a source-to-model refinement. The focused compile and axiom audit are recorded in `RR-KS-ROUND46-RECEIPTS.json`, using the committed round-43 path list and the item-29 X20-packaged environment. landing check exits 0.

Stopped in item 1 after connecting successful gate evaluation to finite execution and proving the initial bound and per-read adjacent facts. Next prove cursor no-wrap and coverage, derive pairwise ordering and the full gate invariant, then establish invariant preservation across levels and the value refinement. Item 2's cut construction and terminal recovery arm and item 3 were not reached. No adaptive label transport or campaign figure is established.

Status: target not yet established.
