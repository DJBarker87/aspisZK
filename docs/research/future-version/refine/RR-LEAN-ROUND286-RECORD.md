Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round286.replay_bind_boundary` (lean/refine/AspisRR286Replay.lean:12) is the model theorem:

```lean
∀ {I A X O : Type} (H : I → A) (p : Program I A X) (f : X → Program I A O),
  eval H (Round285.replay (eval H p).1 (bind p f)) =
    eval H (f (eval H p).2)
```

It has no hypotheses. It proves that consuming the exact ordered log of the first segment of a sequential program leaves the second segment's reads and output. It does not identify a concrete genNK submission boundary or establish any campaign correspondence. This is a model theorem, not a source-to-model refinement.

Item (2') reuses `selectedFreshScore_cut`. Item (3) remains open at the concrete decomposition of genNK into segments ending at submissions: `prodNK` at `RoundKS2.Adv`, the prefix invariant, cut-log equality, and submission and verdict correspondences are not established. `RoundKS2.camp` takes a fixed number of submissions; matching a run with a variable submission count requires an explicitly justified interface. Item (4), the pointwise fresh-failure comparison and the split campaign premise, remains open. No change was made to `t`. The real program and any bit figure are out of scope.

The X20 dependency-object build and focused theorem compile, with axiom outputs, are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The landing check exits 0.

Status: target not yet established.
