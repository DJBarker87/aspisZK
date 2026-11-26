Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

The honest-read route mass has not been bounded by the round 224 route for the interleaved execution, so its size in units of 2^-100 per honest call and comparison with 0.152 per submission are not established.

The following are model-level replay helpers, not source refinements. They carry no hypotheses restricting adversary queries or submissions. The source revision and focused compile receipts, including axiom audits, are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first attempted compiler launch exited 127 before Lean started; the subsequent focused compiles exit 0.

`lean/refine/AspisRR313Replay.lean:12` proves:

```lean
theorem replayOrigin_complete {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    replayOrigin ((originEval H p).1.map Prod.snd) p = .done (originEval H p).2
```

`lean/refine/AspisRR313Prefix.lean:12` proves:

```lean
theorem replayOrigin_bind_prefix {O R : Type} (H : Bytes → State)
    (p : OriginProgram O) (next : O → OriginProgram R) :
    replayOrigin ((originEval H p).1.map Prod.snd) (bindOrigin p next) =
      next (originEval H p).2
```

These facts consume an entire evaluated marked prefix, including verifier reads when represented in that prefix. Neither identifies an actual campaign prefix or establishes its counts. They use no hypotheses and no axioms.

L1 remains open at actual-prefix decomposition, removal of earlier verifier reads in that execution, the structural ask count including submission-program reads, equality to the marked campaign ask count, and its read-count budget. `AdvBudgetN` is for `CampN`; the corresponding `CampNK` budget and its precise relation remain to be proved. L2 remains open at transporting the `NodeInert` / `mu_ev` route. L3 remains open, including the per-submission and summed freshness comparisons and the split campaign composition under `SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv`. No end theorem or numerical route claim is established. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
