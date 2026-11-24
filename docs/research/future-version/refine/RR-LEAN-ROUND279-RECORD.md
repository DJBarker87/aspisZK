Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round279.block_fresh_score_le` (lean/refine/AspisRR279Fresh.lean:13) is a model helper:

```lean
∀ (bs : List KBlk) (r : Run),
  HonestIdeal.coinScore (RootSplit.FreshKS (fun _ => blockRoots bs)) r ≤
    HonestIdeal.coinScore (RootSplit.FreshKS (fun _ => blockRoots (cut bs))) r
```

It instantiates the fixed-run FreshKS monotonicity with the actual cut and full block visit-root lists. There are no hypotheses restricting submissions or queries. The runs on both sides are identical; consequently this does not prove KSFailure correspondence across two distinct runs. It does not identify the block visit-root list with the submission-level produced-root function, nor establish the summed `freshKS_cut_le` or source refinement.

The first compile attempt reached the memory limit while checking a list-sum lemma. That lemma was removed, and the smaller changed module compiled successfully. Both attempts and axiom outputs are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The successful theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Existing X20 dependencies were reused.

Remaining in order: identify the concrete visit-root lists with the produced-root function for submission runs; prove KSFailure correspondence and the summed inequality; construct `prodNK` at `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`, then prove ordered submissions, oracle-answer and cut-read correspondence. The split-budget campaign mass and sep bound remain open. No change to `t` was made. The real program and any bit figure are out of scope.

landing check exits 0

Status: target not yet established.
