# Round 282

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

No new theorem or refinement is claimed. The campaign interface inspected from the RR-KS branch is `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`; `RoundKS2.camp` takes a fixed submission count. The X20 diagnostic confirms that `CampNK` indexes its `submit` constructor by `k + 1` and its `stop` constructor by zero. This is type inspection, not a correspondence proof.

The round stopped before defining `prodNK`: the stateful honest-call execution must be reconstructed from the history available to `Adv`, with the same ordered submissions, oracle answers and cut reads. The selected-score pointwise comparison and the split campaign premise remain open. `selectedFreshScore_cut` from round 281 is reused, not recompiled. No hypotheses were added or discharged. No change was made to `t`.

Diagnostic attempts are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The first failed before Lean started; the second used an incompatible toolchain. The changed diagnostics then exited 0 on X20. No theorem or axiom audit resulted from the diagnostics. The real program and any bit figure are out of scope.

The landing check exits 0.

Status: target not yet established.
