# Round 288

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

No theorem or compile was added in this round. The existing `selectedFreshScore_cut` is the completed cut step. The `RoundKS2.Adv` campaign interface takes an ordered oracle log and prior input/verdict pairs. The selected-prefix replay in `AspisRR263Selected.lean` re-queries its prefix, and does not establish the required occurrence-aware campaign correspondence.

Remaining obligations: define `prodNK` by recursion on `CampNK`, prove the prefix invariant and the cut-log, submission, answer and verdict correspondences, prove the pointwise fresh-failure comparison, and state and establish the split campaign bound with adversary reads at `capMax` and total reads in collision terms. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
