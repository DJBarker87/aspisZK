# Round 283

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 281's `selectedFreshScore_cut` is reused. This round establishes no new theorem or refinement. The RR-KS campaign interface inspected at `AspisRRKS2Campaign.lean` is `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`; `camp` executes a fixed number of submissions. `CampNK` has a fixed submission index, and `genNK` initializes `gameNK`, whose state includes counters, public lists, honest history and prior verdicts. The diagnostics are type inspections, not a reconstruction or a correspondence proof.

The round stops before item (3), the definition of `prodNK`. Reconstructing honest-call state from the campaign history, and proving the ordered submission, oracle-answer and cut-read correspondences, remain open. Item (4), the pointwise comparison and split campaign premise, also remains open. The RR-KS campaign must separate the adversary's own read budget at `capMax` from total reads used in collision terms. No adversary restriction or other hypothesis was added, and `t` was not changed. The real program and any bit figure are out of scope.

The X20 diagnostic receipts are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first attempt could not find the round 281 object; the second used incorrect qualified names; two changed diagnostics then exited 0. No theorem or axiom audit resulted. The landing check exits 0.

Status: target not yet established.
