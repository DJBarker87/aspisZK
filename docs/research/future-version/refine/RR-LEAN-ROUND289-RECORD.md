# Round 289

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Item (2') remains established by round 281's `selectedFreshScore_cut`. The target for item (3) is `RoundKS2.Adv`, a function from the ordered log and prior input/verdict pairs to the next submission program. Its campaign runs the verifier after each submitted program and appends both segments before invoking the adversary again. Round 287's `genNK_replay_before_submission` establishes replay through a selected prover segment, but returns the full outcome after all remaining reads; it does not construct the next-submission program or establish the campaign invariant. No new theorem or compile is claimed in this round.

Item (3) stops before the executable decomposition of `CampNK` at submission boundaries. Still needed are `prodNK`, the prefix invariant and cut-log, submission, answer and verdict correspondences. Item (4), the pointwise fresh-failure comparison and the split campaign premise and bound, remains open. Terminal transport remains open. No adversary query or submission restriction was added. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
