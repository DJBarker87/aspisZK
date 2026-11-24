Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round285.replay_prefix` (lean/refine/AspisRR285Replay.lean:18) is the model theorem
`∀ {I A O : Type} (H : I → A) (p : Program I A O) (L tail : List (I × A)),
L ++ tail = (eval H p).1 → eval H (replay L p) = (tail, (eval H p).2)`.
Its sole hypothesis is that the supplied ordered log is an actual prefix of the run, including
answers; this structural replay premise imposes no restriction on adversary queries or submissions.
The theorem consumes each prefix occurrence and preserves the remaining reads and output. It does
not prove that a campaign's prior log is that prefix, or that a replay stops at a given submission.
The result is a generic model theorem, not a source-to-model refinement.

Item (2') reuses `selectedFreshScore_cut` from round 281. Item (3) stops after this generic
occurrence-aware replay lemma: `prodNK` at `RoundKS2.Adv`, the concrete prefix invariant,
campaign log equality, and submission and verdict correspondence remain open. Item (4), the
pointwise fresh-failure comparison and split campaign premise, remains open. No change was made
to `t`. The real program and any bit figure are out of scope.

The three focused attempts and axiom output are in `RR-LEAN-ROUND276-RECEIPTS.json`; only the
third establishes the theorem. The landing check exits 0.

Status: target not yet established.
