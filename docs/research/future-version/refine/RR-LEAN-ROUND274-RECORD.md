Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. Terminal-arm target: not proved.

The five round 272–273 compile receipts were recovered from their original attempts and committed. Their sources have clean X20 compile entries. Landing check exits 0.

Round 274 establishes the following model-level helper. It is not a source-to-model refinement.

- `AspisRR.Round274.prefixScoreQ_no_sub` (`lean/refine/AspisRR274Rational.lean:13`): `(f : List KBlk → KBlk → ℚ) (pre tail : List KBlk) (ht : tail.filter KBlk.isSub = []) : prefixScoreQ f pre tail = 0`. The hypothesis says the suffix has no submission.
- `AspisRR.Round274.prefixScoreQ_append_no_sub` (`lean/refine/AspisRR274Rational.lean:24`): `(f : List KBlk → KBlk → ℚ) (pre bs tail : List KBlk) (ht : tail.filter KBlk.isSub = []) : prefixScoreQ f pre (bs ++ tail) = prefixScoreQ f pre bs`. The hypothesis says the suffix has no submission.
- `AspisRR.Round274.prefixScoreQ_cut` (`lean/refine/AspisRR274Rational.lean:33`): `(f : List KBlk → KBlk → ℚ) (bs : List KBlk) : prefixScoreQ f [] bs = prefixScoreQ f [] (cut bs)`. There are no hypotheses. This is a rational-valued prefix sum, not a proof that the actual FreshKS contribution is prefix-local.

The compile and its axiom audit are in `RR-LEAN-ROUND274-RECEIPTS.json`. No new assumption constrains submissions or queries.

Stopped in item (2'): the actual per-submission FreshKS score still needs to be defined on the selected genNK prefix and identified with `prefixScoreQ`; the requested `freshKS_cut` is not proved. Item (3), `prodNK` and its submission, answer, and cut-read correspondence, has not been constructed. The intended campaign interface includes `AspisRR.RoundKS9.campaign_attacker_count5` and its `A : Adv` campaign prover, but its `NodeSep` premise is disproved for the pinned node input by `nodeInput_not_separated`; it cannot establish the requested bound for that input. The split accounting of honest and adversary reads remains necessary. The pointwise step, campaign bound and terminal-arm transport remain open. The real program and any bit figure are out of scope.
