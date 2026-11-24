Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round287.genNK_replay_before_submission` (lean/refine/AspisRR287Prefix.lean:17) is a model theorem:

```lean
∀ {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State),
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        eval H (Round285.replay (pre.flatMap KBlk.log ++ L) (erase (genNK tape C D))) =
          (V ++ post.flatMap KBlk.log, (run H (genNK tape C D)).2.1)
```

The selected-block equality identifies a submission in the execution; it does not restrict adversary submissions or queries. The theorem consumes the actual ordered reads through the submission's prover segment and leaves its verifier pass and subsequent reads, with the original full outcome. It does not stop at the submission, construct a campaign prover, or establish the invariant for the KS campaign. It is not a source-to-model refinement.

Item (2') reuses `selectedFreshScore_cut`. Item (3) stops at this concrete application of occurrence-aware replay. The decomposition into executable submission segments, `prodNK : RoundKS2.Adv`, the prefix invariant before each invocation, cut-log equality, and submission and verdict correspondences remain open. The KS campaign takes a fixed submission count; that interface still needs to be connected to the genNK run. Item (4), the pointwise fresh-failure comparison and the split campaign premise, remains open. No change was made to `t`. The real program and any bit figure are out of scope.

The focused X20 compile and axiom output are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The landing check exits 0.

Status: target not yet established.
