Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 290 establishes two model-level block facts in `lean/refine/AspisRR290Segment.lean`; neither is a source-to-model refinement. The complete statements are:

```lean
theorem good_selected (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (j : Nat)
    (h : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) j) :
    (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)

theorem genNK_selected_segment {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        (run H (genNK tape C D)).1 = pre.flatMap KBlk.log ++ L ++ V ++ post.flatMap KBlk.log ∧
        (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)
```

`good_selected` (line 15) extracts the verifier pass from `GoodK`; its hypothesis describes the existing block decomposition and does not restrict adversary queries or submissions. `genNK_selected_segment` (line 29) applies that fact to the actual run without additional hypotheses. Its decomposition equality selects an existing block. These facts do not construct a program that stops at the boundary, or show that the preceding reads are the executable segment of a KS campaign invocation.

Item (2') reuses round 281's `selectedFreshScore_cut`. Item (3) stops at the block-level segment and verifier identification: still required are the executable segment by recursion on `CampNK`, `prodNK : RoundKS2.Adv`, the prefix invariant and the cut-log, answer, submission and verdict correspondences. Item (4), the pointwise fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The focused X20 compile and axiom output are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
