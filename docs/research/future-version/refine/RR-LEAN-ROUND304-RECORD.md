Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR304Last.lean:16` proves the model-level structural statement:

```lean
theorem exists_last_submission (bs : List KBlk) (h : bs.filter KBlk.isSub ≠ []) :
    ∃ pre post L inp ok V,
      bs = pre ++ KBlk.sub L inp ok V :: post ∧ post.filter KBlk.isSub = []
```

The hypothesis selects a block list containing a submission. It imposes no condition on a query or submitted input.

`lean/refine/AspisRR304Last.lean:31` proves the model-level statement:

```lean
theorem genNK_last_block {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hk : 0 < k) :
    ∃ pre post L inp ok V,
      (run H (genNK tape C D)).1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.1.subs =
        (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec ∧
      post.filter KBlk.isSub = []
```

The positive count hypothesis selects the positive-submission case; `tape`, `C`, `D` and `H` are arbitrary. The result supplies a final block witness and its log and submission decomposition. It does not identify that block's endpoint with the final KS campaign boundary. Neither result is a source refinement.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) stops at aligning the counted final boundary with this witness; cut-log and answer equality remain open. Item (4), the pointwise fresh-failure comparison and split campaign premise, the sep campaign bound, and terminal transport remain open. No earlier theorem or premise changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first attempt failed before elaboration because an imported object was unavailable; the source was changed to use the available direct dependency. Landing check exits 0.

Status: target not yet established.
