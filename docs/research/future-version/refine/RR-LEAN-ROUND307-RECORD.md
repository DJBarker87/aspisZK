Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR307Entry.lean:16` establishes the model theorem:

```lean
theorem selected_block_record (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    ((pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)[(pre.filter KBlk.isSub).length]? = some (inp, ok)
```

It identifies the index of a submission record in a block list using the number of preceding submission blocks. Its arguments are arbitrary; it has no additional hypotheses.

`lean/refine/AspisRR307Entry.lean:27` establishes the model theorem:

```lean
theorem campaign_selected_record {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (hs : (run H (genNK tape C D)).2.1.subs =
      (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)
    (hi : (pre.filter KBlk.isSub).length < k) :
    ∃ log tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[(pre.filter KBlk.isSub).length]? = some (log, (inp, ok)) ∧
      (run H (genNK tape C D)).1 = log ++ tail
```

The equality `hs` identifies the chosen block decomposition with the run's submission records; `hi` selects an in-range submission. Neither restricts adversary submissions or queries. The theorem identifies the campaign entry's input and verdict and gives its log as a prefix of the full run. It does not identify that log with the exact selected-block boundary or compare the prior honest visits. These are model theorems, not source refinements.

Item (2′) remains established by `selectedFreshScore_cut`; item (3) is reused. Item (4a) remains partial at exact log-boundary alignment and campaign freshness. Items (4b), (4c), and (4d), the sep campaign bound, and terminal transport remain open. In particular, the read-count argument must account for honest-call reads replayed by `prodNK`, which runs the counted segment from the start. No premise or earlier theorem changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
