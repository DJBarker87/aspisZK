Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR306Fresh.lean:16` establishes the following model-level identity, with no hypotheses beyond its arguments:

```lean
theorem selectedFresh_entry (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (coins : HonestIdeal.Coins) :
    Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
      (view (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))).2.2 = true ∧
      RawRecordedPublicSpendExtractorBin.extract
        (view (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))) coins = none ∧
      ¬ Round243.ReusedK (pre ++ [KBlk.sub L inp ok V])
        (pre.filter KBlk.isSub).length
```

For a fixed selected block, its fresh-failure predicate is the extractor failure on the campaign-shaped view of that exact block prefix, together with non-reuse on that prefix. This is a model theorem, not a source refinement. It does not show that an actual indexed campaign entry has that exact block prefix. `campaign_entry_prefix` gives an ordered prefix of the full log and the matching indexed submission and verdict; identifying its boundary with the selected block boundary remains to be proved. No restriction on submissions or queries is introduced.

Item (2′) remains established by `selectedFreshScore_cut`; item (3) is reused as directed. Item (4a) is partial at the block-prefix to actual campaign-entry alignment. Items (4b), (4c), and (4d), the sep campaign bound and terminal transport remain open. No premise or earlier theorem changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused X20 compile results, including the dependency emission and development attempts, and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
