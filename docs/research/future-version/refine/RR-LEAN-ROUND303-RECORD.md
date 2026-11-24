Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR303Cut.lean:12` is a model-level structural theorem:

```lean
theorem cut_at_last_submission (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (h : post.filter KBlk.isSub = []) :
    cut (pre ++ KBlk.sub L inp ok V :: post) = pre ++ [KBlk.sub L inp ok V]
```

The sole hypothesis selects a decomposition whose suffix contains no submission; it does not restrict the campaign's queries or submissions. The theorem identifies the cut once the last submission block has been identified. It does not establish that the final campaign boundary coincides with that block.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open at the positive-submission boundary: construct a block witness aligned with the counted final submission and apply the cut lemma. The zero case and the per-submission prefix, submission and verdict results are reused from rounds 301–302. The cut-log and answer equalities, item (4)'s fresh-failure comparison and split premise, and the sep campaign bound remain open. No earlier theorem or premise changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
