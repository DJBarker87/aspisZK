Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR310Boundary.lean:18` establishes this model-level list theorem:

```lean
theorem aggregate_boundary_ambiguous (x : Bytes × State) (inp : Input) (ok : Bool) :
    let before : List KBlk := [.adv [x], .sub [] inp ok []]
    let after : List KBlk := [.sub [] inp ok [], .adv [x]]
    before.flatMap KBlk.log = after.flatMap KBlk.log ∧
    before.filterMap KBlk.subRec = after.filterMap KBlk.subRec ∧
    (before.filter KBlk.isSub).length = (after.filter KBlk.isSub).length ∧
    ([KBlk.adv [x]].flatMap KBlk.log ++ ([] : List (Bytes × State)) ++ []) ≠
      (([] : List KBlk).flatMap KBlk.log ++ ([] : List (Bytes × State)) ++ [])
```

The parameters are arbitrary and there are no hypotheses. Two block lists have equal complete logs, equal submission records and equal submission counts, yet disagree on the selected boundary. This is a counterexample to deriving boundary alignment from those aggregate equalities alone. It does not assert that both lists arise from the same execution, satisfy `GoodK`, or refute the requested genNK correspondence. It is a model theorem, not a source refinement. The focused compile and axiom output are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`.

Item (2′) remains established and item (3) is reused. Item (4a) remains open at the structural proof aligning the actual selected block and counted boundary, and the transport of prior honest visits. The next step is to strengthen the constructor-by-constructor `gameNK_blocks` induction with its counted boundary invariant. Item (4b), the summed comparison, item (4c), the ASK-position count and budget, item (4d), the split premise and `RR_end_NK`, and the separated campaign bound remain open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
