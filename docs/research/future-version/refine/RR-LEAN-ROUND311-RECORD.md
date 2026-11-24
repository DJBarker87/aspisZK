Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR311Boundary.lean:16` defines `blockBoundary`, which counts submission blocks and returns the log through the selected submission, input and verdict. It returns `none` when no selected block is reached.

`lean/refine/AspisRR311Boundary.lean:28` proves the model-level list theorem:

```lean
theorem blockBoundary_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    blockBoundary (pre ++ KBlk.sub L inp ok V :: post) (pre.filter KBlk.isSub).length =
      some (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))
```

There are no hypotheses. The index counts preceding submission blocks; the returned log is their complete preceding block log followed by the selected prover and verifier reads. This is a list theorem, not a proof that the list is the execution's constructor-generated block witness or that it matches a KS campaign entry.

`lean/refine/AspisRR311BoundarySound.lean:16` proves the converse model-level list theorem:

```lean
theorem blockBoundary_sound (bs : List KBlk) (i : Nat) (log : List (Bytes × State))
    (inp : Input) (ok : Bool)
    (h : blockBoundary bs i = some (log, (inp, ok))) :
    ∃ pre post L V, bs = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧ pre.flatMap KBlk.log ++ L ++ V = log
```

Its sole hypothesis is the specified result of `blockBoundary`; it characterizes a successful lookup and imposes no condition on adversary queries or submissions. It does not establish execution correspondence or freshness. Neither result is a source refinement.

Focused compile attempts and axiom results are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first boundary attempt used an incompatible Lean toolchain and did not compile. The first soundness attempt did not compile; its reported axioms are those of a failed elaboration, not an accepted theorem. Both final focused compiles exit 0 with the three permitted axioms. Item (2′) remains established and item (3) is reused. The round 309 total-read inequality is reused.

Item (4a) remains open at the constructor-by-constructor proof that the execution's block witness has `blockBoundary` equal to the `countedSegment` boundary; prior honest visits must then be transported. Item (4b), the summed comparison, item (4c), the structural ASK-position count and budget, item (4d), the split premise and `RR_end_NK`, and the separated campaign bound remain open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
