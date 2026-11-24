# Round 280

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round280.selected_fresh_cut_iff`, `AspisRR280Fresh.lean:8`, is a model helper:

```lean
theorem selected_fresh_cut_iff (bs : List Round228.KBlk) (i : Nat)
    (r : Run) (c : HonestIdeal.Coins) :
    (HonestIdeal.KSFailure r c ∧ ¬ Round243.ReusedK (Round272.cut bs) i) ↔
      (HonestIdeal.KSFailure r c ∧ ¬ Round243.ReusedK bs i)
```

For arbitrary block lists and indices, a fixed run and extractor coins, prefix reuse gives the same freshness event before and after the cut. The universally quantified run is not shown to be the selected submission's run. There are no hypotheses. This does not define the indexed campaign event or prove its summed equality, a program refinement, or a campaign bound.

The focused X20 compile and diagnostics are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The focused compile exits 0; its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The landing check exits 0.

Remaining in order: construct each selected submission's extractor run and prove it is preserved by the cut; define `FreshK` and prove `freshK_cut` for the sum; construct `prodNK` at `RoundKS2.Adv` and prove ordered submissions, answers and cut reads correspond; prove the pointwise inclusion and the separated campaign mass bound. The existing campaign interface must separate adversary reads from total reads. The real program and any bit figure are out of scope. No change is made to `t`. Status: target not yet established.
