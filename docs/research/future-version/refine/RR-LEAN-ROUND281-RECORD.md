# Round 281

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round281.selectedFreshScore_cut` (lean/refine/AspisRR281Fresh.lean:24) states, for every block list `bs` and extractor coins `coins`,

```
selectedFreshScore (Round272.cut bs) coins = selectedFreshScore bs coins
```

This model helper counts selected submission blocks whose `KSFailure` holds and whose selected prefix is not `ReusedK`. It establishes cut invariance for that prefix-based count, using `Round273.prefixScore_cut`. It has no hypotheses. It is not a source refinement or a proof of the terminal-arm target. The equality between this count and the requested index-based `FreshK bs i` sum remains to be proved; in particular, reuse on `pre ++ [b]` must be identified with reuse on the full block list at the same submission index. Attachment to genNK's actual extractor run is also outstanding.

The X20 focused compile and diagnostic attempt receipts, including the accepted axioms, are in `RR-LEAN-ROUND276-RECEIPTS.json`. Attempt `rr281-probe-2` exited 1 on three unresolved unqualified names. No unchanged source was recompiled.

`prodNK` is not defined. The campaign type inspected on the RR-KS branch is `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`. Its submission, oracle-answer and cut-read correspondence remains open. A campaign bound separating adversary reads from total reads also remains open. The real program and any bit figure are out of scope.

The landing check exits 0.

Status: target not yet established.
