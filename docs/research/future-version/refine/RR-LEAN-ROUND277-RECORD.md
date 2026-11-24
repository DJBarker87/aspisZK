Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 277

`AspisRR.Round277.reused_mono` (`lean/refine/AspisRR277Fresh.lean:14`) is a model helper. Its complete statement is:

```lean
theorem reused_mono (small large : Run → List State) (r : Run)
    (hsub : ∀ x, x ∈ small r → x ∈ large r) :
    RootSplit.Reused small r → RootSplit.Reused large r
```

It preserves reuse when the produced roots for the same run are included in a larger list. Its sole hypothesis is that structural inclusion, the intermediate obligation named in the round brief. It is not a premise on submissions or queries.

`AspisRR.Round277.freshKS_score_mono` (`lean/refine/AspisRR277Fresh.lean:21`) is a model helper. Its complete statement is:

```lean
theorem freshKS_score_mono (small large : Run → List State) (r : Run)
    (hsub : ∀ x, x ∈ small r → x ∈ large r) :
    HonestIdeal.coinScore (RootSplit.FreshKS large) r ≤
      HonestIdeal.coinScore (RootSplit.FreshKS small) r
```

It proves the score direction for the existing `FreshKS` definition on one fixed run. Its sole hypothesis is the same structural inclusion. It does not establish that the cut's produced roots are included in the full run, compare failures across distinct runs, or sum the concrete submission scores. The requested `freshKS_cut_le` is therefore open. `prodNK` and its submission, oracle-answer, and cut-read correspondence are not constructed. The separated campaign bound remains open; the lead review of rounds 268–269 identifies the split between adversary reads and total reads needed for composition. The KS campaign type inspected is `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`.

The two helpers use no additional adversary restriction. Focused X20 validation and diagnostics are recorded in `RR-LEAN-ROUND277-RECEIPTS.json`; prior compiled dependencies were reused. No earlier theorem or premise was changed. The first diagnostic used an incompatible toolchain; subsequent diagnostics used X20. Read-only dependency objects were referenced from the lane overlay. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
