# RR-KS round 107: prior-read trace example

Proved: a consistent, two-first-read trace has an early unpredicted repeated frame and neither existing collision event. Open: whether this trace phenomenon occurs in an accepted actual R33 run, the charge if it does, actual decoder-view frame identification, selected-word alignment, the single-pass theorem, and the campaign theorem. This model example advances the D4 campaign theorem contract obligation; it does not establish it.

The example concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

In `lean/refine/AspisRRKS107Prior.lean`, `s n` is the constant state with byte `n`, and `exampleTrace` is `[([], s 1), ([0], s 2), ([], s 1)]`. These are model-level statements, with no hypotheses:

```lean
theorem repeated_early_frame :
    Read (BinRawByteCutRecovery.cut exampleTrace [0]) [] ∧
    firstIdx ([] : Bytes) exampleTrace < firstIdx ([0] : Bytes) exampleTrace ∧
    ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j [] ≠ some (s 3)

theorem example_no_charged_collision :
    ¬ hitsBad (AllAddressCollision.bad (s 0) AspisRR.RoundKS60.nodeCTarget 2)
        emptyTable exampleTrace ∧
    ¬ BinCombinedMerkleCollision.Coll (s 0) 2 (exampleTrace, ())

theorem example_consistent : ∀ q ∈ exampleTrace, q.2 = exampleOracle q.1

theorem example_budget : firstReads emptyTable exampleTrace ≤ 2
```

They appear at lines 16, 30, 43, and 46 respectively. They show that first-read ordering, nonprediction, consistency, budget, and the two event definitions alone do not force a charged collision. The example is not shown to be an actual decoder frame or accepted R33 execution; it does not classify the case in round 106 or establish an additional charge. No new assumption on submissions or queries is made.

The focused X20 compile exits 0; its source hash, resource receipt, and axiom audit are in `RR-KS-ROUND107-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped in item 2 at classification of the actual prior-read case. Next: establish an accepted actual-run example and its charge, or prove that actual-run structure forces a charged event, then identify decoder-view frames. The single-pass and campaign bounds and campaign figure remain open. Status: target not yet established.
