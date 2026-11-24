# RR-KS round 110: honest fixture node mismatch

Proved: the existing honest-run oracle gives different answers for the legacy and nodeC zero-child node addresses. Open: an unconditional accepted nodeC example, the prior-read classification, the separate-mass single-pass theorem and the campaign theorem. This model result advances the D4 campaign theorem contract obligation by identifying an obstruction in the existing fixture; it does not establish that obligation.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

In `lean/refine/AspisRRKS110Fixture.lean:12`:

```lean
theorem separated_zero_answer :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) =
      HonestOracle.code 0xFF
```

In `lean/refine/AspisRRKS110Fixture.lean:18`:

```lean
theorem honest_oracle_node_mismatch :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) ≠
      HonestCausalSchedule.H (AspisRR.Fixed.nodeAddress 0 0)
```

These are model theorems without hypotheses, not source refinements. The second uses the previously proved legacy zero-node answer. Consequently a proposed transport that equates this fixture oracle's old and nodeC answers for all children is false, already for zero children. This does not prove the fixture rejects at nodeC: its complete authentication trace remains to be examined.

The classification remains open. Round 109's prequery construction is conditional on an accepted nodeC run; the existing unconditional accepted fixture is for the legacy decision. The exact missing step is a nodeC authentication construction for that fixture (or another unconditional accepted nodeC example), or a proof that the prior-read alternative implies the existing targeted-hit or combined-collision event. The prequery, when available, is an adversary ASK and is counted in Z; this observation does not prove the prior-cut/no-target conditions or an additional charge.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audit are in `RR-KS-ROUND110-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped at item 2, prior-read classification. Next construct and verify nodeC authentication for an accepted run, or prove the charged-event implication; then selected-word alignment, the single-pass theorem and the ASK/honest-read campaign bound. Status: target not yet established.
