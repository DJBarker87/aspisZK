# RR-KS round 109: prequerying an actual frame

Proved: from any accepted nodeC model run and any row below 40, an accepted model run exists whose adversary first reads that row's actual frame. Open: an unconditional accepted nodeC example, the round 106 prior-read classification, selected-word alignment, the separate-mass single-pass theorem and the campaign theorem. This model result advances the D4 campaign theorem contract obligation; it does not establish that obligation.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

In `lean/refine/AspisRRKS109Prequery.lean:15`:

```lean
theorem prequery_preserves (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (i : Input) (a : Bytes) :
    (eval H (HitMass.original D d (prequery a i))).1 =
      (a, H a) :: (eval H (HitMass.verifier D d i)).1 ∧
    (eval H (HitMass.original D d (prequery a i))).2.2 =
      (eval H (HitMass.verifier D d i)).2
```

This model theorem has no hypotheses: it records the prequery and preserves the verifier result. It is not source refinement.

In `lean/refine/AspisRRKS109Prequery.lean:24`:

```lean
theorem accepted_prequery_frame (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (row : Nat) (hrow : row < 40)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ (a : Bytes) (P' : Prover),
      firstCell (chainR33 (pr D) (input P' H).stored H
        (input P' H).statement (input P' H).proof row) = some a ∧
      (eval H P').1 = [(a,H a)] ∧
      (eval H (HitMass.original D (decision separatedNode) P')).2.2 = true
```

The row bound selects a model row; the acceptance hypothesis identifies the run being transformed and does not constrain the adversary's submissions or queries. The constructed prover depends on the fixed oracle and input run, so this is a pointwise existence result, not an online strategy or probability bound. The first read is an adversary ASK and would be counted in Z under the requested campaign interface; this does not establish that the round 106 prior-cut and no-target conditions hold, or that a separate charge is necessary.

The exact unresolved step is obtaining an unconditional accepted nodeC witness, or proving from acceptance and the prior-cut conditions that the existing targeted-hit or combined-collision event occurs. The available `HonestAcceptedRun.model_accepted_run` proves acceptance for the legacy decision, not `decision separatedNode`; no transport of its merged-node authentication to nodeC was established here. The construction above does not prove that its prequeried frame lies in the cut before a distinct commitment frame. Thus it does not classify the prior-read alternative.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audit are in `RR-KS-ROUND109-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped at item 2, prior-read classification. Next establish the accepted nodeC fixture and its cut/no-target properties, or prove inclusion in the charged events; then selected-word alignment, the single-pass theorem and the ASK/honest-read campaign bound. Status: target not yet established.
