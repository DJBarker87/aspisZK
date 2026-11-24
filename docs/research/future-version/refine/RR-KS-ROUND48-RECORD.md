# RR-KS round 48

Proved: accepted canonical nodeC model runs expose their parsed values, queries, successful merged checks and arithmetic input, with their typed rows aligned to the recorded run. Open: construction of the comparison path from the cut, recovery of committed values, the single-pass failure-or-collision mass theorem, and the campaign bound and figures. This advances the D4 campaign theorem obligation; it does not establish it.

## Statement

`AspisRR.RoundKS48.accepted_aligned`, `lean/refine/AspisRRKS48Rows.lean:17`:

```lean
theorem accepted_aligned (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          rows40 D (decision separatedNode) (canon P) H
```

The variables `D`, `P`, and `H` are arbitrary. The only hypothesis is acceptance of the canonicalized run; it is the event analyzed by the soundness argument, and imposes no submission or query restriction. This is a model theorem, composing rounds 21 and 22; it is not cut recovery, a probability bound, or a source-to-model refinement. The canonicalization transport remains necessary for arbitrary submissions. The deployed-verifier refinement is paused and remains open. The real program and any bit figure are out of scope.

The nodeC model uses the node-tag extraction recorded at `6e52deafce8`, from source `c88da9f6fbd`; the lexical call-graph check is recorded at `c00a8de6d66` and is not a Lean proof. The measured P values are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment remain outstanding; this extraction is not yet a pin of record.

## Validation and handoff

The focused compile and axiom audit are recorded in `RR-KS-ROUND48-RECEIPTS.json`; existing X20 dependency objects were reused. The compile exits 0. The landing check exits 0. The next step is to construct the cut comparison path and apply round 40 authentication, then connect extraction failure to the separate failure and collision masses before deriving the campaign bound. No campaign figure is claimed. Status: target not yet established.
