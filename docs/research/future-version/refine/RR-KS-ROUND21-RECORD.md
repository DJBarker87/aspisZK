# RR-KS round 21: parameterised row reconstruction

Proved canonical row reconstruction for the parameterised decision on accepted runs. Clean checks, word alignment, single-pass extraction, the verifier-read budget and the D4 campaign theorem remain open. This model theorem advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS21.rows_eq` (lean/refine/AspisRRKS21Rows.lean:21):

```lean
theorem rows_eq (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144) :
    reword (BinCompiledRunWordStability.wordsFromRun D
      (view (eval H (HitMass.original D (decision node) (canon P)))))
      (typedRows p q (reached40 D (canon P) H)) =
        rows40 D (decision node) (canon P) H
```

The only hypothesis selects an accepted run; the theorem applies to any node, decoder, prover, oracle, parsed value and query vector. It does not restrict submitted inputs or queries. It reconstructs the 40 recorded rows from the reached transcript, using round 20's canonical validity, but does not prove the checks on those rows or relate extraction failure to the recorded failure-or-collision event. No counterexample to those remaining statements was established.

The nodeC format corresponds to client extraction 6e52deafce8 of c88da9f6fbd, not a pin of record. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524. Fixtures and devnet deployment remain outstanding. The client merged-loop link and campaign figures were not reached. The real program and any bit figure are out of scope.

The focused X20 compile and axioms are in RR-KS-ROUND21-RECEIPTS.json; its path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
