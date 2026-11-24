# RR-KS round 22: parameterised accepted-run facts

Proved acceptance decomposition and arithmetic-check exposure for the parameterised model decision. Clean checks, word alignment, extraction, the verifier-read budget and the D4 campaign theorem remain open. These model results advance the D4 campaign theorem obligation; they do not establish it.

`AspisRR.RoundKS22.accepted_parts` (lean/refine/AspisRRKS22Clean.lean:17):

```lean
theorem accepted_parts (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q, OraclePortAdmission.Guard (take33 (reached40 D P H)) ∧
      (reached40 D P H).rounds.length = 40 ∧
      parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (eval H (mergedAll node p q)).2 = true ∧
      arithmeticSR33 p q (reached40 D P H) = true
```

`AspisRR.RoundKS22.accepted_details` (lean/refine/AspisRRKS22Details.lean:16):

```lean
theorem accepted_details (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q i, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (eval H (mergedAll node p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D P H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D P H)) i = true
```

Both theorems apply to every node, decoder, prover and oracle. Their sole hypothesis selects an accepted run; it imposes no restriction on submissions or queries. Neither theorem proves authenticated openings or extraction. The old clean-check proof uses `authenticated_merged` for the old node input; an authentication proof for the parameterised nodeC verifier is still needed before transporting that argument. No counterexample was established.

The nodeC format corresponds to extraction 6e52deafce8 of c88da9f6fbd, not a pin of record. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524. Fixtures and devnet deployment remain outstanding. The client merged-loop link and campaign figures were not reached. The real program and any bit figure are out of scope.

The focused X20 compiles and axioms are in RR-KS-ROUND22-RECEIPTS.json; its path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
