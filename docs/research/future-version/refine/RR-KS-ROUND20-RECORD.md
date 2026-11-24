# RR-KS round 20: parameterised acceptance

Proved acceptance transport to the decision, the guard on an accepted parameterised decision, and validity of the first 33 canonical rows. The clean checks, word alignment, extraction link, verifier-read budget and D4 campaign theorem remain open; the client merged-loop link and campaign figures were not reached. This advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS20.accepted_decision` (lean/refine/AspisRRKS20Clean.lean:16) is a model theorem:

```lean
theorem accepted_decision (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D d P)).2.2 = true) :
    (eval H (d (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true
```

It transfers the acceptance event to the decision for any decision. `AspisRR.RoundKS20.accepted_guard` (lean/refine/AspisRRKS20Clean.lean:26) is a model theorem:

```lean
theorem accepted_guard (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    OraclePortAdmission.Guard (take33 (reached40 D P H))
```

It derives the guard from acceptance for any node address. `AspisRR.RoundKS20.canonical_valid` (lean/refine/AspisRRKS20Clean.lean:37) is a model theorem:

```lean
theorem canonical_valid (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true) :
    ∀ row, row < 33 → LiteralTranscript.valid row ((input (canon P) H).proof row)
```

Its acceptance hypothesis selects the accepted event; it is not a restriction on the prover or its queries. The other two acceptance hypotheses have the same role. No collision exclusion or query budget is assumed. These results do not prove clean checks or extractor correctness. The old single-pass result includes a failure-or-collision event; no collision-only implication or counterexample is claimed here. The next step is to transport the accepted clean checks and word alignment for the parameterised decision, then resolve the requested extraction implication and its event accounting.

The nodeC format corresponds to client extraction 6e52deafce8 of c88da9f6fbd; it is not a pin of record. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. The measured public lengths are 1520 and 1524. Fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope.

The focused X20 compile and axioms are in RR-KS-ROUND20-RECEIPTS.json; its path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
