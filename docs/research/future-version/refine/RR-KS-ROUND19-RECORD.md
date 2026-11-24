# RR-KS round 19: canonicalisation transport

Proved that canonicalisation preserves the single-pass log and decision for any decision, and preserves the extractor's same-view relation. The nodeC extraction-failure link, verifier-read budget, D4 campaign theorem and campaign figures remain open. The client merged-loop link is not reached. This advances the D4 campaign theorem obligation; it does not establish that obligation.

`AspisRR.RoundKS19.original_canon` (lean/refine/AspisRRKS19Canon.lean:15) is a model theorem, with full statement:

```lean
theorem original_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (HitMass.original D d (canon P)) =
      ((eval H (HitMass.original D d P)).1,
        (canonInput (eval H (HitMass.original D d P)).2.1,
          (eval H (HitMass.original D d P)).2.2))
```

`AspisRR.RoundKS19.same_single_canon` (lean/refine/AspisRRKS19Canon.lean:25) is a model theorem, with full statement:

```lean
theorem same_single_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    R16CanonExtractor.Same (view (eval H (HitMass.original D d P)))
      (view (eval H (HitMass.original D d (canon P))))
```

The parameters are universally quantified; neither theorem assumes a property of the adversary, its submissions, or its queries. No source refinement or probability bound follows from these equalities alone. The remaining proof must transport the recorded experiment's accepted clean checks and word alignment to the parameterised decision and establish the relevant extraction argument. The existing `union_at` also includes the classifier-hit event and the bank-abort mass; no collision-only implication is asserted here. No counterexample to the requested claim was compiled.

The model's nodeC corresponds to the format in client extraction 6e52deafce8, which is not a pin of record. The separate node-hashing code is c88da9f6fbd and the lexical call-graph check is c00a8de6d66. The measured public lengths are 1520 and 1524. Fixtures and devnet deployment are outstanding. The real program and any bit figure are out of scope.

The successful X20 compile and axioms are recorded in RR-KS-ROUND19-RECEIPTS.json; the path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
