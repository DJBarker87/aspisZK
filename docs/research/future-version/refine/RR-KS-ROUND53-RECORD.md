# RR-KS round 53

Proved a model-level alignment of accepted nodeC rows and terminal authentication on the same parsed values and queries. The actual commitment-cut construction and its inclusion in the terminal log remain open; consequently committed-value recovery, failure-or-collision mass transport, and the D4 campaign figure remain open.

Obligation: this advances the D4 campaign theorem by joining the accepted arithmetic rows to the existing terminal authentication alternative. It does not establish that theorem.

## Theorem

[AspisRRKS53Terminal.lean:21](../lean/refine/AspisRRKS53Terminal.lean)

```lean
theorem aligned_terminal_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          rows40 D (decision separatedNode) (canon P) H ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P)))
```

The decoder, prover, oracle, initial state, and budget are arbitrary. The hypotheses are acceptance of the canonical run and a bound on its total first reads. The comparison path's recorded-input and matching-root conditions are the conditions of the existing authentication result; they are conclusions nested under the path quantifier, not restrictions on the adversary. The result authenticates a supplied comparison path or reports a collision. It does not produce a comparison path from the actual commitment cut or establish a mass bound.

## Scope and next step

The model uses nodeC against the item-29 emission from source c88da9f6fbd, extraction 6e52deafce8, and lexical call-graph check c00a8de6d66. The emission has the 66-byte binary layout; the call-graph check is not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deploy are owed; this emission is not a pin of record. The real program and any bit figure are out of scope. Deployed-verifier refinement is paused, not dropped.

The next step is to connect the actual commitment cut to indexed layers and prove its node inputs appear in the terminal log. Then apply this theorem, complete the failure-or-collision transport with separate masses, and prove campaign_D4 with capMax only on adversary-owned reads and total reads only in collision terms. The requested numerical campaign figure has not been established.

## Validation

Focused compile receipts, source hash, revision, resource measurements, search paths, and axiom audit are in [RR-KS-ROUND53-RECEIPTS.json](RR-KS-ROUND53-RECEIPTS.json). The second attempt corrects the first attempt's item-29 search-path entry. Existing dependency objects were reused. Landing check exits 0.

Status: target not yet established.
