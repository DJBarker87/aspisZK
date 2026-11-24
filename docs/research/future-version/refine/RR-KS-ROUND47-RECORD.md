# RR-KS round 47: terminal alignment (partial)

Proved two model joins: accepted nodeC terminal authentication and arithmetic use the same parsed values; canonical accepted nodeC arithmetic rows align with the run's words. Cut recovery, failure-or-collision mass transport, and the nodeC campaign figure remain open. This advances the D4 campaign theorem obligation. The deployed-verifier refinement remains paused. The real program and any bit figure are out of scope.

The comparison path in terminal authentication must already have its leaf and node inputs recorded and fold to the same root. Constructing it from the cut is still owed; this result does not recover committed cut values. No restriction on submitted proofs or oracle queries is assumed. The read budget is a query-count budget. The canonical row theorem concerns `canon P`; the existing canonicalisation transport is not itself the requested single-pass failure-or-collision theorem.

The model nodeC layout corresponds to the 66-byte node input in the item-29 extraction at `6e52deafce8`, based on `c88da9f6fbd`; `c00a8de6d66` records a lexical call-graph check, not a Lean proof. The measured public lengths are 1520 (transfer) and 1524 (withdrawal). This extraction is not a pin of record; fixtures and devnet deployment remain owed.

## Statements

`AspisRRKS47Terminal.lean:19`, `terminal_arithmetic`, model theorem. Its explicit assumptions are acceptance and the first-read budget; the two implications specify the separately recorded comparison path and its matching root. It establishes agreement or the existing collision event alongside arithmetic acceptance; it does not construct that comparison path.

```lean
theorem terminal_arithmetic (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q i, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D P H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D P H)) i = true ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))
```

`AspisRRKS47Rows.lean:17`, `canonical_terminal_rows`, model theorem. Its only hypothesis is acceptance of the canonicalised run; it establishes row alignment for that run and does not establish event or mass transport.

```lean
theorem canonical_terminal_rows (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          rows40 D (decision separatedNode) (canon P) H
```

Both focused checks exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`; details are in `RR-KS-ROUND47-RECEIPTS.json`. Earlier compiled objects were reused. Landing check exits 0.

Next: construct a recorded comparison path from the cut, close recovery, then prove word and failure-or-collision transport with separate masses and the nodeC D4 campaign calculation. Status: target not yet established.
