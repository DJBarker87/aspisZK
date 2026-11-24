# RR-KS round 54: terminal authentication and indexed cuts

Proved: accepted nodeC rows and terminal authentication use the same parsed run; an indexed cut satisfying the stated root and recording conditions authenticates the opened leaf or yields a collision. Open: show those conditions for the actual commitment cut; complete word alignment and the single-pass failure-or-collision transport, then the campaign theorem and figure. The deployed-verifier refinement is paused. The real program and any bit figure are out of scope.

Obligation: advances the D4 campaign theorem by connecting the accepted terminal authentication interface to indexed paths; it does not establish campaign_D4.

Both results are model theorems, not source refinements. They concern nodeC in the model associated with the item-29 emission extracted at 6e52deafce8; that emission is not a pin of record. Its node4 check is lexical, not a Lean proof; fixtures and devnet deployment remain owed. Measured P is 1520 for transfer and 1524 for withdrawal.

The hypotheses `ha` and `budget` are accepted execution and a first-read count budget, respectively. The universally quantified comparison in `accepted_cut_auth` has three antecedents: its starting digest matches the layer entry, its computed root matches the commitment, and its inputs are recorded. These describe a candidate comparison cut; they do not establish such a cut for the accepted run. No restriction on adversarial submissions or queries is assumed. The collision alternative is retained.

## Accepted rows and terminal authentication

`AspisRRKS54Terminal.lean:20`:

```lean
theorem accepted_aligned_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q
        (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      AspisR1.OraclePortReaderPlumbingC6.reword
        (AspisR1.BinCompiledRunWordStability.wordsFromRun D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          AspisR33.Checked.rows40 D (decision separatedNode) (canon P) H ∧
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
              BinCombinedMerkleCollision.Coll iv Q
                (eval H (HitMass.original D (decision separatedNode) (canon P)))
```

## Indexed cut authentication

`AspisRRKS54Cut.lean:21`:

```lean
theorem accepted_cut_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
      ∀ (layer : Nat → State) (b : Bytes),
        layer (index q kind pos) = H b →
        AspisRR.RoundKS51.cutRoot H 18 layer (index q kind pos) = committedRoot p kind →
        RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
          (b :: AspisRR.RoundKS52.cutInputs H 18 layer (index q kind pos)) →
        leaf p kind pos = b ∨ BinCombinedMerkleCollision.Coll iv Q
          (eval H (HitMass.original D (decision separatedNode) (canon P)))
```

Validation: focused X20 compiles and axiom results are in RR-KS-ROUND54-RECEIPTS.json. The missing round 52 object was rebuilt from its committed source in the lane overlay. Earlier dependency objects were reused. The next step is to derive the indexed layer and its recorded inputs from the actual accepted commitment cut, then finish the failure-or-collision transport with separate masses and the campaign read split.

Status: target not yet established.

Landing check exits 0.
