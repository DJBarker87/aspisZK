# RR-KS round 55 — recorded terminal paths

Proved: accepted nodeC rows, terminal-log path reads, and terminal comparison authentication share the same parsed run. Open: the actual indexed commitment cut, word alignment and failure-or-collision transport, and the split-read campaign theorem and figure. This advances the D4 campaign theorem obligation; it does not establish that theorem.

`AspisRR.RoundKS55.accepted_recorded_auth`, `lean/refine/AspisRRKS55Terminal.lean:20`, is a model theorem. Its complete statement is:

```lean
theorem accepted_recorded_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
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
        (∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a) ∧
        (∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q
                (eval H (HitMass.original D (decision separatedNode) (canon P))))
```

The hypotheses are acceptance of the canonical run and the stated total first-read budget; neither restricts submitted inputs or queries. The theorem combines separately obtained recorded and comparison paths. It does not identify either with an indexed commitment cut, and does not establish a source refinement. The compile and axiom audit are in `RR-KS-ROUND55-RECEIPTS.json`.

The comparison target is the node-tag extraction at `6e52deafce8` from `c88da9f6fbd`. Its `multiproof.binary_parent` and `merged_level_loop.body` use the 66-byte layout 0x12 || left || 0xFF || right. The `c00a8de6d66` lexical call-graph check reports that node_hash4 is absent; it is not a Lean proof. The measured P values are 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deploy remain open, so this is not a pin of record.

The round 54 file-wide heartbeat settings remain in the existing files. The new-files-only instruction prevented modifying those files. Landing check exits 0.

Next: connect the actual commitment cut to the indexed layer, establish its start, root, and terminal-log inputs, and apply terminal authentication; then complete word alignment and the separate failure-or-collision masses, followed by campaign_D4 with capMax charged only to adversary reads. The deployed-verifier refinement is paused. The real program and any bit figure are out of scope. Status: target not yet established.
