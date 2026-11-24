# RR-KS round 56 — aligned conditional cut authentication

Proved: aligned accepted rows and conditional indexed-cut authentication for the same parsed run. Open: the actual commitment cut and its starting digest, root and terminal-log inputs; terminal failure-or-collision transport; the split-read campaign theorem and figure. This model result advances the D4 campaign theorem obligation but does not establish it.

`AspisRR.RoundKS56.aligned_cut_auth`, `lean/refine/AspisRRKS56Cut.lean:20`, has the complete statement:

```lean
theorem aligned_cut_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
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
      ∀ (layer : Nat → State) (b : Bytes),
        layer (index q kind pos) = H b →
        AspisRR.RoundKS51.cutRoot H 18 layer (index q kind pos) = committedRoot p kind →
        RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
          (b :: AspisRR.RoundKS52.cutInputs H 18 layer (index q kind pos)) →
        leaf p kind pos = b ∨ BinCombinedMerkleCollision.Coll iv Q
          (eval H (HitMass.original D (decision separatedNode) (canon P)))
```

The hypotheses are acceptance and the total first-read budget. The three conditions inside the conclusion apply to a proposed comparison cut; they have not been discharged for the actual commitment cut. The theorem combines accepted row alignment and the prior conditional authentication theorem, and is not a source refinement. Validation and axiom audit are in `RR-KS-ROUND56-RECEIPTS.json`.

The comparison target is the node-tag extraction at `6e52deafce8` from `c88da9f6fbd`. Its `multiproof.binary_parent` and `merged_level_loop.body` use the 66-byte layout 0x12 || left || 0xFF || right. The `c00a8de6d66` lexical call-graph check reports that node_hash4 is absent; it is not a Lean proof. The measured P values are 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deploy remain open, so this is not a pin of record.

The round 54 file-wide heartbeat settings remain in the existing files. Landing check exits 0.

Next: identify the actual commitment cut and prove its start, root, and terminal-log inputs, then apply terminal authentication; complete the terminal arm and the separate failure-or-collision masses, followed by campaign_D4 with capMax charged only to adversary reads. The deployed-verifier refinement is paused. The real program and any bit figure are out of scope. Status: target not yet established.
