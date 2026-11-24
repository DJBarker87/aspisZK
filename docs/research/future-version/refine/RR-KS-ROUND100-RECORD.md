# RR-KS round 100: predicted-root decoder recovery

Proved: an accepted nodeC run recovers its selected opening in the table before any recorded frame that predicts its commitment root, or one of the existing targeted-hit and combined-collision events occurs. Open: proving that the actual decoder frame satisfies the prediction property, or establishing another path to selected-word alignment, the charged-hit implication, the separate-mass single-pass theorem and the ASK/honest-read campaign theorem. This model lemma advances the D4 campaign theorem contract obligation; it does not establish that theorem.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; the call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The theorem is a model lemma, not a source refinement. `ha` is acceptance, `budget` is the allowed first-read budget, and the two unnamed implications require the selected frame to be recorded and to predict the chosen root. These are intermediate structural conditions, not established facts about the actual decoder frame and not restrictions imposed on adversary submissions or queries. Other parameters are arbitrary. The proof derives evaluation consistency and the accepted authentication paths, then uses the targeted-hit event and the existing combined-collision event; it does not assume collision-freeness.

`lean/refine/AspisRRKS100Prediction.lean:20`:

```lean
theorem accepted_prediction_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes) (j : Fin 5),
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
      AspisRR.RoundKS60.nodeCTarget j frame = some (committedRoot p k.val) →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

The focused X20 compile exits 0; the axiom audit and resource receipt are in `RR-KS-ROUND100-RECEIPTS.json`. Earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at actual decoder-frame root prediction or an alternative selected-word alignment argument. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
