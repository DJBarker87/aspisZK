# RR-KS round 106: actual row recovery alternatives

Proved: for each actual R33 row below 40, its first frame has the existing recovery, targeted-hit, combined-collision or prior-read alternative. Open: classification of that prior read, actual decoder-view alignment, selected-word alignment, charged-hit implication, separate-mass single-pass theorem, and the ASK/honest-read campaign theorem and figure. This model theorem advances the D4 campaign theorem contract obligation; it does not establish it.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. Results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS106Actual.lean:19` is a model theorem for arbitrary decoder, prover, and oracle. `ha` is acceptance and `budget` is the allowed first-read budget; `pos < 22` and `row < 40` select positions. The first-frame and prior-read alternatives do not restrict submissions or queries. The theorem does not identify this frame with the decoder-view frame, and does not classify the prior read into an existing charged event.

```lean
theorem accepted_actual_row_recovery_or_prior_read
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (row : Nat), row < 40 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof row) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∨
      (Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)) frame ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val)))
```

Focused X20 compile exits 0; the axiom audit and resource receipt are in `RR-KS-ROUND106-RECEIPTS.json`. Prior objects are reused. Landing check exits 0.

Stopped in item 2 at prior-read classification and actual decoder-view frame identification. The charged-hit implication, separate-mass single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
