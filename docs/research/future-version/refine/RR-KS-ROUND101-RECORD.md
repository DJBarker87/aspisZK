# RR-KS round 101: recovery at a later cut

Proved: accepted nodeC selected openings recover at a cut whose first occurrence follows the corresponding commitment frame, or one of the existing collision events occurs. Open: establish the structural ordering for the actual decoder frame, selected-word alignment, the charged-hit implication, the separate-mass single-pass theorem and the ASK/honest-read campaign theorem. This model lemma advances the D4 campaign theorem contract obligation; it does not establish that theorem.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The theorem is a model lemma, not a source refinement. Its parameters are arbitrary; `ha` is acceptance and `budget` is the allowed first-read budget. The implication's first-occurrence ordering is an intermediate structural condition on the chosen cut, not an established property of the actual decoder frame and not an adversary restriction. The proof combines the accepted commitment-cut recovery with persistence at an ordered cut, retaining both existing collision events. It does not assume collision-freeness.

`lean/refine/AspisRRKS101Later.lean:18`:

```lean
theorem accepted_later_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes),
      firstIdx (AspisRR.RoundKS71.frames40 separatedNode D P H k)
          (eval H (HitMass.original D (decision separatedNode) P)).1 ≤
        firstIdx frame (eval H (HitMass.original D (decision separatedNode) P)).1 →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) 
```

The focused X20 compile exits 0; its axiom audit and resource receipt are in `RR-KS-ROUND101-RECEIPTS.json`. Earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at establishing actual decoder-frame ordering or a valid alternative prediction argument. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
