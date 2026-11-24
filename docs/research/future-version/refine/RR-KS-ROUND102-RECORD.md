# RR-KS round 102: recovery or an early unpredicted frame

Proved: in an accepted nodeC model run, recovery at every recorded frame holds, or a targeted hit, combined collision, or an early unpredicted-frame case holds. Open: exclude that last case for the actual decoder frame, selected-word alignment, the charged-hit implication, separate-mass single-pass transport, and the ASK/honest-read campaign theorem and figure. This model theorem advances the D4 campaign theorem contract obligation; it does not establish that theorem.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The theorem is a model result, not a source refinement. Its parameters are arbitrary. `ha` is acceptance, `budget` is the allowed first-read budget, and `Read` identifies the recorded frame under consideration; the latter is an intermediate frame property and is not a restriction on adversary submissions or queries. No collision-freeness or first-occurrence order is assumed. The final alternative exposes precisely the case not settled by the previous recovery lemmas: a first read before the commitment frame with no matching selector. It is not proved impossible for the actual decoder frame.

`lean/refine/AspisRRKS102Frame.lean:19`:

```lean
theorem accepted_frame_recovery_or_early_unpredicted
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes),
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∨
      (firstIdx frame (eval H (HitMass.original D (decision separatedNode) P)).1 <
       firstIdx (AspisRR.RoundKS71.frames40 separatedNode D P H k)
         (eval H (HitMass.original D (decision separatedNode) P)).1 ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val)) 
```

The focused X20 compile exits 0; its axiom audit and resource receipt are in `RR-KS-ROUND102-RECEIPTS.json`. Earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at the actual decoder-frame root prediction or an alternative argument ruling out the early unpredicted case. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
