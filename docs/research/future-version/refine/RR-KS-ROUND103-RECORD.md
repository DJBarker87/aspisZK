# RR-KS round 103: recovery or a prior cut read

Proved: an accepted nodeC model run with a first-read budget recovers each selected opening at a recorded frame, or has a targeted hit, a combined collision, or an unpredicted frame already read inside the relevant commitment cut. Open: eliminate or charge that last alternative for the actual decoder frame, selected-word alignment, the charged-hit implication, separate-mass single-pass transport, and the ASK/honest-read campaign theorem and figure. This model result advances the D4 campaign theorem contract obligation; it does not establish that theorem.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS103PriorRead.lean:18` is a model theorem, not a source refinement. All parameters are arbitrary. `ha` is acceptance, `budget` is the allowed first-read budget, and `Read` identifies the recorded frame; these are the same hypotheses as round 102. The latter is an intermediate frame property and does not restrict adversary submissions or queries. There is no assumed first-occurrence order or collision-freeness.

```lean
theorem accepted_frame_recovery_or_prior_read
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
      (Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)) frame ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val))
```

The last alternative says the frame occurs inside the first-occurrence commitment cut and has no selector predicting that root. Row order alone does not order first occurrences: the previously compiled `AspisRRKS99CutOrder.lean` theorem `repeated_later_frame` gives a trace with a later repeated occurrence but an earlier first occurrence. That generic trace does not prove the actual decoder case is possible. Establishing that it is impossible, or charging the prior read with the correct event, remains necessary; no new restriction on queries has been assumed.

The focused X20 compile exits 0; its axiom audit and resource receipt are in `RR-KS-ROUND103-RECEIPTS.json`. Dependencies and earlier proofs are reused. Landing check exits 0.

Stopped in item 2 at the early unpredicted prior-read case for the actual decoder frame. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
