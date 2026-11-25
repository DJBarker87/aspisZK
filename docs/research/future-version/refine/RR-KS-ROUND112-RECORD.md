# RR-KS round 112: commitment-row recovery

Proved: recovery at each tree's own commitment frame, outside the existing targeted-hit and combined-collision events. Open: concrete ordering from commitment frames to later rows, the full prior-read classification, selected-word alignment, the separate-mass single-pass theorem and the D4 campaign theorem. This model result advances the D4 campaign theorem contract obligation; it does not establish that theorem.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. The measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS112CommitRecovery.lean:18` states:

```lean
theorem accepted_commitment_row_recovery
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D
            (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) (OraclePortReachedRootsC6.frameRow k)))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

This model theorem specializes round 101's first-occurrence recovery theorem to the actual commitment frame. Its only hypotheses are acceptance and the first-read budget, as in round 101; the index and position range selects an authenticated opening. It does not establish any new ordering between different frames or source refinement. The frame uses `frameRow`, definitionally the `commitRow` of round 111. Round 111 already proves that its values 0, 2, and 30 precede row 31, the challenge frame from which the query index is decoded. For rows before a tree's commitment the prior-read arm is genuine, and the campaign does not need recovery at those rows.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audit are in `RR-KS-ROUND112-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped within item (a): the concrete transcript link list and its read premises are not established. In ordinary rows the sampler also reads an advance input, so connecting consecutive first frames requires the intervening advance input; rows 26 and 31 have distinct sampler shapes. The next step is to prove their concrete transitions and reads, including rows 33–39, and compose them with the commitment-path result. Items (b) and (c) for all later rows remain open; the prior-read disjunct has only been removed at the commitment row. Selected-word alignment, separate-mass single-pass transport and the ASK/honest-read campaign bound remain open. Status: target not yet established.
