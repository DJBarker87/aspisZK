# RR-KSW round 1: query-row selected words

Proved conditionally: at the row-31 decoder-view frame, each selected recovery returns the committed payload and salt, and its selected payload map agrees with the commitment-cut word used by the nodeC run-word builder. The conditional hypothesis is `RecoveryAt31`; the read-order lane (a) must prove it. Open: connect the decoder's complete `choose`/`wordsFromMaps` representation to this map equality in the exact single-pass interface, then join the single-pass and campaign lanes. These model results advance the D4 campaign theorem contract obligation; they do not establish it.

The results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd. Its binary parent and merged loop use the 66-byte node layout; call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

The sole cross-lane hypothesis is the following row-31 instance of round 106 with the prior-read alternative removed, universally quantified over decoder, prover, oracle, initial state and budget. It does not restrict submissions or queries. Its proof is assigned to lane (a).

`lean/refine/AspisRRKSW1Alignment.lean:20`

```lean
def RecoveryAt31 : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof 31) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos))
```

The following model theorems assume acceptance, the permitted first-read budget, and absence of the existing targeted-hit and combined-collision events. Their positional bounds select openings and do not constrain adversary actions. The first also records the unconditional round 79 whole-word builder equality on accepted runs; round 80 supplies its law transport without the new hypothesis. The second equality concerns the payload map at selected indices, not yet the full decoder output. No new probability term or charge is introduced.

`lean/refine/AspisRRKSW1Alignment.lean:37`

```lean
theorem query_row_recovery_and_cut_words (recovery : RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) P))) = AspisRR.RoundKS78.cutWords D P H p ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∧
      packed p q k.val (index q k.val pos) = AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos)
```

`lean/refine/AspisRRKSW1Alignment.lean:75`

```lean
theorem selected_table_word_eq_cut_word (recovery : RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val)).map Prod.fst =
      AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos)
```

The focused X20 compile exits 0; its source hash, resource receipt, ordered search path, and axiom audit are in `RR-KSW-ROUND1-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped before the full decoder `choose`/`wordsFromMaps` bridge and the separate-mass single-pass theorem. The row-31 recovery hypothesis, campaign theorem, deployed-verifier refinement, fixtures and devnet deployment remain open. Status: target not yet established.
