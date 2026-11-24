# RR-KS round 77: nodeC cut recovery

Proved: accepted nodeC model runs recover each selected packed value and salt from the actual commitment cut, outside the nodeC target-hit or combined-collision event. Selected packed words agree with the cut map outside the same events. Accepted canonical runs also share the parsed data and arithmetic rows with this recovery. Open: transport the cut map through the arithmetic checks, the failure-or-collision mass theorem, and campaign_D4 with the Q/Z read split. These results advance the D4 campaign theorem obligation; they do not establish it.

Scope: model theorems, not a source-to-model refinement. The node layout corresponds to the item-29 emission in extraction 6e52deafce8; its lexical call-graph check c00a8de6d66 is not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment are outstanding. The measured public byte lengths are 1520 and 1524. The real program and any bit figure are out of scope. The deployed-verifier refinement remains paused.

The construction walks the cut table directly using the recorded accepted path and collision disjunction. It does not construct the round 51 indexed comparison path or prove recovery of unselected coordinates. The two collision events remain separate; no event mass is asserted here. No restriction on submitted proofs or oracle queries is introduced.

All seven focused compiles exit 0; receipt details and axiom outputs are in RR-KS-ROUND77-RECEIPTS.json. The dependencies are reused from X20. The source revision in the receipts is the parent revision; hashes identify the new sources. Landing check exits 0.

## Statements and hypotheses

Full declarations follow; each is a model theorem. The generic log lemmas assume consistency, first-read budget, and inclusion in the observed run; the leaf lemma also assumes its fixed-width encoding and recorded entry. The recovery lemma assumes the recorded path and leaf. These are intermediate deterministic interfaces, not restrictions imposed on an adversary. The accepted-run theorems discharge those interfaces from acceptance and the query-count budget; the aligned theorem additionally uses the canonical prover. The clean collision condition in the walk helper is discharged as a disjunction in the accepted theorem.

### walk_of_recorded

`lean/refine/AspisRRKS77Walk.lean:18`.

```lean
theorem walk_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : BinMerkleRecordedLog.Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    {slots : List (Fin 2)} (path : Path slots) (value : State)
    (reads : ∀ a ∈ AspisRR.RoundKS23.trace path value H, Read log a) :
    BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      slots (AspisRR.RoundKS23.fold path value H) = some value
```

### accepted_cut_walk

`lean/refine/AspisRRKS77Accepted.lean:17`.

```lean
theorem accepted_cut_walk (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
        BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
        BinMerkleTable.walk
          (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
            (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
              (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
          (BinMultiproof.slots 18 (index q k.val pos)) (committedRoot p k.val) =
            some (H (leaf p k.val pos))
```

### lookup_leaf_of_recorded

`lean/refine/AspisRRKS77Leaf.lean:15`.

```lean
theorem lookup_leaf_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes)
    (hw : packed.length = width) (hs : salt.length = 32)
    (entry : (leafInput tag packed salt, H (leafInput tag packed salt)) ∈ log) :
    lookupLeaf (leaves tag width log) (H (leafInput tag packed salt)) = some (packed, salt) ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

### recover_of_recorded

`lean/refine/AspisRRKS77Recovery.lean:15`.

```lean
theorem recover_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes)
    (hw : packed.length = width) (hs : salt.length = 32)
    {slots : List (Fin 2)} (path : Path slots)
    (reads : ∀ a ∈ (leafInput tag packed salt ::
      AspisRR.RoundKS23.trace path (H (leafInput tag packed salt)) H), Read log a) :
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) (leaves tag width log)
      slots (AspisRR.RoundKS23.fold path (H (leafInput tag packed salt)) H) = some (packed,salt) ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

### accepted_cut_recovery

`lean/refine/AspisRRKS77CutRecovery.lean:20`.

```lean
theorem accepted_cut_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
        BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
        recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
          (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
            (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
          (leaves (tag k.val) (width k.val)
            (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
              (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
          (BinMultiproof.slots 18 (index q k.val pos)) (committedRoot p k.val) =
          some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

### accepted_aligned_cut_recovery

`lean/refine/AspisRRKS77Aligned.lean:20`.

```lean
theorem accepted_aligned_cut_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) = rows40 D (decision separatedNode) (canon P) H ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
        BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
        recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
          (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) (canon P))).1
            (AspisRR.RoundKS71.frames40 separatedNode D (canon P) H k)))
          (leaves (tag k.val) (width k.val)
            (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) (canon P))).1
              (AspisRR.RoundKS71.frames40 separatedNode D (canon P) H k)))
          (BinMultiproof.slots 18 (index q k.val pos)) (committedRoot p k.val) =
          some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

### accepted_selected_words

`lean/refine/AspisRRKS77Words.lean:29`.

```lean
theorem accepted_selected_words (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       ∀ k : Fin 3, ∀ pos, pos < 22 →
          packed p q k.val (index q k.val pos) = cutWord D P H p k (index q k.val pos))
```

## Next obligation

Use `accepted_selected_words` to replace the recovered maps in the `AspisChecks` transport, preserving both collision events and their individual masses. Then establish the terminal arm of the single-pass failure-or-collision theorem and the campaign bound with capMax charged only to adversary reads Z; total Q belongs only in collision terms. No campaign figure is established in this round. Status: target not yet established.
