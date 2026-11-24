# RR-KS round 97: cut lookup and recovery transport

Proved: node and leaf lookup disagreements between the decoder table representative and the corresponding commitment cut imply the existing combined collision event; outside that event, path and leaf recovery agree, as do the three cut-time word maps. Open: transport from these three cut-time tables to the decoder's later single table, the charged-hit implication, separate-mass single-pass theorem, ASK/honest read split, campaign theorem and figure. This model work advances the D4 campaign theorem obligation; it does not establish it.

Item 1 and the terminal arm of item 2 were established in rounds 77–80 and 86 and are reused. These results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

All four statements are model lemmas, not source refinements. Their `consistent` hypothesis is the oracle evaluation consistency fact and `budget` is the allowed first-read budget; all other parameters are arbitrary. The collision is a conclusion, not an assumption. The three-table word result does not yet identify the decoder's later single table with those three tables. The full statements follow in the namespaces opened by their files.

`lean/refine/AspisRRKS97Lookup.lean:15`:

```lean
theorem node_lookup_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes) (d : State) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) d =
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node
      (BinRawByteCutRecovery.cut v.1 frame)) d ∨ BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS97Leaf.lean:14`:

```lean
theorem leaf_lookup_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes)
    (tag : BinMerkle32Path.Byte) (width : Nat) (d : State) :
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) d =
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width
      (BinRawByteCutRecovery.cut v.1 frame)) d ∨ BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS97Recovery.lean:14`:

```lean
theorem recovery_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame)))
      (leaves tag width (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS97Words.lean:15`:

```lean
theorem words_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (f0 f2 f30 : Bytes) (r0 r2 r30 : State) :
    AspisRR.RoundKS95.words node (tableBefore emptyTable v.1 f0)
      (tableBefore emptyTable v.1 f2) (tableBefore emptyTable v.1 f30) r0 r2 r30 =
    wordsFromMaps
      (fun i => AspisRR.RoundKS79.cutMap node 0x71 480 v.1 f0 r0 i.val)
      (fun i => AspisRR.RoundKS79.cutMap node 0xf1 128 v.1 f2 r2 i.val)
      (fun i => AspisRR.RoundKS79.cutMap node 0x72 128 v.1 f30 r30 i.val) ∨
    BinCombinedMerkleCollision.Coll iv Q v
```

The focused X20 compiles exit 0 with axiom audits and resource receipts in `RR-KS-ROUND97-RECEIPTS.json`; earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 after three cut-time tables: relate the decoder's later table to each cut, establish the charged-hit implication, and average and transport separate failure and collision masses. The campaign theorem and figure remain open. Status: target not yet established.
