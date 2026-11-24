# RR-KS round 98: recovery at later cuts

Proved: successful node and leaf lookup, and successful path and leaf recovery, persist from a recorded log to a containing recorded log unless the existing combined collision event occurs. The recovery transports to the parameterised decoder table at a later containing cut. Open: prove that the actual decoder frame has the needed cut containment, connect the decoded chain to the charged hit, transport the separate masses, and prove the campaign theorem and figure. This model work advances the D4 campaign theorem obligation; it does not establish it.

Item 1 and the terminal arm of item 2 were established in rounds 77–80 and 86 and are reused. Results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

All statements below are model lemmas, not source refinements. `consistent` is oracle evaluation consistency; `budget` is the permitted first-read budget. `nested` and `recorded` state structural containment of the logs used by the generic lemma. `found` specifies the successful recovery or lookup being transported. These are intermediate facts to establish at the actual call site, not constraints imposed on adversary submissions or queries. No collision-freeness is assumed: collision is an alternative conclusion. The generic node function is arbitrary. The full statements follow in the namespaces opened by their files.

`lean/refine/AspisRRKS98LaterLookup.lean:14`:

```lean
theorem node_lookup_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (d : State) (c : Children)
    (found : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node early) d = some c) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node late) d = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS98LaterLookup.lean:40`:

```lean
theorem leaf_lookup_later {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (d : State) (c : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.lookupLeaf (leaves tag width early) d = some c) :
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width late) d = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS98LaterRecovery.lean:14`:

```lean
theorem recovery_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node early)
      (leaves tag width early) slots root = some data) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node late)
      (leaves tag width late) slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v
```

`lean/refine/AspisRRKS98Decoder.lean:14`:

```lean
theorem decoder_recovery_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (earlyFrame lateFrame : Bytes)
    (nested : ∀ e ∈ BinRawByteCutRecovery.cut v.1 earlyFrame,
      e ∈ BinRawByteCutRecovery.cut v.1 lateFrame)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 earlyFrame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 earlyFrame)) slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 lateFrame)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v
```

The focused X20 compiles exit 0 with axiom audits and resource receipts in `RR-KS-ROUND98-RECEIPTS.json`; earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at the actual decoder-frame cut containment and successful selected-word alignment. The charged-hit implication, separate-mass single-pass theorem, ASK/honest read split, campaign theorem and figure remain open. Status: target not yet established.
