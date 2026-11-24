# RR-KS round 96: decoder table representation

Proved: the decoder's table representative and the actual commitment cut have the same node and leaf entries; each node or leaf lookup agrees or yields two distinct cut entries with the same digest. Open: connecting those witnesses to the existing collision events, recovery and decoder word alignment, the charged-hit implication, separate-mass single-pass theorem, ASK/honest read split, and campaign figure. This model work advances the D4 campaign theorem obligation; it does not establish that theorem.

Item 1 and the terminal arm of item 2 were established in rounds 77–80 and 86 and are reused. These results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The full statements follow in the namespaces opened by their files. The sole hypothesis `hcons` is trace consistency with an oracle, a local model execution fact derivable from evaluation; it is not a restriction on submitted values or queries. All other parameters are arbitrary. The collision witnesses are disjunctions, not assumptions. These are model lemmas, not source refinements, probability bounds, or equalities of recovered words. Entry membership does not determine lookup when two different entries share a digest.

`lean/refine/AspisRRKS96Represent.lean:11`:

```lean
theorem nodes_represent_cut (node : Children → Bytes) (H : Bytes → State)
    (tr : List (Bytes × State)) (frame : Bytes)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (c : Children) (d : State) :
    (c, d) ∈ AspisRR.RoundKS62.nodes node
        (TableLogRepresentative.logOf (tableBefore emptyTable tr frame)) ↔
      (c, d) ∈ AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut tr frame)
```

`lean/refine/AspisRRKS96Leaves.lean:11`:

```lean
theorem leaves_represent_cut (H : Bytes → State) (tr : List (Bytes × State))
    (frame : Bytes) (hcons : ∀ q ∈ tr, q.2 = H q.1)
    (tag : BinMerkle32Path.Byte) (width : Nat)
    (data : BinMerkleLeafRecovery.LeafData) (d : State) :
    (data, d) ∈ BinMerkleRecordedLog.leaves tag width
        (TableLogRepresentative.logOf (tableBefore emptyTable tr frame)) ↔
      (data, d) ∈ BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame)
```

`lean/refine/AspisRRKS96Lookup.lean:11`:

```lean
theorem node_lookup_eq_or_collision (node : Children → Bytes) (H : Bytes → State)
    (tr : List (Bytes × State)) (frame : Bytes)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (d : State) :
    let a := AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
    let b := AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut tr frame)
    BinMerkleTable.lookup a d = BinMerkleTable.lookup b d ∨
      ∃ x y, x ≠ y ∧ (x, d) ∈ b ∧ (y, d) ∈ b
```

`lean/refine/AspisRRKS96LeafLookup.lean:11`:

```lean
theorem leaf_lookup_eq_or_collision (H : Bytes → State)
    (tr : List (Bytes × State)) (frame : Bytes)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (tag : BinMerkle32Path.Byte)
    (width : Nat) (d : State) :
    let a := BinMerkleRecordedLog.leaves tag width
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
    let b := BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame)
    BinMerkleLeafRecovery.lookupLeaf a d = BinMerkleLeafRecovery.lookupLeaf b d ∨
      ∃ x y, x ≠ y ∧ (x, d) ∈ b ∧ (y, d) ∈ b
```

The focused X20 compiles exit 0 with axiom audits and resource receipts in `RR-KS-ROUND96-RECEIPTS.json`; earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at the cut-table representation step: prove the lookup witnesses are covered by the existing collision events, lift lookup agreement through the path walk and leaf recovery, then establish equality at later decoder frames. The single-pass failure-or-collision theorem, campaign theorem and figure remain open. Status: target not yet established.
