# RR-KS round 99: first-occurrence cut ordering

Proved: first-index order gives cut containment and transports successful recovery to the parameterised decoder table, or the existing combined collision event occurs. A repeated-address example shows that chronological occurrence order alone does not imply that first-index order. Open: establish the order or an appropriate collision alternative at the actual decoder frames, selected-word alignment, the charged-hit implication, single-pass transport, the ASK/honest read split, and campaign theorem. This model work advances the D4 campaign theorem obligation; it does not establish it.

Item 1 and the terminal arm of item 2 were established in rounds 77–80 and 86 and are reused. Results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

All statements are model lemmas, not source refinements. The `order` and `read` hypotheses are structural facts required at the call site, not established there or restrictions on adversary submissions or queries. `consistent` is oracle evaluation consistency, `budget` is a permitted first-read budget, and `found` is a successful early recovery to transport. The `distinct` hypothesis in the example makes its two symbolic addresses distinct. Other parameters are arbitrary. The example refutes inference from occurrence order alone; it does not establish a counterexample to the actual decoder execution. No collision-freeness is assumed.

Full statements follow in the namespaces opened by their files.

`lean/refine/AspisRRKS99CutOrder.lean:12`:

```lean
theorem cut_nested_of_first_index (tr : List (Bytes × State)) (early late : Bytes)
    (order : firstIdx early tr ≤ firstIdx late tr) :
    ∀ e ∈ BinRawByteCutRecovery.cut tr early, e ∈ BinRawByteCutRecovery.cut tr late
```

`lean/refine/AspisRRKS99CutOrder.lean:21`:

```lean
theorem cut_nested_of_read (tr : List (Bytes × State)) (early late : Bytes)
    (read : Read (BinRawByteCutRecovery.cut tr late) early) :
    ∀ e ∈ BinRawByteCutRecovery.cut tr early, e ∈ BinRawByteCutRecovery.cut tr late
```

`lean/refine/AspisRRKS99CutOrder.lean:28`:

```lean
theorem repeated_later_frame (early late : Bytes) (v : State) (distinct : late ≠ early) :
    (early, v) ∈ [(late,v), (early,v), (late,v)] ∧
    (late,v) ∈ BinRawByteCutRecovery.cut [(late,v), (early,v), (late,v)] early ∧
    (late,v) ∉ BinRawByteCutRecovery.cut [(late,v), (early,v), (late,v)] late
```

`lean/refine/AspisRRKS99Decoder.lean:13`:

```lean
theorem decoder_recovery_of_first_order {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (commitment decoder : Bytes)
    (order : firstIdx commitment v.1 ≤ firstIdx decoder v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 commitment))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 commitment)) slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 decoder)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v
```

The focused X20 compiles exit 0 with axiom audits and resource receipts in `RR-KS-ROUND99-RECEIPTS.json`; earlier compiled dependencies are reused. Landing check exits 0.

Stopped in item 2 at first-occurrence ordering for the actual decoder frame. The successful alignment and charged-hit implication have not been established. The separate-mass single-pass theorem, campaign theorem and figure remain open. Status: target not yet established.
