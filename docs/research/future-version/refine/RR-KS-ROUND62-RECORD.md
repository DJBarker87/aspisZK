# RR-KS round 62

Proved: an address-parameterised recorded node table, equality with the existing old-address table, nodeC table presence, and a nodeC cut child-or-collision result coupled to table lookup. These are model infrastructure results. Actual commitment-cut recovery, terminal authentication composition, word alignment, failure-or-collision transport, and campaign_D4 remain open. The deployed-verifier refinement is paused; the real program and any bit figure are out of scope.

Obligation: advances the D4 campaign theorem by preparing the nodeC cut-recovery table and incorporating the child event. It does not establish the campaign theorem or its read-split interface.

The model nodeC layout corresponds to the client emission from extraction 6e52deafce8 of source c88da9f6fbd: 0x12, left, 0xFF, right. The lexical call-graph check is c00a8de6d66; it is not a Lean proof. This emission is not yet a pin of record; fixtures and a devnet deploy remain owed. The post-binding P values are 1520 for transfer and 1524 for withdrawal.

The following are the full theorem statements, in namespace `AspisRR.RoundKS62`, with definitions and open namespaces as in the source files. Each is a model theorem, not a source refinement. The generic injectivity premise belongs to the address function, and is discharged for nodeC by the earlier `node_injective`. The consistency, read and child-value premises in the last statement describe the particular trace and cut used by the lemma; the first-read budget is a query-count bound. No premise restricts the adversary's submissions or queries. The result does not yet establish that an accepted run supplies the actual cut conditions or recover committed values.

`AspisRRKS62Nodes.lean:13`:

```lean
theorem parseNode_sound (node : Children → Bytes) (input : Bytes) (c : Children)
    (h : parseNode node input = some c) : node c = input
```

`AspisRRKS62Nodes.lean:23`:

```lean
theorem parseNode_node (node : Children → Bytes) (inj : Function.Injective node)
    (c : Children) : parseNode node (node c) = some c
```

`AspisRRKS62Nodes.lean:35`:

```lean
theorem mem_nodes {node : Children → Bytes} {log : BinMerkleRecordedLog.Log}
    {c : Children} {d : Digest} :
    (c,d) ∈ nodes node log ↔ ∃ input, (input,d) ∈ log ∧ parseNode node input = some c
```

`AspisRRKS62Nodes.lean:50`:

```lean
theorem node_present (node : Children → Bytes) (inj : Function.Injective node)
    {log : BinMerkleRecordedLog.Log} {c : Children} {d : Digest}
    (h : (node c,d) ∈ log) :
    ∃ cs, BinMerkleTable.lookup (nodes node log) d = some cs
```

`AspisRRKS62Nodes.lean:57`:

```lean
theorem parseNode_old (input : Bytes) :
    parseNode nodeInput input = BinMerkleNodeCodec.parse input
```

`AspisRRKS62Nodes.lean:72`:

```lean
theorem nodes_old (log : BinMerkleRecordedLog.Log) :
    nodes nodeInput log = BinMerkleRecordedLog.nodes log
```

`AspisRRKS62Nodes.lean:77`:

```lean
theorem nodeC_present {log : BinMerkleRecordedLog.Log} {c : Children} {d : Digest}
    (h : (AspisRR.RoundKS23.node c,d) ∈ log) :
    ∃ cs, BinMerkleTable.lookup (nodes AspisRR.RoundKS23.node log) d = some cs
```

`AspisRRKS62Cut.lean:10`:

```lean
theorem nodeC_cut_child_or_collision (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (frame a : Bytes) (l r : State) (j : Fin 2)
    (childRead : Read tr a)
    (nodeRead : Read (BinRawByteCutRecovery.cut tr frame) (AspisRR.RoundKS9.nodeC 0xFF l r))
    (childValue : H a = if j = 0 then l else r) :
    FS.hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
      (Read (BinRawByteCutRecovery.cut tr frame) a ∧
        ∃ cs, BinMerkleTable.lookup
          (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut tr frame))
          (H (AspisRR.RoundKS9.nodeC 0xFF l r)) = some cs)
```

The successful compiles and their exact source hashes, revisions, resource measurements, search paths, and axiom audits are in `RR-KS-ROUND62-RECEIPTS.json`. The existing round 61 object and earlier dependency objects were reused. No full manifest replay was run.

Next: parameterise the recovery induction and its path operations, use the nodeC child collision event to establish chronology, and connect the accepted run's commitment cut and recorded inputs to `terminal_auth`. Then discharge word alignment and the single-pass failure-or-collision transport, followed by campaign_D4 with capMax applied only to adversary reads and total reads confined to collision terms. The campaign figure remains open.

The landing check exits 0.

Status: target not yet established.
