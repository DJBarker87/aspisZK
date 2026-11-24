# RR-KS round 59: generic node-address groundwork

Proved: parameterised path folds and traces agree with the old path operations and with the nodeC operations; a generic recorded-node selector has an exact membership theorem and a canonical decoder for any injective node address. Open: actual commitment cut recovery, the terminal arm and word alignment, the failure-or-collision transport, and the campaign theorem and figure. This is model infrastructure, not a source refinement or a campaign result.

Obligation: advances the D4 campaign theorem by providing the path and recorded-node interfaces required for nodeC cut recovery. No premise restricting adversarial submissions or queries was introduced.

The old recovery uses the old node grammar in its path fold and trace, in `BinMerkleRecordedLog.nodes` through `BinMerkleNodeCodec.parse`, and in `BinRawByteCollisionTargets.child` / `pred_child` when proving that a child read precedes its node. The last use is essential to that proof's chronological argument; the existing predicate parses the old layout. A nodeC-specific child target and its collision bound, and a corresponding generic recovery proof, remain to be built. This observation is not a counterexample to the requested result.

The nodeC model corresponds to the layout in item-29 extraction 6e52deafce8 of source c88da9f6fbd. The lexical call-graph check c00a8de6d66 is not a Lean proof. This extraction is not a pin of record; fixtures and devnet deployment remain owed. The real program and any bit figure are out of scope.

The statements below are universally quantified as written. `inj` in `decode_node` and `node_recorded` is injectivity of the supplied address, required to recover its children; nodeC injectivity is already proved by `AspisRR.RoundKS23.node_injective`. `h` in `decode_sound` is the parser result, and in `node_recorded` is membership of the named input and digest in the log; these are local data facts, not adversary restrictions. Other parameters are arbitrary and have no hypotheses. These facts do not recover a committed value or establish its inclusion in an actual terminal log.

`AspisRRKS59Generic.lean:25`:

```lean
theorem fold_old (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    fold nodeInput hash path current = foldPath hash path current
```

`AspisRRKS59Generic.lean:32`:

```lean
theorem trace_old (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    trace nodeInput hash path current = inputTrace hash path current
```

`AspisRRKS59Generic.lean:39`:

```lean
theorem fold_nodeC (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    fold AspisRR.RoundKS23.node hash path current = AspisRR.RoundKS23.fold path current hash
```

`AspisRRKS59Generic.lean:46`:

```lean
theorem trace_nodeC (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    trace AspisRR.RoundKS23.node hash path current = AspisRR.RoundKS23.trace path current hash
```

`AspisRRKS59Generic.lean:56`:

```lean
theorem nodes_old (log : Log) : nodes BinMerkleNodeCodec.parse log = BinMerkleRecordedLog.nodes log := rfl

theorem mem_nodes {parse : List BinMerkle32Path.Byte → Option Children} {log : Log}
    {children : Children} {digest : Digest} :
    (children, digest) ∈ nodes parse log ↔
      ∃ input, (input, digest) ∈ log ∧ parse input = some children
```

`AspisRRKS59Generic.lean:78`:

```lean
theorem decode_node (node : Node) (inj : Function.Injective node) (children : Children) :
    decode node (node children) = some children
```

`AspisRRKS59Generic.lean:88`:

```lean
theorem decode_sound (node : Node) (input : List BinMerkle32Path.Byte) (children : Children)
    (h : decode node input = some children) : node children = input
```

`AspisRRKS59Generic.lean:99`:

```lean
theorem node_recorded (node : Node) (inj : Function.Injective node)
    (log : Log) (children : Children) (digest : Digest)
    (h : (node children, digest) ∈ log) :
    (children, digest) ∈ nodes (decode node) log
```

The compile receipt and ordered search path are in `RR-KS-ROUND59-RECEIPTS.json` and `RR-KS-ROUND59-LEAN-PATH.txt`. Earlier objects were reused. No campaign theorem, numerical campaign figure, terminal failure-or-collision theorem, or deployed-verifier refinement is claimed. Next: define nodeC child targets and their probability bound, prove recovery at the actual first commitment cut, and then transport the terminal arm and campaign with capMax charged only to adversary reads.

landing check exits 0

Status: target not yet established.
