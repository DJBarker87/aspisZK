# RR-KS round 71: commitment-frame prediction and cut membership

Proved at model level: for an accepted nodeC run, the three actual commitment frames are read and predict the corresponding parsed root. Each accepted authentication path is in the cut before its actual commitment frame, or the nodeC targeted-hit event occurs. The indexed comparison path, committed-value recovery, terminal authentication composition, failure-or-collision transport, and campaign theorem remain open.

Obligation: this advances the D4 campaign theorem by discharging the frame-read and frame-prediction premises of round 70. It does not establish D4. Acceptance and the first-read budget are the only hypotheses of the composed cut theorem; arbitrary submissions and queries remain allowed. The arbitrary initial state and Q parameter merely select the collision event and query-count budget. The generic frame lemmas use an arbitrary node-address function, decoder, prover and oracle; the prediction lemma additionally assumes acceptance and the parser and query equalities it states. No oracle-behavior or submission restriction is assumed.

Scope: model theorems for nodeC against the node-tag emission recorded at `6e52deafce8`, with binary node input `0x12 || left || 0xFF || right`. That emission is not a pin of record: fixtures and devnet deployment remain owed. The four-child reachability result in `c00a8de6d66` is a lexical check, not a Lean proof. Public-byte lengths measured for transfer and withdrawal are 1520 and 1524. The real program and any bit figure are out of scope. Deployed-verifier refinement is paused, not dropped.

The following are the full statements as written in the Lean files. The helper results establish log inclusion, evaluation view shape, first-cell read inclusion, and frame reconstruction; they are model facts, not source refinement. The prediction theorem establishes the three frame targets. The final theorem derives cut membership or targeted hit for each accepted path, but does not construct a comparison path from the committed cut.

`AspisRR.RoundKS71R33.chain_reads40` — `docs/research/future-version/lean/refine/AspisRRKS71FramesR33.lean:28`

```lean
theorem chain_reads40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (j : Nat) (hj : j < 33) (a : Bytes)
    (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement
      (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 node D P H).1.map Prod.fst
```

`AspisRR.RoundKS71R33.view_run40` — `docs/research/future-version/lean/refine/AspisRRKS71FramesR33.lean:50`

```lean
theorem view_run40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    view (run40 node D P H) = ((run40 node D P H).1,
      (((input P H).statement,(input P H).proof),(run40 node D P H).2.2))
```

`AspisRR.RoundKS71R33.firstCell_mem40` — `docs/research/future-version/lean/refine/AspisRRKS71FramesR33.lean:66`

```lean
theorem firstCell_mem40 (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst
```

`AspisRR.RoundKS71R33.frame_read40` — `docs/research/future-version/lean/refine/AspisRRKS71FramesR33.lean:82`

```lean
theorem frame_read40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 33) :
    Read (run40 node D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 node D P H)) row)
```

`AspisRR.RoundKS71R33.frame_eq40` — `docs/research/future-version/lean/refine/AspisRRKS71FramesR33.lean:56`

```lean
theorem frame_eq40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n ≤ 33) :
    RawCutWordsFromView.frameFromView D (view (run40 node D P H)) n =
      RawCutWordsFromView.frame D H (input P H).statement (input P H).proof n
```

`AspisRR.RoundKS71.node_targets40` — `docs/research/future-version/lean/refine/AspisRRKS71Targets.lean:26`

```lean
theorem node_targets40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (AspisRR.RoundKS71R33.run40 node D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 node D P H k) = some (committedRoot p k.val)
```

`AspisRR.RoundKS71.accepted_cut_or_hit` — `docs/research/future-version/lean/refine/AspisRRKS71Cut.lean:15`

```lean
theorem accepted_cut_or_hit (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        ∃ path : BinMerkle32Path.Path (BinMultiproof.slots 18 (index q k.val pos)),
          AspisRR.RoundKS23.fold path (H (leaf p k.val pos)) H = committedRoot p k.val ∧
          (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ a ∈ (leaf p k.val pos :: AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H),
            Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
              (frames40 separatedNode D P H k)) a)
```

The listed statements are interpreted in the namespaces and opens of their source modules. Validation: the three focused X20 compiles and their complete short receipts are in `RR-KS-ROUND71-RECEIPTS.json`; unchanged dependency objects were reused. All listed axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`. No complete manifest replay was run.

Next: use the cut-membership result to construct the indexed committed comparison path, establish its inputs in the terminal log, and apply round 40 terminal authentication to recover committed values. Then complete word alignment, the terminal and single-pass failure-or-collision transport, and the split-read nodeC campaign theorem with its requested numerical comparisons. The deployed-verifier link remains afterward.

Landing check exits 0.

Status: target not yet established.
