Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

All declarations below are in namespace `AspisRR.Round334`. These are local model statements. The concrete genNK fixture scope is unchanged; sampler-generic statements do not assume the fixed EMPTY input.

`AspisRR334Alignment.lean:22`

```lean
def ReceiptAligned (d : Decision) : Prop
```

`AspisRR334Alignment.lean:30`

```lean
def ParserAligned (d : Decision) : Prop
```

`AspisRR334Alignment.lean:35`

```lean
theorem decision_receiptAligned (node : RoundKS14.Node) :
    ReceiptAligned (RoundKS14.decision node)
```

`AspisRR334Alignment.lean:43`

```lean
theorem decision_parserAligned (node : RoundKS14.Node) :
    ParserAligned (RoundKS14.decision node)
```

`AspisRR334Alignment.lean:49`

```lean
theorem item29_parserAligned : ParserAligned (RoundKS14.decision RoundKS14.separatedNode)
```

`AspisRR334Alignment.lean:52`

```lean
theorem childrenNode_parserAligned (node : Round320.NodeAddress) :
    ParserAligned (RoundKS14.decision (Round322.childrenNode node))
```

`AspisRR334Alignment.lean:58`

```lean
theorem parsed_matching_targets (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (matching : LiteralMatchingData.read (typedRows p q (take33 (reached40 D P H))) = some data) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 D P H k) = some (committedRoot p k.val)
```

`AspisRR334Boundary.lean:25`

```lean
theorem selected_candidate_cut_receipts {s n k : Nat} (node : NodeAddress)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (aligned : ReceiptAligned decision) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample code nc pc D decision C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (d : Fin 8)
    (address : f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) :
    ∃ (c : State) (pay : Nat → Bytes),
      BuildRecorded H f.beforeLog inp.statement c pay (64+d.val) ∧
      f.address = Fixed.challengeInput (buildState H inp.statement c pay (64+d.val)) ∧
      (∀ kind : Fin 3, ∃ (target : Fin 5) (a : Bytes) (answer : State),
        (a,answer) ∈ f.beforeLog ∧ BinRawByteCollisionTargets.pred target a = some (committedRoot p kind.val))
```

`AspisRR334Boundary.lean:84`

```lean
theorem campaign_owner_interval {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    (v ∈ f.beforeCalls ∧ v.history.log.length + v.call.log.length ≤ i) ∨
    (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length) ∨
    i < v.history.log.length
```

`AspisRR334Cached.lean:27`

```lean
theorem cached_producer_tree_route {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))).1)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (event pos : Nat) (l : Leaf) (bound : pos < 22)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D decision C) [] [])[i]? = some f)
    (prestart : i < v.history.log.length)
    (producer : Bytes) (cached : (producer,committedRoot p kind) ∈ f.beforeLog) :
    Semantics.Outside2 item29Node D (submissionObservation pre L V inp true) ∨
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
    (∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ .sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
      firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
      eval H (HitMass.verifier D decision inp') = (V',ok') ∧
      Round227.fcount entAddr l.address
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (.sub L inp true V)) = 0)
```

`AspisRR334Receipts.lean:23`

```lean
theorem recorded_transfer (J H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (x : Public) (root : State) (pay : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded J log x root pay n) :
    buildState J x root pay n = buildState H x root pay n ∧
    buildAddress J x root pay n = buildAddress H x root pay n ∧
    BuildRecorded H log x root pay n
```

`AspisRR334Receipts.lean:51`

```lean
theorem selected_candidate_receipt_join {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (aligned : ReceiptAligned decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    ∃ (c : State) (pay : Nat → Bytes),
      (∀ d : Fin 8,
        BuildRecorded H (submissionObservation pre L V inp true).1 inp.statement c pay (64+d.val) ∧
        actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val =
          Fixed.challengeInput (buildState H inp.statement c pay (64+d.val))) ∧
      (∀ kind : Fin 3, ∃ target : Fin 5,
        BinRawByteCollisionTargets.pred target
          (buildAddress H inp.statement c pay (rootPhase kind.val)) = some (committedRoot p kind.val))
```

`AspisRR334Receipts.lean:128`

```lean
theorem item29_selected_candidate_receipt_join {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision RoundKS14.separatedNode) H C 0
      Round168.Fixed.initial = pre ++ .sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v) :
    ∃ (c : State) (pay : Nat → Bytes),
      (∀ d : Fin 8,
        BuildRecorded H (submissionObservation pre L V inp true).1 inp.statement c pay (64+d.val) ∧
        actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val =
          Fixed.challengeInput (buildState H inp.statement c pay (64+d.val))) ∧
      (∀ kind : Fin 3, ∃ target : Fin 5,
        BinRawByteCollisionTargets.pred target
          (buildAddress H inp.statement c pay (rootPhase kind.val)) = some (committedRoot p kind.val))
```

`AspisRR334Routing.lean:25`

```lean
theorem first_leaf_route {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (classified : Round321.HonestReadsClassified item29Node code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (fresh : Round95.InstancePerCall (pre.flatMap KBlk.vis))
    (v : Invocation SRun) (atCall : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t u : Tree) (l : Leaf)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (width : Round84.SourceLeaf u l)
    (early : firstIdx l.address (submissionObservation pre L V inp true).1 < plenK pre)
    (prestart : firstIdx l.address (submissionObservation pre L V inp true).1 < v.history.log.length) :
    Semantics.OutsideAt2 item29Node (submissionObservation pre L V inp true) v l.instanceId t l.address ∨
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
    (∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ .sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
      firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
      eval H (HitMass.verifier D decision inp') = (V',ok') ∧
      Round227.fcount entAddr l.address
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (.sub L inp true V)) = 0)
```

`AspisRR334Source.lean:26`

```lean
theorem blocksAt_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (pre post : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D d H C j h = pre ++ .call S CL v :: post) :
    v.history.log = h.log ++ pre.flatMap KBlk.log ++ S ∧
    ∃ seed, v.call = (eval H (code seed v.publicInput v.history)).2 ∧
      CL = (eval H (code seed v.publicInput v.history)).1
```

`AspisRR334Source.lean:73`

```lean
theorem campaign_instance_per_call (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat} (C : CampNK n k) (H : Bytes → State) :
    Round95.InstancePerCall (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2
```

`AspisRR334Source.lean:93`

```lean
theorem selected_instance_per_call (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    Round95.InstancePerCall (pre.flatMap KBlk.vis)
```

`AspisRR334Tree.lean:25`

```lean
def treeAddress (node : NodeAddress) : {n : Nat} → TreeBuild n → Bytes
```

`AspisRR334Tree.lean:30`

```lean
theorem tree_recorded (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (included : ∀ av ∈ Round321.sharedLog node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.validAt node x h r id t root i) :
    (treeAddress node b,b.root) ∈ log ∧ H (treeAddress node b) = b.root
```

`AspisRR334Tree.lean:52`

```lean
theorem item29_children_before (iv : State) (Q : Nat) (H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (l r : State) (a b : Bytes) (ra : Read log a) (rb : Read log b)
    (parent : Read log (item29Node l r)) (left : H a = l) (right : H b = r) :
    Before log a (item29Node l r) ∧ Before log b (item29Node l r)
```

`AspisRR334Tree.lean:63`

```lean
theorem item29_leaf_before_root (iv : State) (Q : Nat) (H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ av ∈ Round321.sharedLog item29Node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.validAt item29Node x h r id t root i) (member : (j,l) ∈ b.leaves) :
    l.address = treeAddress item29Node b ∨ Before log l.address (treeAddress item29Node b)
```

`AspisRR334Tree.lean:95`

```lean
theorem cached_tree_prefix (iv : State) (Q : Nat) (H : Bytes → State)
    (log before tail : List (Bytes × State)) (whole : log = before ++ tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ av ∈ Round321.sharedLog item29Node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (valid : b.validAt item29Node x h r id t root 0)
    (producer : Bytes) (cached : (producer,b.root) ∈ before) :
    ∀ j l, (j,l) ∈ b.leaves →
      firstIdx l.address log < before.length ∧ (l.address,l.label) ∈ before
```
