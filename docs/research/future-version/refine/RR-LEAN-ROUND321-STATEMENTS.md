# Round 321 statements

All declarations are model statements. Proofs are in the indicated sources.

## AspisRR321Classification.lean

`AspisRR321Classification.lean:41`

```lean
theorem frame_old (x : Public) (k : Kind) (a : Bytes) :
    Frame Fixed.nodeAddress x k a ↔ Round84.Frame x k a
```

`AspisRR321Classification.lean:75`

```lean
theorem frame_signature_at (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) {k : Kind} {a : Bytes} (h : Frame node x k a) : frameSignature k a
```

`AspisRR321Classification.lean:92`

```lean
theorem frame_signatures_separate (k j : Kind) (a : Bytes)
    (hk : frameSignature k a) (hj : frameSignature j a) : k = j
```

`AspisRR321Classification.lean:111`

```lean
theorem frame_kind_unique (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) (k j : Kind) (a : Bytes)
    (hk : Frame node x k a) (hj : Frame node x j a) : k = j
```

`AspisRR321Classification.lean:119`

```lean
theorem item29_head (l r : State) : Round84.octet (item29Node l r) 0 = 18
```

`AspisRR321Classification.lean:146`

```lean
theorem readOfKind_old (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) :
    ReadOfKind Fixed.nodeAddress x h call log i a v k ↔
      Round89.ReadOfKind x h call log i a v k
```

`AspisRR321Classification.lean:153`

```lean
theorem honestReadsClassified_old {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) :
    HonestReadsClassified Fixed.nodeAddress code ↔ Round89.HonestReadsClassified code
```

`AspisRR321Classification.lean:159`

```lean
theorem read_kind_unique (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k j : Kind)
    (hk : ReadOfKind node x h call log i a v k)
    (hj : ReadOfKind node x h call log i a v j) : k = j
```

## AspisRR321Classified.lean

`AspisRR321Classified.lean:19`

```lean
theorem frame_transcript (node : NodeAddress) (x : Public) (k : Kind) (a : Bytes)
    (kind : Round87.TranscriptKind k) (fr : Round84.Frame x k a) : Frame node x k a
```

`AspisRR321Classified.lean:29`

```lean
theorem producing_source (node : NodeAddress) (x : Public) (pub : SourcePublic x)
    (root s : State) (n : Nat) (bound : n ≤ 71) :
    ∃ k, Round87.TranscriptKind k ∧ Frame node x k (Round77.producingInput x root Round87.payload n s)
```

`AspisRR321Classified.lean:35`

```lean
theorem own_transcript_read (node : NodeAddress) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (kind : Round87.TranscriptKind k) (frame : Frame node x k a)
    (own : OwnTranscript x call log i a v) : ReadOfKindCore node x h call log i a v k
```

`AspisRR321Classified.lean:41`

```lean
theorem indexed_leaf_mem (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)) ∈ (indexedLog node σ) base K n 0
```

`AspisRR321Classified.lean:47`

```lean
theorem indexed_second_mem (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 1,K ((indexedAddress σ) base 1)) ∈ (indexedLog node σ) base K (n+1) 0
```

`AspisRR321Classified.lean:53`

```lean
theorem joint_marker (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    ((jointRun node σ) base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0))
```

`AspisRR321Classified.lean:59`

```lean
theorem joint_chain_read (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71)[i]? = some (a,v)) :
    ∃ k, ReadOfKind node x h (Round320.replay node x h ((jointRun node σ) base n K x))
      ((jointLog node σ) base n K x) (cellCount n+i) a v k
```

`AspisRR321Classified.lean:81`

```lean
theorem joint_log_classified (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : ((jointLog node σ) base n (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind node x h (Round320.replay node x h ((jointRun node σ) base n (complete h.table H) x))
      ((jointLog node σ) base n (complete h.table H) x) i a v k
```

`AspisRR321Classified.lean:137`

```lean
theorem joint_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    HonestReadsClassified node (jointCode node σ base n)
```

`AspisRR321Classified.lean:152`

```lean
theorem read_published (node : NodeAddress) (σ : Leaf → Nat → State)
    (n : Nat) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) :
    ReadOfKind node x h (Round163Core.publish σ n x call) log i a v k ↔
      ReadOfKind node x h call log i a v k
```

`AspisRR321Classified.lean:159`

```lean
theorem published_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) :
    HonestReadsClassified node (publishedCode node σ base)
```

`AspisRR321Classified.lean:175`

```lean
theorem item29_call_reads_classified (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (eval (complete h.table H) (callCodeN item29Node tape seed x h)).1[i]? = some (a,v)) :
    ∃! k, ReadOfKind item29Node x h
      (eval (complete h.table H) (callCodeN item29Node tape seed x h)).2
      (eval (complete h.table H) (callCodeN item29Node tape seed x h)).1 i a v k
```

## AspisRR321Honest.lean

`AspisRR321Honest.lean:20`

```lean
theorem extended_received (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (j : Nat) (bound : j ≤ r.events.length) (a : Bytes) (v : State) :
    receivedAt node x h (extend r tail) j a v = receivedAt node x h r j a v
```

`AspisRR321Honest.lean:26`

```lean
theorem extended_valid (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.validAt node x h r id t root i) :
    b.validAt node x h (extend r tail) id t root i
```

`AspisRR321Honest.lean:45`

```lean
theorem extended_wellformed (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (good : WellFormedTree node x h r) : WellFormedTree node x h (extend r tail)
```

`AspisRR321Honest.lean:69`

```lean
theorem joint_wellformed (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree node x h (jointRun node σ base n (complete h.table H) x)
```

`AspisRR321Honest.lean:77`

```lean
theorem transcript_frameable (node : NodeAddress) (x : Public) (a : Bytes) (k : Kind)
    (kind : Round87.TranscriptKind k) (fr : Frame x k a) : ∃ f : OwnFrame, Round320.frameAddress node x f = a
```

`AspisRR321Honest.lean:88`

```lean
theorem query_events_reads (node : NodeAddress) (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State))
    (frameable : ∀ av ∈ log, ∃ f : OwnFrame, Round320.frameAddress node x f = av.1) :
    allReads node x (log.map (Round320.queryEvent node x)) = log
```

`AspisRR321Honest.lean:99`

```lean
theorem joint_raw_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads node x ((jointRun node σ) base n K x).erase.events = (jointLog node σ) base n K x
```

`AspisRR321Honest.lean:126`

```lean
theorem joint_replay_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) ((jointCode node σ) base n () x h)).2.log =
      (eval (complete h.table H) ((jointCode node σ) base n () x h)).1
```

`AspisRR321Honest.lean:144`

```lean
theorem honest_observer_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State) :
    (source node x h (eval (complete h.table H) (jointCode node σ base n () x h)).2).answers =
      (eval (complete h.table H) (jointCode node σ base n () x h)).1
```

`AspisRR321Honest.lean:153`

```lean
theorem item29_honest_observer_log (σ : Leaf → Nat → State) (base : Leaf)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State) :
    (source item29Node x h (eval (complete h.table H)
      (jointCode item29Node σ base 18 () x h)).2).answers =
      (eval (complete h.table H) (jointCode item29Node σ base 18 () x h)).1
```

## AspisRR321Observers.lean

`AspisRR321Observers.lean:18`

```lean
theorem execute_eq_raw (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    Round320.execute node x h r = rawExecute node x h r
```

`AspisRR321Observers.lean:23`

```lean
theorem rawExecute_old (x : Public) (h : History) (r : SRun) :
    rawExecute Fixed.nodeAddress x h r = PVSim.Round23.execute x h r.erase
```

`AspisRR321Observers.lean:109`

```lean
theorem observers_at (node : NodeAddress) (x : Public) (h : History) (r : JointCall SRun) :
    (source node x h r).draws = drawn node x h r ∧
    sourceFootprint node x (source node x h r) = scope node x h r ∧
    (source node x h r).completion = trace node x h r ∧
    (source node x h r).opened = opened x h r ∧
    (source node x h r).poleReads = pole node x h r ∧
    (source node x h r).commitReads = commit node x h r ∧
    (source node x h r).publication = publication x h r ∧
    (source node x h r).paths = path node x h r
```

`AspisRR321Observers.lean:120`

```lean
theorem source_replay_log (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    (source node x h (Round320.replay node x h r)).answers =
      (Round320.replay node x h r).log
```

`AspisRR321Observers.lean:125`

```lean
theorem receivedRoots_old (x : Public) (s : Acc) (es : List Event) :
    receivedRoots Fixed.nodeAddress x s es = PVSim.Round23.receivedRoots x s es
```

`AspisRR321Observers.lean:133`

```lean
theorem marked_old (x : Public) (choose : Bool → Bool → Bool) (off : Nat) (es : List Event) :
    marked Fixed.nodeAddress x choose off es = PVSim.Round23.marked x choose off es
```

`AspisRR321Observers.lean:140`

```lean
theorem annotations_old (x : Public) (off : Nat) (es : List Event) :
    annotations Fixed.nodeAddress x off es = PVSim.Round23.annotations x off es
```

`AspisRR321Observers.lean:147`

```lean
theorem sites_old (x : Public) (off : Nat) (es : List Event) :
    sites Fixed.nodeAddress x off es = PVSim.Round23.sites x off es
```

`AspisRR321Observers.lean:154`

```lean
theorem drawData_old (x : Public) (h : History) (r : SRun) :
    drawData Fixed.nodeAddress x h r = PVSim.Round23.drawData x h r.erase
```

`AspisRR321Observers.lean:158`

```lean
theorem source_old : source Fixed.nodeAddress = Round47.source
```

`AspisRR321Observers.lean:164`

```lean
theorem drawn_old : drawn Fixed.nodeAddress = Round47.drawn
```

`AspisRR321Observers.lean:168`

```lean
theorem scope_old : scope Fixed.nodeAddress = Round47.scope
```

`AspisRR321Observers.lean:172`

```lean
theorem trace_old : trace Fixed.nodeAddress = Round47.trace
```

`AspisRR321Observers.lean:176`

```lean
theorem opened_old : opened = Round47.opened
```

`AspisRR321Observers.lean:180`

```lean
theorem pole_old : pole Fixed.nodeAddress = Round47.pole
```

`AspisRR321Observers.lean:184`

```lean
theorem commit_old : commit Fixed.nodeAddress = Round47.commit
```

`AspisRR321Observers.lean:188`

```lean
theorem publication_old : publication = Round47.publication
```

`AspisRR321Observers.lean:192`

```lean
theorem path_old : path Fixed.nodeAddress = Round47.path
```

`AspisRR321Observers.lean:196`

```lean
theorem own_old (T : VisitTrace.Trace SRun (Outcome × Bool)) :
    own Fixed.nodeAddress T = Round47.own T
```

`AspisRR321Observers.lean:200`

```lean
theorem simulator_old (runs : Public → History → Law SRun) :
    simulator Fixed.nodeAddress runs = Round47.simulator runs
```

## AspisRR321ReadFacts.lean

`AspisRR321ReadFacts.lean:19`

```lean
theorem covered_node_event (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (q : NodeReceipt)
    (valid : b.validAt node x h r id t root i) (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ ∃ le re v p c o,
      r.eventAt q.event = some (.buildNode q.instanceId q.tree q.level q.index le re
        q.left q.right v p c o)
```

`AspisRR321ReadFacts.lean:38`

```lean
theorem indexed_first (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (0,(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) root) ∈
      ((indexedBuild node σ) base K root n 0 0).leaves
```

`AspisRR321ReadFacts.lean:45`

```lean
theorem indexed_second (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (1,(indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) root) ∈
      ((indexedBuild node σ) base K root (n+1) 0 0).leaves
```

`AspisRR321ReadFacts.lean:52`

```lean
theorem indexed_log_receipts (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ (indexedLog node σ) base K n i) :
    (∃ j l, (j,l) ∈ ((indexedBuild node σ) base K root n i off).leaves ∧
      SourceLeaf .C1 l ∧ a = l.address ∧ v = l.label) ∨
      ∃ q : NodeReceipt, q ∈ ((indexedBuild node σ) base K root n i off).nodes 0 base.instanceId .C1 i ∧
        a = nodeAddress node q ∧ v = K a
```

`AspisRR321ReadFacts.lean:83`

```lean
theorem indexed_no_challenge (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ (indexedLog node σ) base K n 0
```

`AspisRR321ReadFacts.lean:99`

```lean
theorem joint_heights (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
    SourceHeights ((jointRun node σ) base n K x)
```

`AspisRR321ReadFacts.lean:109`

```lean
theorem joint_tree_read (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ (indexedLog node σ) base (complete h.table H) n 0) :
    ∃ k, ReadOfKind node x h (Round320.replay node x h ((jointRun node σ) base n (complete h.table H) x))
      ((jointLog node σ) base n (complete h.table H) x) i a v k
```

## AspisRR321Receipts.lean

`AspisRR321Receipts.lean:42`

```lean
theorem receivedAt_old (x : Public) (h : History) (r : SRun) (j : Nat) (a : Bytes) (v : State) :
    receivedAt Fixed.nodeAddress x h r j a v = Round50.receivedAt x h r j a v
```

`AspisRR321Receipts.lean:48`

```lean
theorem sharedLog_old (x : Public) (h : History) (r : SRun) :
    sharedLog Fixed.nodeAddress x h r = Round49.sharedLog x h r
```

`AspisRR321Receipts.lean:52`

```lean
theorem nodeAddress_old (x : Public) (q : NodeReceipt) :
    nodeAddress Fixed.nodeAddress q = q.address x
```

`AspisRR321Receipts.lean:55`

```lean
theorem treeValid_old (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    treeValid Fixed.nodeAddress x h r id t root i b = b.valid x h r id t root i
```

`AspisRR321Receipts.lean:62`

```lean
theorem covered_leaf_receipt (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : treeValid node x h r id t root i b) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label
```

`AspisRR321Receipts.lean:83`

```lean
theorem step_log_extends (node : NodeAddress) (x : Public) (e : Event) (s : Acc) :
    ∃ more, (Round320.eventStep node x s e).log = s.log ++ more
```

`AspisRR321Receipts.lean:94`

```lean
theorem events_log_extends (node : NodeAddress) (x : Public) (es : List Event) (s : Acc) :
    ∃ more, (es.foldl (Round320.eventStep node x) s).log = s.log ++ more
```

`AspisRR321Receipts.lean:104`

```lean
theorem query_logged (node : NodeAddress) (x : Public) (h : History) (es before after : List Event)
    (f : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes)
    (split : es = before ++ .query f v p c o :: after) :
    (Round320.frameAddress node x f,((before.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩).table
      (Round320.frameAddress node x f)).getD v) ∈
      (es.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩).log
```

`AspisRR321Receipts.lean:117`

```lean
theorem commit_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (l.address,receivedAt node x h r j l.address v) ∈ sharedLog node x h r
```

`AspisRR321Receipts.lean:131`

```lean
theorem node_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (j : Nat) (id : CommitmentId) (t : Tree) (n i le re : Nat)
    (a b v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.buildNode id t n i le re a b v p c o)) :
    (node a b,receivedAt node x h r j (node a b) v) ∈
      sharedLog node x h r
```

`AspisRR321Receipts.lean:146`

```lean
theorem received_query (node : NodeAddress) (x : AspisRR.Public) (s : Acc) (es : List Event)
    (root : State) (member : root ∈ receivedRoots node x s es) :
    ∃ pre frame answer pole commit origin post,
      es = pre ++ .query frame answer pole commit origin :: post ∧
      root = ((pre.foldl (Round320.eventStep node x) s).table (Round320.frameAddress node x frame)).getD answer
```

`AspisRR321Receipts.lean:170`

```lean
theorem accepted_reuse_query (node : NodeAddress)
    (T : VisitTrace.Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (accepted : RootSplit.ReusedAccept (own node T) (eval H (VisitTrace.erase T)) coins) :
    ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ tree < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
        ∃ pre frame answer pole commit origin post,
          v.call.privateRun.erase.events = pre ++ .query frame answer pole commit origin :: post ∧
          AspisR1.OraclePortBatchDraft.committedRoot p tree =
            ((pre.foldl (Round320.eventStep node v.publicInput) ⟨v.history.table,[],[],[],false⟩).table
              (Round320.frameAddress node v.publicInput frame)).getD answer
```

`AspisRR321Receipts.lean:193`

```lean
theorem node_receipt_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (q : NodeReceipt) (le re : Nat) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt q.event = some
      (.buildNode q.instanceId q.tree q.level q.index le re q.left q.right v p c o)) :
    (nodeAddress node q, receivedAt node x h r q.event (nodeAddress node q) v) ∈
      sharedLog node x h r
```

## AspisRR321ReplayFacts.lean

`AspisRR321ReplayFacts.lean:19`

```lean
theorem step_table_reads (node : NodeAddress) (x : Public) (s : Acc) (e : Event) :
    (Round320.eventStep node x s e).table =
      ((Round320.eventReads node x e).foldl readOne s).table
```

`AspisRR321ReplayFacts.lean:32`

```lean
theorem step_log_reads (node : NodeAddress) (x : Public) (s : Acc) (e : Event) :
    (Round320.eventStep node x s e).log = ((Round320.eventReads node x e).foldl readOne s).log
```

`AspisRR321ReplayFacts.lean:42`

```lean
theorem events_exact (node : NodeAddress) (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads node x es, q.2 = K q.1) :
    TableAgrees K (es.foldl (Round320.eventStep node x) s).table ∧
    (es.foldl (Round320.eventStep node x) s).log = s.log ++ allReads node x es
```

`AspisRR321ReplayFacts.lean:61`

```lean
theorem allReads_old (x : Public) (es : List Event) :
    allReads Fixed.nodeAddress x es = PVSim.Round23.allReads x es
```

## AspisRR321Seeds.lean

`AspisRR321Seeds.lean:18`

```lean
theorem seed_collision_bound (n : Nat) :
    mean (fun t : Fin n → State => if Function.Injective t then (0:ℚ) else 1) ≤
      seedCollision n
```

`AspisRR321Seeds.lean:23`

```lean
theorem average_of_injective {n : Nat} (f : (Fin n → State) → ℚ) (b : ℚ)
    (hb : 0 ≤ b) (cap : ∀ t, f t ≤ 1)
    (good : ∀ t, Function.Injective t → f t ≤ b) :
    mean f ≤ b + seedCollision n
```

`AspisRR321Seeds.lean:53`

```lean
theorem campaign_bound_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H) :
    averagedCampaignWin C D fallback ≤ campaignBound Q_H k n + seedCollision n
```

`AspisRR321Seeds.lean:66`

```lean
theorem campaign_work_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H) :
    averagedCampaignWin C D fallback ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 + seedCollision n
```

`AspisRR321Seeds.lean:77`

```lean
theorem seed_units_one : seedCollision 1 * (2:ℚ)^100 = 0
```

`AspisRR321Seeds.lean:80`

```lean
theorem seed_units_large : seedCollision (2^20) * (2:ℚ)^100 =
    (549755289600:ℚ)/(2:ℚ)^156
```

## AspisRR321TreeValid.lean

`AspisRR321TreeValid.lean:43`

```lean
theorem wellFormedTree_old (x : Public) (h : History) (r : SRun) :
    WellFormedTree Fixed.nodeAddress x h r = Round50.WellFormedTree x h r
```

`AspisRR321TreeValid.lean:47`

```lean
theorem indexed_raw_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads node x (((indexedEvents node σ) base K root n i off).flatMap SEvent.erase) = (indexedLog node σ) base K n i
```

`AspisRR321TreeValid.lean:58`

```lean
theorem raw_received (node : NodeAddress) (σ : Leaf → Nat → State) (K : Bytes → State) (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads node x r.erase.events, av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt node x h r j a (K a) = K a
```

`AspisRR321TreeValid.lean:75`

```lean
theorem slice_event (node : NodeAddress) (σ : Leaf → Nat → State) (r : SRun) (before after : List SEvent) (e : SEvent)
    (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e
```

`AspisRR321TreeValid.lean:79`

```lean
theorem indexed_valid (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads node x r.erase.events, av.2 = K av.1)
    (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
    (eq : r.events = before ++ (indexedEvents node σ) base K root n i off ++ after) :
    ((indexedBuild node σ) base K root n i off).validAt node x h r base.instanceId .C1 root i
```

`AspisRR321TreeValid.lean:150`

```lean
theorem indexed_lookup (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent)
    (hit : ((indexedEvents node σ) base K root n i off)[j]? = some e) :
    (IndexedReceipt node σ) base K root n i off j e
```

`AspisRR321TreeValid.lean:201`

```lean
theorem indexed_marker (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedRun node σ) base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0))
```

`AspisRR321TreeValid.lean:207`

```lean
theorem indexed_run_lookup (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : ((indexedRun node σ) base K n).eventAt j = some e) :
    (IndexedReceipt node σ) base K ((indexedValue node σ) base K n 0) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0)
```

`AspisRR321TreeValid.lean:222`

```lean
theorem indexed_run_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads node x ((indexedRun node σ) base K n).erase.events = (indexedLog node σ) base K n 0
```

`AspisRR321TreeValid.lean:228`

```lean
theorem indexed_run_wellformed (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree node x h ((indexedRun node σ) base K n)
```

`AspisRR321TreeValid.lean:274`

```lean
theorem item29_indexed_valid (σ : Leaf → Nat → State) (base : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (h : History) :
    WellFormedTree item29Node x h (indexedRun item29Node σ base (complete h.table H) n)
```

## AspisRR321Visits.lean

`AspisRR321Visits.lean:25`

```lean
theorem codeVisits_lift {Seed Tape O R : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : CodeVisits H code (k (eval H P).2)) : CodeVisits H code (seq (lift origin P) k)
```

`AspisRR321Visits.lean:33`

```lean
theorem codeVisits_invoke {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (seed : Seed)
    (x : Public) (h : History) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, CodeVisits H code (k reply hh)) :
    CodeVisits H code (invoke (code seed) x h k)
```

`AspisRR321Visits.lean:43`

```lean
theorem codeVisits_subRun {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ i hh qq, CodeVisits H code (k (i,hh,qq))) :
    CodeVisits H code (seq (subRun P h q) k)
```

`AspisRR321Visits.lean:53`

```lean
theorem gameNK_codeVisits {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) :
    CodeVisits H code (gameNKAt sample code nc pc D d C j xs hs q h acc)
```

`AspisRR321Visits.lean:74`

```lean
theorem codeVisits_member {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (good : CodeVisits H code P) (v : Invocation Tape)
    (hv : v ∈ (run H P).2.2.2) : ∃ seed, v.call = (eval H (code seed v.publicInput v.history)).2
```

`AspisRR321Visits.lean:86`

```lean
theorem gameNK_vagree {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    VAgree H (gameNKAt sample code nc pc D d C j xs hs q h acc)
```

`AspisRR321Visits.lean:112`

```lean
theorem genNK_visit_agree (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    TableAgrees H v.history.table
```

`AspisRR321Visits.lean:121`

```lean
theorem genNK_visit_code (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    ∃ seed : Fin 1, v.call = (eval H (callCodeN node tape seed v.publicInput v.history)).2
```

`AspisRR321Visits.lean:128`

```lean
theorem call_log_eq (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (agree : TableAgrees H h.table) :
    (eval H (callCodeN node tape seed x h)).2.log =
      (eval H (callCodeN node tape seed x h)).1
```

`AspisRR321Visits.lean:140`

```lean
theorem genNK_visit_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind node v.publicInput v.history v.call v.call.log i a w kind
```

`AspisRR321Visits.lean:156`

```lean
theorem item29_genNK_visit_reads_classified {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind item29Node v.publicInput v.history v.call v.call.log i a w kind
```
