# Round 87 — exact declarations and hypotheses

All declarations are authored model theorems, not emitted-code refinement or whole-client conformance. Proofs and definitions are in the linked source files; the complete declaration headers below expose all hypotheses. Helper hypotheses are local mathematical invariants discharged at the joint theorem. Only `SourcePublic x` is required at `joint_real_build`; it is a byte-shape restriction, necessitated by the classifier initial constructor. The universal `joint_satisfier` has no hypotheses beyond the data parameter `base`.

## `start_classification_requires_public` — `AspisRR87JointSatisfier.lean:16`

```lean
theorem start_classification_requires_public (x : Public) (root v : State)
    (h : History) (call : JointCall SRun) (log : List (Bytes × State)) (i : Nat)
    (classified : ∃ k, ReadOfKind x h call log i
      (Fixed.semanticStartAddress x root) v k) : SourcePublic x
```

## `own_transcript_read` — `AspisRR87JointSatisfier.lean:31`

```lean
theorem own_transcript_read (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (kind : TranscriptKind k) (frame : Frame x k a)
    (own : OwnTranscript x call log i a v) : ReadOfKind x h call log i a v k
```

## `run_saved_left` — `AspisRR87JointSatisfier.lean:37`

```lean
theorem run_saved_left (base : Leaf) (K : Bytes → State) (x : Public) :
    Round49.Saved (callRun base K x) .C1 (left base (K (leafA base)) (rootValue base K))
```

## `run_saved_right` — `AspisRR87JointSatisfier.lean:42`

```lean
theorem run_saved_right (base : Leaf) (K : Bytes → State) (x : Public) :
    Round49.Saved (callRun base K x) .C1 (right base (K (leafB base)) (rootValue base K))
```

## `run_node_received` — `AspisRR87JointSatisfier.lean:47`

```lean
theorem run_node_received (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let K := complete h.table H
    receivedAt x h (callRun base K x) 2
      (Fixed.nodeAddress (K (leafA base)) (K (leafB base))) (rootValue base K) = rootValue base K
```

## `tree_read_classified` — `AspisRR87JointSatisfier.lean:68`

```lean
theorem tree_read_classified (base : Leaf) (x : Public) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ prefixLog base (complete h.table H)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base (complete h.table H) x))
      (fullLog base (complete h.table H) x) i a v k
```

## `chain_read_classified` — `AspisRR87JointSatisfier.lean:86`

```lean
theorem chain_read_classified (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (K : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (chainLog base K x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base K x)) (fullLog base K x) (3+i) a v k
```

## `log_classified` — `AspisRR87JointSatisfier.lean:105`

```lean
theorem log_classified (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (fullLog base (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base (complete h.table H) x))
      (fullLog base (complete h.table H) x) i a v k
```

## `chained_extend` — `AspisRR87JointSatisfier.lean:146`

```lean
theorem chained_extend (x : Public) (before middle after : List (Bytes × State))
    (good : Round77.LogTranscriptChained x middle)
    (pre : ∀ s v, (Fixed.challengeInput s,v) ∉ before)
    (post : ∀ s v, (Fixed.challengeInput s,v) ∉ after) :
    Round77.LogTranscriptChained x (before ++ middle ++ after)
```

## `prefix_no_challenge` — `AspisRR87JointSatisfier.lean:165`

```lean
theorem prefix_no_challenge (base : Leaf) (K : Bytes → State) (s v : State) :
    (Fixed.challengeInput s,v) ∉ prefixLog base K
```

## `log_chained` — `AspisRR87JointSatisfier.lean:176`

```lean
theorem log_chained (base : Leaf) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x (fullLog base K x)
```

## `joint_satisfier` — `AspisRR87JointSatisfier.lean:201`

```lean
theorem joint_satisfier (base : Leaf) : HonestRunsClassified' (code base)
```

## `joint_nonempty` — `AspisRR87JointSatisfier.lean:231`

```lean
theorem joint_nonempty (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) (code base () x h)).1.length = 78 ∧
    (eval (complete h.table H) (code base () x h)).2.privateRun.eventAt 3 =
      some (.treeBuilt base.instanceId .C1 1 2 (rootValue base (complete h.table H)))
```

## `real_length` — `AspisRR87JointWitness.lean:18`

```lean
theorem real_length (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (realProgram base x h)).1.length = 78
```

## `real_budget` — `AspisRR87JointWitness.lean:24`

```lean
theorem real_budget (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    FS.firstReads FS.emptyTable (eval H (realProgram base x h)).1 ≤ 78
```

## `exists_off_coll` — `AspisRR87JointWitness.lean:31`

```lean
theorem exists_off_coll (base : Leaf) (x : Public) (h : History) (iv : State) :
    ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv 78 (eval H (realProgram base x h))
```

## `off_coll_leaf_root_unequal` — `AspisRR87JointWitness.lean:48`

```lean
theorem off_coll_leaf_root_unequal (base : Leaf) (x : Public) (h : History)
    (iv : State) (H : Bytes → State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv 78 (eval H (realProgram base x h))) :
    H (leafA base) ≠ rootValue base H
```

## `joint_real_build` — `AspisRR87JointWitness.lean:70`

```lean
theorem joint_real_build (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    HonestRunsClassified' (code base) ∧
    ∃ H : Bytes → State,
      let v := eval H (code base () x Provenance.empty.history)
      let l := left base (H (leafA base)) (rootValue base H)
      let m := right base (H (leafB base)) (rootValue base H)
      v.2.log = v.1 ∧ v.1.length = 78 ∧
      SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
      l.label ≠ l.root ∧
      Round49.Saved v.2.privateRun .C1 l ∧ Round49.Saved v.2.privateRun .C1 m ∧
      v.2.privateRun.eventAt 3 = some (.treeBuilt base.instanceId .C1 1 2 l.root) ∧
      .ordinary (.opening l) ∈ v.2.privateRun.events ∧
      .ordinary (.opening m) ∈ v.2.privateRun.events ∧
      ¬ BinCombinedMerkleCollision.Coll iv 78 v
```

## `capture_eval` — `AspisRR87RealCall.lean:20`

```lean
theorem capture_eval {O : Type} (K : Bytes → State) (P : Program Bytes State O) :
    eval K (capture P) = ((eval K P).1,eval K P)
```

## `frameable` — `AspisRR87RealCall.lean:26`

```lean
theorem frameable (x : Public) (a : Bytes) (k : Kind)
    (kind : TranscriptKind k) (fr : Frame x k a) : ∃ f : OwnFrame, frameAddress x f = a
```

## `frameFor_address` — `AspisRR87RealCall.lean:39`

```lean
theorem frameFor_address (x : Public) (a : Bytes)
    (existsFrame : ∃ f : OwnFrame, frameAddress x f = a) :
    frameAddress x (frameFor x a) = a
```

## `left_source` — `AspisRR87RealCall.lean:54`

```lean
theorem left_source (base : Leaf) (a root : State) : SourceLeaf .C1 (left base a root)
```

## `right_source` — `AspisRR87RealCall.lean:57`

```lean
theorem right_source (base : Leaf) (b root : State) : SourceLeaf .C1 (right base b root)
```

## `leaf_different` — `AspisRR87RealCall.lean:60`

```lean
theorem leaf_different (base : Leaf) (a b root : State) :
    (right base b root).address ≠ (left base a root).address
```

## `real_eval` — `AspisRR87RealCall.lean:118`

```lean
theorem real_eval (base : Leaf) (K : Bytes → State) (x : Public) (h : History) :
    eval K (realProgram base x h) = (fullLog base K x,Round47.replay x h (callRun base K x))
```

## `run_wellformed` — `AspisRR87RealCall.lean:124`

```lean
theorem run_wellformed (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree x h (callRun base (complete h.table H) x)
```

## `run_structured` — `AspisRR87RealCall.lean:138`

```lean
theorem run_structured (base : Leaf) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured (callRun base K x)
```

## `run_marker` — `AspisRR87RealCall.lean:143`

```lean
theorem run_marker (base : Leaf) (K : Bytes → State) (x : Public) :
    (callRun base K x).eventAt 3 =
      some (.treeBuilt base.instanceId .C1 1 2 (rootValue base K))
```

## `readOne_agrees` — `AspisRR87ReplayGuard.lean:15`

```lean
theorem readOne_agrees (K : Bytes → State) (s : Acc) (a : Bytes)
    (agree : TableAgrees K s.table) :
    TableAgrees K (readOne s (a,K a)).table ∧
    (readOne s (a,K a)).log = s.log ++ [(a,K a)]
```

## `reads_exact` — `AspisRR87ReplayGuard.lean:35`

```lean
theorem reads_exact (K : Bytes → State) (s : Acc) (rs : List (Bytes × State))
    (agree : TableAgrees K s.table) (consistent : ∀ q ∈ rs, q.2 = K q.1) :
    TableAgrees K (rs.foldl readOne s).table ∧
    (rs.foldl readOne s).log = s.log ++ rs
```

## `step_log_reads` — `AspisRR87ReplayGuard.lean:49`

```lean
theorem step_log_reads (x : Public) (s : Acc) (e : Event) :
    (PVSim.Round23.step x s e).log = ((eventReads x e).foldl readOne s).log
```

## `events_exact` — `AspisRR87ReplayGuard.lean:58`

```lean
theorem events_exact (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads x es, q.2 = K q.1) :
    TableAgrees K (es.foldl (PVSim.Round23.step x) s).table ∧
    (es.foldl (PVSim.Round23.step x) s).log = s.log ++ allReads x es
```

## `chain_frameable` — `AspisRR87ReplayGuard.lean:76`

```lean
theorem chain_frameable (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x)
    (a : Bytes) (v : State) (mem : (a,v) ∈ chainLog base K x) :
    ∃ f : OwnFrame, frameAddress x f = a
```

## `chain_event_reads` — `AspisRR87ReplayGuard.lean:87`

```lean
theorem chain_event_reads (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x ((chainLog base K x).map (queryEvent x)) = chainLog base K x
```

## `ordinary_erasure` — `AspisRR87ReplayGuard.lean:103`

```lean
theorem ordinary_erasure (es : List Event) :
    (es.map SEvent.ordinary).flatMap SEvent.erase = es
```

## `run_raw_log` — `AspisRR87ReplayGuard.lean:109`

```lean
theorem run_raw_log (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x (callRun base K x).erase.events = fullLog base K x
```

## `real_replay_log` — `AspisRR87ReplayGuard.lean:126`

```lean
theorem real_replay_log (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    let out := eval (complete h.table H) (code base () x h)
    out.2.log = out.1
```

## `source_payloads` — `AspisRR87SourceChain.lean:20`

```lean
theorem source_payloads : SourcePayloads payload
```

## `semantic_framed` — `AspisRR87SourceChain.lean:36`

```lean
theorem semantic_framed (x : Public) (s : State) (row n : Nat) (tag : Fin 256)
    (raw : Bytes) (shape : semanticShape row = some (tag,n)) (width : raw.length = n) :
    Frame x .semantic (RawTranscriptFrameBytes.absorb s row
      ([tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ raw))
```

## `opening_framed` — `AspisRR87SourceChain.lean:42`

```lean
theorem opening_framed (x : Public) (s : State) (row n : Nat)
    (raw : Bytes) (shape : openingWidth row = some n) (width : raw.length = n) :
    Frame x .opening (RawTranscriptFrameBytes.absorb s row
      (RawTranscriptFrameBytes.lengthBytes n ++ raw))
```

## `producing_source` — `AspisRR87SourceChain.lean:48`

```lean
theorem producing_source (x : Public) (pub : SourcePublic x) (root s : State)
    (n : Nat) (bound : n ≤ 71) :
    ∃ k, TranscriptKind k ∧ Frame x k (Round77.producingInput x root payload n s)
```

## `chain_prepend` — `AspisRR87SourceChain.lean:125`

```lean
theorem chain_prepend (x : Public) (before log : List (Bytes × State))
    (root : State) (p : Nat → Bytes) (n j : Nat) (s : State)
    (chain : Round77.ChainAt x log root p n j s) :
    Round77.ChainAt x (before ++ log) root p n (before.length+j) s
```

## `build_chain_prefix` — `AspisRR87SourceChain.lean:137`

```lean
theorem build_chain_prefix (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (n N : Nat) (le : n ≤ N) (bound : N ≤ 88) :
    Round77.ChainAt x (Round77.buildLog K x root p N) root p n n
      (Round77.buildState K x root p n)
```

## `build_read` — `AspisRR87SourceChain.lean:151`

```lean
theorem build_read (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (N i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x root p N)[i]? = some (a,v)) :
    i ≤ N ∧ v = Round77.buildState K x root p i ∧
      (i = 0 ∧ a = Fixed.semanticStartAddress x root ∨
       ∃ j, i = j+1 ∧ a = Round77.producingInput x root p i
          (Round77.buildState K x root p j))
```

## `pair_history_valid` — `AspisRR87TreeCall.lean:15`

```lean
theorem pair_history_valid (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (leftRoot : l.root = root) (rightRoot : m.root = root)
    (sameId : m.instanceId = l.instanceId)
    (leftPosition : l.position = 0) (rightPosition : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    (pairBuild l m root).valid x h (pairRun t l m root)
      l.instanceId t root 0
```

## `pair_history_wellformed` — `AspisRR87TreeCall.lean:47`

```lean
theorem pair_history_wellformed (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (lr : l.root = root) (mr : m.root = root)
    (ids : m.instanceId = l.instanceId) (lp : l.position = 0) (mp : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    WellFormedTree x h (pairRun t l m root)
```

## `complete_cached` — `AspisRR87TreeCall.lean:129`

```lean
theorem complete_cached (h : History) (H : Bytes → State) (a : Bytes) :
    (h.table a).getD (complete h.table H a) = complete h.table H a
```

## `extended_structure` — `AspisRR87TreeCall.lean:138`

```lean
theorem extended_structure (r : SRun) (tail : List Event) (j : Nat) (e : SEvent)
    (structured : ∀ a, e ≠ .ordinary a) :
    (extend r tail).eventAt j = some e ↔ r.eventAt j = some e
```

## `extended_received` — `AspisRR87TreeCall.lean:151`

```lean
theorem extended_received (x : Public) (h : History) (r : SRun) (tail : List Event)
    (j : Nat) (bound : j ≤ r.events.length) (a : Bytes) (v : State) :
    receivedAt x h (extend r tail) j a v = receivedAt x h r j a v
```

## `extended_valid` — `AspisRR87TreeCall.lean:156`

```lean
theorem extended_valid (x : Public) (h : History) (r : SRun) (tail : List Event)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.valid x h r id t root i) :
    b.valid x h (extend r tail) id t root i
```

## `extended_saved` — `AspisRR87TreeCall.lean:174`

```lean
theorem extended_saved (r : SRun) (tail : List Event) (t : Tree) (l : Leaf) :
    Round49.Saved (extend r tail) t l ↔ Round49.Saved r t l
```

## `extended_wellformed` — `AspisRR87TreeCall.lean:178`

```lean
theorem extended_wellformed (x : Public) (h : History) (r : SRun) (tail : List Event)
    (good : WellFormedTree x h r) : WellFormedTree x h (extend r tail)
```
