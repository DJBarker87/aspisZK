# Round 50 theorem statements

All new theorems below are authored model results. None is a source refinement, a composed RR security theorem, or a proof of the requested ReusedAccept partition. All binders and local preconditions are reproduced in full. The completed structural predicate is Round50.WellFormedTree; Round49 remains a historical diagnostic.

## AspisRR50TreeCoverage.lean:87 — eventAt_split

```lean
theorem eventAt_split (r : SRun) (j : Nat) (e : SEvent)
    (atEvent : r.eventAt j = some e) :
    ∃ before after, r.events = before ++ e :: after ∧ before.length = j
```

## AspisRR50TreeCoverage.lean:109 — covered_leaf_receipt

```lean
theorem covered_leaf_receipt (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt x h r j l.address v = l.label
```

## AspisRR50TreeCoverage.lean:130 — saved_build

```lean
theorem saved_build (x : Public) (h : History) (r : SRun)
    (good : WellFormedTree x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
      b.root = l.root ∧ b.valid x h r l.instanceId t l.root 0 ∧
      b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
      ∃ j, (j,l) ∈ b.leaves
```

## AspisRR50TreeCoverage.lean:144 — readFold_log_extends

```lean
theorem readFold_log_extends (rs : List (Bytes × State)) (s : Acc) :
    ∃ more, (rs.foldl readOne s).log = s.log ++ more
```

## AspisRR50TreeCoverage.lean:153 — step_log_extends

```lean
theorem step_log_extends (x : Public) (e : Event) (s : Acc) :
    ∃ more, (PVSim.Round23.step x s e).log = s.log ++ more
```

## AspisRR50TreeCoverage.lean:163 — events_log_extends

```lean
theorem events_log_extends (x : Public) (es : List Event) (s : Acc) :
    ∃ more, (es.foldl (PVSim.Round23.step x) s).log = s.log ++ more
```

## AspisRR50TreeCoverage.lean:172 — query_logged

```lean
theorem query_logged (x : Public) (h : History) (es before after : List Event)
    (f : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes)
    (split : es = before ++ .query f v p c o :: after) :
    (frameAddress x f,((before.foldl (PVSim.Round23.step x) ⟨h.table,[],[],[],false⟩).table
      (frameAddress x f)).getD v) ∈
      (es.foldl (PVSim.Round23.step x) ⟨h.table,[],[],[],false⟩).log
```

## AspisRR50TreeCoverage.lean:184 — commit_logged

```lean
theorem commit_logged (x : Public) (h : History) (r : SRun)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (l.address,receivedAt x h r j l.address v) ∈ Round49.sharedLog x h r
```

## AspisRR50TreeCoverage.lean:197 — node_logged

```lean
theorem node_logged (x : Public) (h : History) (r : SRun)
    (j : Nat) (id : CommitmentId) (t : Tree) (n i le re : Nat)
    (a b v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.buildNode id t n i le re a b v p c o)) :
    (Fixed.nodeAddress a b,receivedAt x h r j (Fixed.nodeAddress a b) v) ∈
      Round49.sharedLog x h r
```

## AspisRR50TreeCoverage.lean:211 — covered_node_event

```lean
theorem covered_node_event (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (q : NodeReceipt)
    (valid : b.valid x h r id t root i) (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ ∃ le re v p c o,
      r.eventAt q.event = some (.buildNode q.instanceId q.tree q.level q.index le re
        q.left q.right v p c o)
```

## AspisRR50TreeCoverage.lean:229 — leaf_at_occurrence

```lean
theorem leaf_at_occurrence (r : SRun) (before after : List Occurrence)
    (t : Tree) (l : Leaf) (j : Nat) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (Receipt.mk before.length j t l).at (before ++ .call r :: after)
```

## AspisRR50TreeCoverage.lean:236 — covered_leaf_classification

```lean
theorem covered_leaf_classification (x : Public) (h : History) (r : SRun)
    (before after : List Occurrence) (id : CommitmentId) (t : Tree) (root : State)
    {n : Nat} (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    let receipt := Receipt.mk before.length j t l
    ∃ found, report (runPrefix x (before ++ .call r :: after)) l.address = some found ∧
      (Owned receipt.owner found ∨ Reuse receipt.owner found ∨ Outside found) ∧
      ¬ (Owned receipt.owner found ∧ Reuse receipt.owner found) ∧
      ¬ (Owned receipt.owner found ∧ Outside found) ∧
      ¬ (Reuse receipt.owner found ∧ Outside found)
```

## AspisRR50TreeCoverage.lean:249 — covered_node_classification

```lean
theorem covered_node_classification (x : Public) (h : History) (r : SRun)
    (before after : List Occurrence) (id : CommitmentId) (t : Tree) (root : State)
    {n : Nat} (b : TreeBuild n) (i : Nat) (q : NodeReceipt)
    (valid : b.valid x h r id t root i) (member : q ∈ b.nodes before.length id t i) :
    ∃ found, report (runPrefix x (before ++ .call r :: after)) (q.address x) = some found ∧
      (Owned q.owner found ∨ Reuse q.owner found ∨ Outside found) ∧
      ¬ (Owned q.owner found ∧ Reuse q.owner found) ∧
      ¬ (Owned q.owner found ∧ Outside found) ∧
      ¬ (Reuse q.owner found ∧ Outside found)
```

## AspisRR50TreeCoverage.lean:267 — completed_single_valid

```lean
theorem completed_single_valid (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    (TreeBuild.leaf 0 l).valid x Provenance.empty.history (completedSingle t l)
      l.instanceId t l.root 0
```

## AspisRR50TreeCoverage.lean:274 — completed_single_wellformed

```lean
theorem completed_single_wellformed (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    WellFormedTree x Provenance.empty.history (completedSingle t l)
```

## AspisRR50Authentication.lean:25 — recorded_equal_or_collision

```lean
theorem recorded_equal_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (a b : Bytes) (ha : (a,H a) ∈ v.1) (hb : (b,H b) ∈ v.1)
    (same : H a = H b) : a = b ∨ BinCombinedMerkleCollision.Coll iv Q v
```

## AspisRR50Authentication.lean:42 — path_authentication

```lean
theorem path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (leftPath rightPath : Path slots)
    (left right : State)
    (leftRecorded : RecordedInputs H v.1 (inputTrace H leftPath left))
    (rightRecorded : RecordedInputs H v.1 (inputTrace H rightPath right))
    (sameRoot : foldPath H leftPath left = foldPath H rightPath right) :
    (left = right ∧ inputTrace H leftPath left = inputTrace H rightPath right) ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

## AspisRR50Authentication.lean:87 — leaf_path_authentication

```lean
theorem leaf_path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (leftPath rightPath : Path slots) (a b : Bytes)
    (leftRecorded : RecordedInputs H v.1 (BinMerkle32Leaf.fullTrace H leftPath a))
    (rightRecorded : RecordedInputs H v.1 (BinMerkle32Leaf.fullTrace H rightPath b))
    (sameRoot : foldPath H leftPath (H a) = foldPath H rightPath (H b)) :
    (a = b ∧ inputTrace H leftPath (H a) = inputTrace H rightPath (H b)) ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

## AspisRR50Authentication.lean:108 — supported_replay

```lean
theorem supported_replay (runs : Public → History → Law SRun)
    (x : Public) (h : History) (call : JointCall SRun) (weight : ℚ)
    (supported : (call,weight) ∈ Round47.simulator runs x h) :
    call = Round47.replay x h call.privateRun
```

## AspisRR50Authentication.lean:120 — operational_shared_log

```lean
theorem operational_shared_log (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (VisitTrace.run H T).2.2.2,
      (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist
        (eval H (VisitTrace.erase T)).1
```

## AspisRR50Authentication.lean:145 — collision_mass

```lean
theorem collision_mass {O : Type} (iv : State) (Q : Nat) (T : VisitTrace.Trace SRun O)
    (budget : ∀ H : Bytes → State, firstReads emptyTable (eval H (VisitTrace.erase T)).1 ≤ Q) :
    lazyMean (VisitTrace.erase T) emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) ≤
        BinCombinedMerkleCollision.kappa Q
```

## Scope and hypotheses

- Tree coverage predicates require exact event lookup, metadata, received-answer equations, backward child links, full leaf coverage, coverage of every owned node, and validation of every completion marker. These are structural source obligations on the named code, not security conclusions carried by a structure.
- Receipt extraction and classification take the displayed structural-validity and occurrence/membership preconditions. They prove exact syntactic receipt ownership classification, not classification of accepted verifier openings.
- Log lemmas have only the displayed replay/event preconditions. They prove preservation and exact cache-aware equations in the authored interpreter.
- The singleton guard uses label = root and position = 0 and establishes a nonempty depth-zero model satisfier. It makes no production-dimension claim.
- Path authentication takes consistency, a bound on all first reads, exact slot alignment, equal roots and actual recorded inputs for both paths. It discharges address equality for every internal input and the leaf, with the existing collision alternative. It does not derive the historical path from a completed owned build.
- operational_shared_log retains the existing ChronologicalProviderFixed and ConditionalTableLawFixed for the fixed Round47 simulator. It derives replay-log inclusion in the actual operational VisitTrace, rather than adding that inclusion as a new simulator premise.
- collision_mass retains the existing total-first-read budget and invokes BinCombinedMerkleCollision.mass. It is not an adversary-only work bound.
- No emitted external axioms occur in the new final theorem audits. No Rust/emission inputs were used or changed.
