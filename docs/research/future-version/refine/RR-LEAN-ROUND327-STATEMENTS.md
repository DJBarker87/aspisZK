Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. Exact new statements follow. All declarations are model lemmas, not source refinements.

## AspisRR327Indexed.lean

`lean/refine/AspisRR327Indexed.lean:22`

```lean
theorem submission_prefix_prover (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∃ P : Prover, eval H (HitMass.original D d P) =
      ((submissionObservation pre L V inp ok).1,(inp,ok))
```

`lean/refine/AspisRR327Indexed.lean:45`

```lean
theorem submission_prefix_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∃ P : Prover, eval (Semantics.oracle (submissionObservation pre L V inp ok))
      (HitMass.original D d P) = ((submissionObservation pre L V inp ok).1,(inp,ok))
```

`lean/refine/AspisRR327Indexed.lean:64`

```lean
theorem indexed_candidate_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    let J
```

## AspisRR327Item29.lean

`lean/refine/AspisRR327Item29.lean:22`

```lean
theorem item29_indexed_residual_scanner {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision (RoundKS14.separatedNode)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ChainInside item29Node (Semantics.oracle (submissionObservation pre L V inp true)) before
        (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val S
```

`lean/refine/AspisRR327Item29.lean:45`

```lean
theorem item29_indexed_residual_position
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision (RoundKS14.separatedNode)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) (bound : pos < 22)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible item29Node w m ∧ m.instanceId = id ∧ m.position = l.position
```

## AspisRR327Positions.lean

`lean/refine/AspisRR327Positions.lean:21`

```lean
theorem submission_call_member (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ (submissionObservation pre L V inp ok).2.2.2) :
    v ∈ (run H (genNK node tape C D d)).2.2.2
```

`lean/refine/AspisRR327Positions.lean:32`

```lean
theorem genNK_visit_structured (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun
```

`lean/refine/AspisRR327Positions.lean:47`

```lean
theorem known_label_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))))
    (noDuplicate : ¬ Round67.DuplicateHonestLeaf (submissionObservation pre L V inp ok))
    (j : Nat) (v : Invocation SRun) (atCall : (pre.flatMap KBlk.vis)[j]? = some v)
    (event : Nat) (t : Tree) (l : Leaf)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l)
    (known : Semantics.KnownLabel node (pre.flatMap KBlk.vis) l.instanceId l.label) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = l.instanceId ∧ m.position = l.position
```

## AspisRR327Prefix.lean

`lean/refine/AspisRR327Prefix.lean:19`

```lean
theorem row_inclusion (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 33) (av : Bytes × State)
    (member : av ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
      (input P H).statement (input P H).proof j).toProgram).1) :
    av ∈ (eval H (HitMass.original D d P)).1
```

`lean/refine/AspisRR327Prefix.lean:40`

```lean
theorem parsed_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (parsed : Parsed)
    (hp : parseReachedS (input P H).stored (reached40 D P H) = some parsed) :
    ∃ (c1 : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message),
      (input P H).proof 0 = .initial c1 word ∧
      (∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase ((input P H).proof r) = .payload (b r)) ∧
      BuildRecorded H (eval H (HitMass.original D d P)).1
        (input P H).statement c1 (fun r => (b r).val) 64
```

## AspisRR327Recovery.lean

`lean/refine/AspisRR327Recovery.lean:23`

```lean
theorem indexed_residual_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = id ∧ m.position = l.position
```

## AspisRR327Residual.lean

`lean/refine/AspisRR327Residual.lean:22`

```lean
theorem submission_read_budget (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q) :
    firstReads emptyTable (submissionObservation pre L V inp ok).1 ≤ Q
```

`lean/refine/AspisRR327Residual.lean:42`

```lean
theorem indexed_residual_scanner (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) before
        (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val S
```

## AspisRR327Scanner.lean

`lean/refine/AspisRR327Scanner.lean:22`

```lean
def ChainInside (node : Round320.NodeAddress) (H : Bytes → State)
    (log : List (Bytes × State)) (address : Bytes) (d : Nat)
    (S : Finset (Fin 262144)) : Prop
```

`lean/refine/AspisRR327Scanner.lean:33`

```lean
theorem parsed_prefix_scanner (node : Round320.NodeAddress) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q)
    (budget : firstReads emptyTable (eval H (HitMass.original D decision P)).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q
      ((eval H (HitMass.original D decision P)).1,()))
    (d : Nat) (hd : d < 8) (pre tail : List (Bytes × State)) (value : State)
    (cut : (eval H (HitMass.original D decision P)).1 = pre ++
      (actualQueryInput D H (input P H) d,value)::tail) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ChainInside node H pre (actualQueryInput D H (input P H) d) d S
```

## AspisRR327Visible.lean

`lean/refine/AspisRR327Visible.lean:20`

```lean
theorem step_save (node : NodeAddress) (x : Public) (s : Acc) (e : Event) (l : Leaf) :
    l.saved ∈ (Round320.eventStep node x s e).tr →
      l.saved ∈ s.tr ∨ ∃ m, e = .save m ∧ m.saved = l.saved
```

`lean/refine/AspisRR327Visible.lean:41`

```lean
theorem events_save (node : NodeAddress) (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (hit : l.saved ∈ (es.foldl (Round320.eventStep node x) s).tr) :
    l.saved ∈ s.tr ∨ ∃ m, .save m ∈ es ∧ m.saved = l.saved
```

`lean/refine/AspisRR327Visible.lean:55`

```lean
theorem visible_save (node : NodeAddress) (v : Invocation SRun) (l : Leaf)
    (structured : Round68.RunSavesStructured v.call.privateRun)
    (visible : Semantics.Visible node v l) :
    ∃ t m, Round49.Saved v.call.privateRun t m ∧
      m.instanceId = l.instanceId ∧ m.position = l.position ∧ m.label = l.label
```

`lean/refine/AspisRR327Visible.lean:72`

```lean
theorem saved_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (wf : Round321.WellFormedTree node x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : (l.address,l.label) ∈ Round321.sharedLog node x h r
```
