Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

Complete new theorem statements, namespace `AspisRR.Round330`. Definitions are in the referenced source. These are model helpers; none is a composed redirect-resistance theorem.

`AspisRR330Boundary.lean:31` — `stopBefore_prefix`

```lean
theorem stopBefore_prefix {O : Type} (H : Bytes → State) (T : Trace SRun O) (i : Nat) :
    (run H (stopBefore i T)).1 = (run H T).1.take i ∧
    (run H (stopBefore i T)).2.2.1 = (run H T).2.2.1.take i
```

`AspisRR330Boundary.lean:46` — `stopBefore_roots`

```lean
theorem stopBefore_roots {O : Type} (node : NodeAddress)
    (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f) :
    f.beforeCalls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) =
      calls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) ++
      (run H (stopBefore i T)).2.2.2.flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots)
```

`AspisRR330Boundary.lean:80` — `genNK_cut_own`

```lean
theorem genNK_cut_own (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (outcome : Outcome × Bool)
    (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f) :
    Round321.own node (cutTrace node tape C D decision i outcome)
      (eval H (erase (cutTrace node tape C D decision i outcome))) =
      f.beforeCalls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots)
```

`AspisRR330Boundary.lean:96` — `genNK_completed_owner_observed`

```lean
theorem genNK_completed_owner_observed (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (outcome : Outcome × Bool)
    (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ i)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    root ∈ Round321.own node (cutTrace node tape C D decision i outcome)
      (eval H (erase (cutTrace node tape C D decision i outcome)))
```

`AspisRR330Clock.lean:23` — `after_le`

```lean
theorem after_le {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2) :
    v.after.length ≤ (run H T).1.length
```

`AspisRR330Clock.lean:38` — `initial_calls_at_cut`

```lean
theorem initial_calls_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (f : Round72.QueryCut) (cut : f ∈ Round72.cuts H T log calls) :
    ∀ v ∈ calls, v ∈ f.beforeCalls
```

`AspisRR330Clock.lean:54` — `completed_at_cut`

```lean
theorem completed_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2)
    (completed : (run H T).1.length ≤ i + v.after.length) :
    v ∈ f.beforeCalls
```

`AspisRR330Clock.lean:82` — `genNK_completed_owner`

```lean
theorem genNK_completed_owner (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ i)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    v ∈ f.beforeCalls ∧
      root ∈ f.beforeCalls.flatMap (fun w => (Round321.drawn node w.publicInput w.history w.call).roots)
```

`AspisRR330Intervals.lean:24` — `cut_calls_finished`

```lean
theorem cut_calls_finished {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f)
    (v : Invocation SRun) (prior : v ∈ f.beforeCalls) :
    v ∈ calls ∨ (v ∈ (run H T).2.2.2 ∧ (run H T).1.length ≤ i+v.after.length)
```

`AspisRR330Intervals.lean:53` — `genNK_owner_at_cut_iff`

```lean
theorem genNK_owner_at_cut_iff (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2) :
    v ∈ f.beforeCalls ↔ v.history.log.length + v.call.log.length ≤ i
```

`AspisRR330Intervals.lean:73` — `genNK_owner_interval`

```lean
theorem genNK_owner_interval (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2) :
    (v.history.log.length + v.call.log.length ≤ i ∧ v ∈ f.beforeCalls) ∨
    (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length ∧
      v ∉ f.beforeCalls ∧
      v.call.log[i-v.history.log.length]? = some (f.address,f.answer)) ∨
    (i < v.history.log.length ∧ v ∉ f.beforeCalls)
```

`AspisRR330Intervals.lean:99` — `indexed_earliest_owner_interval`

```lean
theorem indexed_earliest_owner_interval (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun) (id : CommitmentId)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind owner v) :
    ∃ (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      ((v.history.log.length + v.call.log.length ≤ i ∧ v ∈ f.beforeCalls ∧
        committedRoot p kind ∈ f.beforeCalls.flatMap
          (fun w => (Round321.drawn node w.publicInput w.history w.call).roots) ∧
        (Round328.openingInventory v id).card ≤ 66) ∨
       (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length ∧
         v ∉ f.beforeCalls ∧ v.call.log[i-v.history.log.length]? = some (f.address,f.answer)) ∨
       (i < v.history.log.length ∧ v ∉ f.beforeCalls))
```

`AspisRR330Prediction.lean:25` — `genNK_root_producer_before_cut`

```lean
theorem genNK_root_producer_before_cut (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D decision))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧
      firstIdx producer (run H (genNK node tape C D decision)).1 < i ∧
      (producer,root) ∈ f.beforeLog
```

`AspisRR330Prediction.lean:78` — `genNK_prestart_root_cached`

```lean
theorem genNK_prestart_root_cached (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D decision))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (prestart : i < v.history.log.length)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧ (producer,root) ∈ v.history.log
```
