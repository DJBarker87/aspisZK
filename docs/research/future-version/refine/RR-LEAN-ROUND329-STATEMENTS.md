# Round 329 declarations

All declarations are model helpers or observer diagnostics. No declaration is a source refinement or a completed terminal security theorem. Full statements retain every argument and local antecedent.

## AspisRR329Cuts.lean

`lean/refine/AspisRR329Cuts.lean:25`

```lean
theorem earliest_cut {O Block : Type} [Nonempty Block]
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (recorded : ∀ b, Read (run H T).1 (address b)) :
    ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H T [] [])[j]? = some f ∧
      f.address = address d ∧ f.answer = H (address d) ∧
      f.beforeLog.length = j ∧
      (run H T).2.2.1[j]? = some f.origin ∧
      (∀ b i, i < j → ∀ value, (run H T).1[i]? ≠ some (address b,value)) ∧
      (eval H (Round105.prefixProgram j T [] [])).2 =
        some (Round105.prefixOfCut f) ∧
      (∃ tail, (run H T).1 = f.beforeLog ++ (f.address,f.answer)::tail) ∧
      (∃ later, (run H T).2.2.2 = f.beforeCalls ++ later)
```

`lean/refine/AspisRR329Cuts.lean:59`

```lean
theorem earliest_prefix_fresh {O Block : Type}
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (d : Block) (j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T [] [])[j]? = some f)
    (selected : f.address = address d)
    (earliest : ∀ b i, i < j → ∀ value,
      (run H T).1[i]? ≠ some (address b,value)) :
    ∀ value, (f.address,value) ∉ f.beforeLog
```

## AspisRR329EarliestScanner.lean

`lean/refine/AspisRR329EarliestScanner.lean:25`

```lean
theorem indexed_earliest_scanner (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∃ (d : Fin 8) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[j]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = j ∧
      (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.1[j]? = some f.origin ∧
      (∀ block : Fin 8, ∀ i, i < j → ∀ value,
        (submissionObservation pre L V inp true).1[i]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram j
        (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])).2 =
          some (Round105.prefixOfCut f) ∧
      (∀ value, (f.address,value) ∉ f.beforeLog) ∧
      ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) f.beforeLog
        f.address d.val (Round70.pullback kind (Round328.openingInventory v id)) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264
```

`lean/refine/AspisRR329EarliestScanner.lean:79`

```lean
theorem item29_cut_index_bound {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (tape : Fin n → State) (injective : Function.Injective tape) (H : Bytes → State)
    (j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H (genNK item29Node (Round196.extTape tape) C D
      (RoundKS14.decision RoundKS14.separatedNode)) [] [])[j]? = some f) :
    j < totalReadBound Q_H k n
```

## AspisRR329EntryObstruction.lean

`lean/refine/AspisRR329EntryObstruction.lean:26`

```lean
theorem loneSubmit_budget (node : NodeAddress) (inp : Input)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) :
    AdvBudgetNK node (loneSubmit inp) D decision 0
```

`lean/refine/AspisRR329EntryObstruction.lean:35`

```lean
theorem first_submission_observer_obstruction (node : NodeAddress)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (H : Bytes → State) (inp : Input) (x : Public) (root : State) (o : Outcome) :
    let verdict := eval H (HitMass.verifier D decision inp)
    let z := submissionObservation [] [] verdict.1 inp verdict.2
    let v := rootCall node x root
    let T : Trace SRun (Outcome × Bool) := .visit x v.history v.call (.done (o,true))
    blocks node tape (loneSubmit inp) D decision H = [.sub [] inp verdict.2 verdict.1] ∧
    AdvBudgetNK node (loneSubmit inp) D decision 0 ∧
    Round321.own node T (Semantics.view z) = [root] ∧ entryRoots node z = [] ∧
    Round321.own node T (Semantics.view z) ≠ entryRoots node z
```

## AspisRR329Obstruction.lean

`lean/refine/AspisRR329Obstruction.lean:29`

```lean
theorem stable_roots_replayed (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (z : Round56.Observation) :
    Round321.own node T (Semantics.view z) =
      entryRoots node (run (Semantics.oracle z) T)
```

`lean/refine/AspisRR329Obstruction.lean:35`

```lean
theorem stable_roots_at (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
    Round321.own node T (eval H (erase T)) = entryRoots node (run H T)
```

`lean/refine/AspisRR329Obstruction.lean:50`

```lean
theorem stable_entry_roots_obstruction (node : NodeAddress) (x : Public)
    (root : State) (inp : Input) (o : Outcome) :
    let v := rootCall node x root
    let z := submissionObservation [.call [] v.call.log v] [] [] inp true
    let empty := submissionObservation [] [] [] inp true
    let T : Trace SRun (Outcome × Bool) := .visit x v.history v.call (.done (o,true))
    (Round321.own node (.done (o,true)) (Semantics.view z) = [] ∧
      entryRoots node z = [root]) ∧
    (Round321.own node T (Semantics.view empty) = [root] ∧
      entryRoots node empty = []) ∧
    Round321.own node (.done (o,true)) (Semantics.view z) ≠ entryRoots node z ∧
    Round321.own node T (Semantics.view empty) ≠ entryRoots node empty
```

`lean/refine/AspisRR329Obstruction.lean:73`

```lean
theorem entry_root_union (node : NodeAddress) (z : Round56.Observation) :
    RootSplit.Reused (fun _ => entryRoots node z) (Semantics.view z) ↔
      Round324.reused (Round321.drawn node) z.2.2.2 z.2.1.1.forgery
```

`lean/refine/AspisRR329Obstruction.lean:80`

```lean
theorem stable_reused_replayed (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) :
    Round325.reused node T coins z ↔
      z.2.1.2 = true ∧ NewStatement (Semantics.view z) ∧
        Round324.reused (Round321.drawn node) (run (Semantics.oracle z) T).2.2.2
          z.2.1.1.forgery
```

## AspisRR329Prefix.lean

`lean/refine/AspisRR329Prefix.lean:24`

```lean
theorem earliest_in_prefix {O Block : Type} [Nonempty Block]
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (priorLog tail : List (Bytes × State)) (whole : (run H T).1 = priorLog ++ tail)
    (recorded : ∀ b, Read priorLog (address b)) :
    ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H T [] [])[j]? = some f ∧
      f.address = address d ∧ f.beforeLog.length = j ∧
      (run H T).2.2.1[j]? = some f.origin ∧
      (∀ b i, i < j → ∀ value, priorLog[i]? ≠ some (address b,value)) ∧
      (eval H (Round105.prefixProgram j T [] [])).2 = some (Round105.prefixOfCut f) ∧
      (∃ later, priorLog = f.beforeLog ++ (f.address,f.answer)::later)
```

`lean/refine/AspisRR329Prefix.lean:74`

```lean
theorem indexed_query_reads (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∀ d : Fin 8, Read (submissionObservation pre L V inp true).1
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val)
```

`lean/refine/AspisRR329Prefix.lean:105`

```lean
theorem indexed_earliest_cut (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∃ (d : Fin 8) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[j]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = j ∧
      (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.1[j]? = some f.origin ∧
      (∀ block : Fin 8, ∀ i, i < j → ∀ value,
        (submissionObservation pre L V inp true).1[i]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram j
        (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])).2 =
          some (Round105.prefixOfCut f) ∧
      (∃ later, (submissionObservation pre L V inp true).1 =
        f.beforeLog ++ (f.address,f.answer)::later)
```
