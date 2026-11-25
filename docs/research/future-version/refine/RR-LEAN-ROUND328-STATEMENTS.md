# Round 328 declarations

All statements below are model helpers. None is a source-to-model refinement or a completed terminal security theorem.

## AspisRR328Authentication.lean

`lean/refine/AspisRR328Authentication.lean:24`

```lean
theorem indexed_candidate_reads (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ event l,
      Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l ∧
      l.instanceId = id ∧ l.root = committedRoot p kind ∧
      l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val
```

## AspisRR328Coordinate.lean

`lean/refine/AspisRR328Coordinate.lean:23`

```lean
theorem reads_length (s : Acc) (rs : List (Bytes × State)) :
    (rs.foldl readOne s).log.length = s.log.length + rs.length
```

`lean/refine/AspisRR328Coordinate.lean:31`

```lean
theorem events_length (node : NodeAddress) (x : Public) (s : Acc) (es : List Event) :
    (es.foldl (Round320.eventStep node x) s).log.length =
      s.log.length + (es.flatMap (Round320.eventReads node x)).length
```

`lean/refine/AspisRR328Coordinate.lean:44`

```lean
theorem commit_coordinate (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : r.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node x h r event l.address fallback = l.label) :
    (Round321.sharedLog node x h r)[h.log.length +
      ((r.events.take event).flatMap SEvent.erase |>.flatMap
        (Round320.eventReads node x)).length]? = some (l.address,l.label)
```

## AspisRR328Count.lean

`lean/refine/AspisRR328Count.lean:27`

```lean
theorem gameNKAt_length {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (S B : Nat)
    (hs : ∀ j, (eval H (sample j (nc j))).1.length ≤ S)
    (hc : ∀ j x h, (eval H (code (pc j) x h)).1.length ≤ B)
    (hv : ∀ inp, (eval H (HitMass.verifier D d inp)).1.length ≤ 1111)
    {n k : Nat} (C : CampNK n k) (j : Nat) (xs honest : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) :
    (run H (gameNKAt sample code nc pc D d C j xs honest q h acc)).1.length ≤
      askReadsAt sample code nc pc D d H C j h + n*(S+B) + k*1111
```

`lean/refine/AspisRR328Count.lean:77`

```lean
theorem item29_all_cut_count {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (tape : Fin n → State) (injective : Function.Injective tape) (H : Bytes → State) :
    (Round72.cuts H (genNK item29Node (Round196.extTape tape) C D
      (RoundKS14.decision RoundKS14.separatedNode)) [] []).length ≤ totalReadBound Q_H k n
```

## AspisRR328Inventory.lean

`lean/refine/AspisRR328Inventory.lean:24`

```lean
def openingInventory (v : Invocation SRun) (id : CommitmentId) : Finset Nat :=
  (((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).toFinset).image Leaf.position
```

`lean/refine/AspisRR328Inventory.lean:27`

```lean
theorem visible_in_inventory (node : NodeAddress) (v : Invocation SRun) (id : CommitmentId) (m : Leaf)
    (visible : Semantics.Visible node v m) (owner : m.instanceId = id) :
    m.position ∈ openingInventory v id
```

`lean/refine/AspisRR328Inventory.lean:36`

```lean
theorem genNK_inventory_cap (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (id : CommitmentId) : (openingInventory v id).card ≤ 66
```

`lean/refine/AspisRR328Inventory.lean:54`

```lean
theorem indexed_residual_inventory (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    Round96.rawChoice q ⊆ Round70.pullback kind (openingInventory v id) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264
```

## AspisRR328Owner.lean

`lean/refine/AspisRR328Owner.lean:25`

```lean
theorem indexed_residual_owner_visibility (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ m, Semantics.Visible node v m ∧
      m.instanceId = id ∧ m.position = index q kind pos.val
```

## AspisRR328Positions.lean

`lean/refine/AspisRR328Positions.lean:24`

```lean
theorem indexed_residual_all_positions (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = id ∧ m.position = index q kind pos.val
```

`lean/refine/AspisRR328Positions.lean:57`

```lean
theorem item29_indexed_residual_all_positions
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible item29Node w m ∧ m.instanceId = id ∧ m.position = index q kind pos.val
```

## AspisRR328Read.lean

`lean/refine/AspisRR328Read.lean:23`

```lean
theorem blocksAt_call_after {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (pre post : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D d H C j h = pre ++ KBlk.call S CL v :: post) :
    v.after = post.flatMap KBlk.log
```

`lean/refine/AspisRR328Read.lean:58`

```lean
theorem submission_shared_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis) :
    ∃ tail, (submissionObservation pre L V inp ok).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail
```

`lean/refine/AspisRR328Read.lean:96`

```lean
theorem submission_leaf_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node v.publicInput v.history v.call.privateRun
      event l.address fallback = l.label) :
    Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l
```

## AspisRR328Scanner.lean

`lean/refine/AspisRR328Scanner.lean:25`

```lean
theorem indexed_residual_call_scanner (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) before
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val
      (Round70.pullback kind (openingInventory v id)) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264
```

`lean/refine/AspisRR328Scanner.lean:58`

```lean
theorem item29_indexed_residual_call_scanner
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ChainInside item29Node (Semantics.oracle (submissionObservation pre L V inp true)) before
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val
      (Round70.pullback kind (openingInventory v id)) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264
```

## AspisRR328Size.lean

`lean/refine/AspisRR328Size.lean:23`

```lean
theorem choose_inventory : Nat.choose 264 22 = 68195348011044229845380276001600
```

`lean/refine/AspisRR328Size.lean:27`

```lean
theorem choose_domain : Nat.choose 262144 22 = 143459390671643080338858006328548634467103740668941284234642666778199466504034122047364474303283200
```

`lean/refine/AspisRR328Size.lean:32`

```lean
def scannerPerReadUnits : ℚ :=
  ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) * (2:ℚ)^100
```

`lean/refine/AspisRR328Size.lean:36`

```lean
def scannerCountCharge (Q_H k n : Nat) : ℚ :=
  (totalReadBound Q_H k n : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)
```

`lean/refine/AspisRR328Size.lean:39`

```lean
def scannerCountUnits (Q_H k n : Nat) : ℚ :=
  (totalReadBound Q_H k n : ℚ) * scannerPerReadUnits
```

`lean/refine/AspisRR328Size.lean:42`

```lean
theorem scanner_charge_units (Q_H k n : Nat) :
    scannerCountCharge Q_H k n = scannerCountUnits Q_H k n / (2:ℚ)^100
```

`lean/refine/AspisRR328Size.lean:47`

```lean
theorem scanner_per_read_small : 0 < scannerPerReadUnits ∧
    scannerPerReadUnits < 1/(2:ℚ)^120
```

`lean/refine/AspisRR328Size.lean:52`

```lean
theorem scanner_count_work (Q_H k n : Nat) (positive : 1 ≤ Q_H+k+n) :
    scannerCountUnits Q_H k n < ((Q_H+k+n : Nat):ℚ)
```

`lean/refine/AspisRR328Size.lean:68`

```lean
theorem scanner_size_table :
    scannerCountUnits 0 1 0 = 2222*scannerPerReadUnits ∧
    scannerCountUnits 0 1 1 = 788729*scannerPerReadUnits ∧
    scannerCountUnits (2^40) (2^20) (2^20) = 1925388960855*scannerPerReadUnits
```

`lean/refine/AspisRR328Size.lean:74`

```lean
theorem scanner_unit_upper_table :
    scannerCountUnits 0 1 0 < 2222/(2:ℚ)^120 ∧
    scannerCountUnits 0 1 1 < 788729/(2:ℚ)^120 ∧
    scannerCountUnits (2^40) (2^20) (2^20) < 1925388960855/(2:ℚ)^120
```
