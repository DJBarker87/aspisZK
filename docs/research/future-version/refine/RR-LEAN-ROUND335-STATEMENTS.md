Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FIXTURE SCOPE: concrete genNK honest calls use one fixed EMPTY public input with tag 2, a transcript fixture, not a spend. The new sampler-generic statements do not assume this fixed input.

All successful declarations are in `AspisRR.Round335`. These are model statements. No new event or probability term is defined.

`lean/refine/AspisRR335Source.lean:27`

```lean
theorem campaign_visit_data {n k : Nat} (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2) :
    TableAgrees H v.history.table ∧
    v.call = (eval H (callCodeN node tape 0 v.publicInput v.history)).2 ∧
    v.call = Round320.replay node v.publicInput v.history v.call.privateRun
```

`lean/refine/AspisRR335Source.lean:49`

```lean
theorem campaign_drawn_read {n k : Nat} (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    ∃ address, (address,root) ∈ v.call.log
```

`lean/refine/AspisRR335Source.lean:70`

```lean
theorem campaign_root_producer_before_cut (node : NodeAddress) {n k : Nat}
    (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D decision C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D decision C))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample (callCodeN node tape) nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧
      firstIdx producer (run H (campaign sample (callCodeN node tape) nc pc D decision C)).1 < i ∧
      (producer,root) ∈ f.beforeLog
```

`lean/refine/AspisRR335Boundary.lean:26`

```lean
theorem selected_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    ∃ P : Prover, eval (Semantics.oracle (submissionObservation pre L V inp ok))
      (HitMass.original D decision P) = ((submissionObservation pre L V inp ok).1,(inp,ok))
```

`lean/refine/AspisRR335Boundary.lean:51`

```lean
theorem selected_residual_candidate {s n k : Nat} (node : NodeAddress)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (fallback : Input)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0
      Round168.Fixed.initial = pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q
      (submissionTraceAt sample code nc pc D (RoundKS14.decision (childrenNode node)) fallback C
        0 [] [] 0 Round168.Fixed.initial (pre.filter KBlk.isSub).length) coins
      (submissionObservation pre L V inp true)) :
    NewStatement (Semantics.view (submissionObservation pre L V inp true)) ∧
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun),
      Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind owner v
```

`lean/refine/AspisRR335Boundary.lean:90`

```lean
theorem selected_candidate_prefix (node : NodeAddress) {s n k : Nat}
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    let J := Semantics.oracle (submissionObservation pre L V inp true)
    ∃ P : Prover, eval J (HitMass.original D (RoundKS14.decision (childrenNode node)) P) =
        ((submissionObservation pre L V inp true).1,(inp,true)) ∧
      input P J = inp ∧ parseReachedS (input P J).stored (reached40 D P J) = some p ∧
      queries (take33 (reached40 D P J)) = some q
```

`lean/refine/AspisRR335Boundary.lean:126`

```lean
theorem selected_query_reads (node : NodeAddress) {s n k : Nat} (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun)) (nc pc : Nat → Fin s)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∀ d : Fin 8, Read (submissionObservation pre L V inp true).1
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val)
```

`lean/refine/AspisRR335Chronology.lean:28`

```lean
theorem selected_residual_root_chronology {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      ((v ∈ f.beforeCalls ∧ committedRoot p kind ∈ f.beforeCalls.flatMap
          (fun w => (Round321.drawn item29Node w.publicInput w.history w.call).roots)) ∨
       (i < v.history.log.length ∧ ∃ producer, (producer,committedRoot p kind) ∈ v.call.log ∧
         (producer,committedRoot p kind) ∈ f.beforeLog))
```

`lean/refine/AspisRR335Authentication.lean:31`

```lean
theorem campaign_submission_call_member (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ (submissionObservation pre L V inp ok).2.2.2) :
    v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2
```

`lean/refine/AspisRR335Authentication.lean:43`

```lean
theorem campaign_visit_wellformed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    WellFormedCommit node v.publicInput v.history v.call.privateRun ∧
      Round321.WellFormedTree node v.publicInput v.history v.call.privateRun
```

`lean/refine/AspisRR335Authentication.lean:58`

```lean
theorem campaign_visit_shared_log (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    ∃ tail, (run H (campaign sample (callCodeN node tape) nc pc D d C)).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail
```

`lean/refine/AspisRR335Authentication.lean:73`

```lean
theorem campaign_visit_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind node v.publicInput v.history v.call v.call.log i a w kind
```

`lean/refine/AspisRR335Authentication.lean:90`

```lean
theorem campaign_received_completed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))))
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (tag : Fin 256) (packed salt : Bytes) (slot : Nat)
    (path : Path (BinMultiproof.slots 18 slot))
    (recorded : RecordedInputs H (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1
      (fullTrace node H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (fold : RoundKS28.fold (childrenNode node) path
      (H (BinMerkle32Leaf.leafInput tag packed salt)) H = root) :
    Round54.BuiltRoot v.call.privateRun root
```

`lean/refine/AspisRR335Authentication.lean:162`

```lean
theorem campaign_submission_shared_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis) :
    ∃ tail, (submissionObservation pre L V inp ok).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail
```

`lean/refine/AspisRR335Authentication.lean:201`

```lean
theorem campaign_submission_leaf_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node v.publicInput v.history v.call.privateRun
      event l.address fallback = l.label) :
    Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l
```

`lean/refine/AspisRR335Authentication.lean:222`

```lean
theorem campaign_submission_consistent (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post) :
    ∀ av ∈ (submissionObservation pre L V inp ok).1, av.2 = H av.1
```

`lean/refine/AspisRR335Authentication.lean:237`

```lean
theorem campaign_submission_read_budget (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q) :
    firstReads emptyTable (submissionObservation pre L V inp ok).1 ≤ Q
```

`lean/refine/AspisRR335Authentication.lean:254`

```lean
theorem campaign_submission_collision_full (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (hit : Semantics.Collision iv Q (submissionObservation pre L V inp ok)) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C)))
```

`lean/refine/AspisRR335Authentication.lean:274`

```lean
theorem campaign_candidate_reads (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (campaign sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ event l,
      Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l ∧
      l.instanceId = id ∧ l.root = committedRoot p kind ∧
      l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val
```

`lean/refine/AspisRR335Instance.lean:30`

```lean
theorem path_transfer (node : NodeAddress) (J H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    {ss : List (Fin 2)} (path : Path ss) (v : State)
    (recorded : RecordedInputs J log (RoundKS28.trace (childrenNode node) path v J)) :
    RoundKS28.fold (childrenNode node) path v J = RoundKS28.fold (childrenNode node) path v H ∧
    RoundKS28.trace (childrenNode node) path v J = RoundKS28.trace (childrenNode node) path v H
```

`lean/refine/AspisRR335Instance.lean:52`

```lean
theorem selected_candidate_instance {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v) :
    ∃ id t, Semantics.Instance v id t (committedRoot p kind)
```

`lean/refine/AspisRR335Inventory.lean:30`

```lean
theorem campaign_structured (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun
```

`lean/refine/AspisRR335Inventory.lean:45`

```lean
theorem campaign_indexed_terminal_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp true V :: post) :
    (Semantics.terminal D d (submissionObservation pre L V inp true)).1 = V ∧
    (Semantics.terminal D d (submissionObservation pre L V inp true)).2.2 = true
```

`lean/refine/AspisRR335Inventory.lean:86`

```lean
theorem campaign_known_label_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))))
    (noDuplicate : ¬ Round67.DuplicateHonestLeaf (submissionObservation pre L V inp ok))
    (j : Nat) (v : Invocation SRun) (atCall : (pre.flatMap KBlk.vis)[j]? = some v)
    (event : Nat) (t : Tree) (l : Leaf)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l)
    (known : Semantics.KnownLabel node (pre.flatMap KBlk.vis) l.instanceId l.label) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = l.instanceId ∧ m.position = l.position
```

`lean/refine/AspisRR335Inventory.lean:145`

```lean
theorem selected_residual_inventory {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264
```

`lean/refine/AspisRR335Reduction.lean:32`

```lean
theorem selected_residual_chronological_reduction {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C))).1)
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree) (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      Semantics.Instance v id t (committedRoot p kind) ∧
      Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      (v ∈ f.beforeCalls ∨
       (i < v.history.log.length ∧ ∀ pos : Fin 22, ∃ (event : Nat) (l : Leaf),
        Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l ∧
        l.instanceId = id ∧ l.root = committedRoot p kind ∧
        l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val ∧
        ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
          pre = before ++ .sub L' inp' ok' V' :: between ∧
          plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
          firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
          eval H (HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp') = (V',ok') ∧
          Round227.fcount entAddr l.address
            (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
            (blockSeg (.sub L inp true V)) = 0))
```

Failed closure statement, not an established theorem. This same statement was sent to the build host in all three closure attempts. Historical source `AspisRR335Closure.lean:29` at revisions `e9b29755871`, `bf1a386acba`, and `7962dad4ad0`; the failed module is absent from the final source tree. No counterexample to this full statement is claimed.

```lean
theorem selected_inventory_available {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C))).1)
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree) (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      Semantics.Instance v id t (committedRoot p kind) ∧
      Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      v ∈ f.beforeCalls
```

Completion approach: after the sampler-generic chronological reduction, the cached prestart case leaves the completion requirement `(run H campaign).1.length ≤ i + v.after.length`. The actual decomposition gives the total as `v.history.log.length + v.call.log.length + v.after.length`, while `i < v.history.log.length`. Arithmetic did not discharge the requirement.

Semantic-exclusion approach: construct the existing Outside2 event from an authenticated leaf routed to an earlier verifier. The remaining goal was `Semantics.OutsideAt2 item29Node (submissionObservation pre L V inp true) v id t (leaf p kind 0)`. This event requires an adversary or sampler first origin; the constructed receipt is a verifier interval. No origin was relabelled.

Earlier-submission descent approach: the receipt constructs the exact earlier selected block, but the next goals were `ok' = true`, the same-boundary `acceptedResidual` at that earlier input, and ultimately `v ∈ f.beforeCalls`. The earlier receipt retains an arbitrary verdict and supplies neither earlier acceptance nor earlier residual membership. No such premise was added.
