Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

# Round 322 theorem statements

All declarations below are model theorems or proof-local model helpers. None is a source refinement or a terminal-arm bound. Hypothesis justifications and validation are in `RR-LEAN-ROUND322-RECORD.md`.

## AspisRR322Alignment.lean:16 — aligned_subRun

```lean
theorem aligned_subRun {Tape O : Type} (H : Bytes → State) (P : Program Bytes State Input)
    (h : History) (q : Nat) (k : Input × History × Nat → Trace Tape O)
    (agree : TableAgrees H h.table)
    (tail : ∀ i hh qq, TableAgrees H hh.table → Aligned H hh.log (k (i,hh,qq))) :
    Aligned H h.log (seq (subRun P h q) k)
```

## AspisRR322Alignment.lean:28 — gameNK_aligned

```lean
theorem gameNK_aligned {Tape : Type} (H : Bytes → State) (s c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    Aligned H h.log (gameNKAt sample code nc pc D d C j xs hs q h acc)
```

## AspisRR322Alignment.lean:56 — genNK_visit_decomposition

```lean
theorem genNK_visit_decomposition (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    (run H (genNK node tape C D d)).1 = v.history.log ++ v.call.log ++ v.after
```

## AspisRR322Alignment.lean:66 — genNK_visit_replay

```lean
theorem genNK_visit_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    v.call = Round320.replay node v.publicInput v.history v.call.privateRun
```

## AspisRR322Alignment.lean:78 — genNK_visit_shared_log

```lean
theorem genNK_visit_shared_log (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    ∃ tail, (run H (genNK node tape C D d)).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail
```

## AspisRR322Alignment.lean:91 — genNK_visit_wellformed

```lean
theorem genNK_visit_wellformed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    WellFormedCommit node v.publicInput v.history v.call.privateRun ∧
      Round321.WellFormedTree node v.publicInput v.history v.call.privateRun
```

## AspisRR322Authentication.lean:22 — path_authentication

```lean
theorem path_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (l r : State)
    (lr : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) lp l H))
    (rr : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) rp r H))
    (root : RoundKS28.fold (childrenNode node) lp l H = RoundKS28.fold (childrenNode node) rp r H) :
    (l = r ∧ RoundKS28.trace (childrenNode node) lp l H = RoundKS28.trace (childrenNode node) rp r H) ∨ BinCombinedMerkleCollision.Coll iv Q v
```

## AspisRR322Authentication.lean:58 — leaf_path_authentication

```lean
theorem leaf_path_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (a b : Bytes)
    (lr : RecordedInputs H v.1 (a :: RoundKS28.trace (childrenNode node) lp (H a) H))
    (rr : RecordedInputs H v.1 (b :: RoundKS28.trace (childrenNode node) rp (H b) H))
    (root : RoundKS28.fold (childrenNode node) lp (H a) H = RoundKS28.fold (childrenNode node) rp (H b) H) :
    (a = b ∧ RoundKS28.trace (childrenNode node) lp (H a) H = RoundKS28.trace (childrenNode node) rp (H b) H) ∨ BinCombinedMerkleCollision.Coll iv Q v
```

## AspisRR322Authentication.lean:79 — heights_result

```lean
theorem heights_result (r : SRun) (result : Reply) :
    Round89.SourceHeights {r with result
```

## AspisRR322Authentication.lean:83 — callN_heights

```lean
theorem callN_heights (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) :
    Round89.SourceHeights (eval H (callCodeN node tape seed x h)).2.privateRun
```

## AspisRR322Authentication.lean:95 — genNK_historical_path

```lean
theorem genNK_historical_path (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    ∃ path : Path (BinMultiproof.slots 18 l.position),
      RoundKS28.fold (childrenNode node) path (H l.address) H = l.root ∧
      RecordedInputs H (eval H (erase (genNK node tape C D d))).1 (fullTrace node H path l.address)
```

## AspisRR322Authentication.lean:131 — item29_children_injective

```lean
theorem item29_children_injective : Function.Injective (childrenNode item29Node)
```

## AspisRR322Authentication.lean:140 — genNK_saved_authentication

```lean
theorem genNK_saved_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l)
    (path : Path (BinMultiproof.slots 18 l.position)) (a : Bytes)
    (recorded : RecordedInputs H (eval H (erase (genNK node tape C D d))).1 (fullTrace node H path a))
    (root : RoundKS28.fold (childrenNode node) path (H a) H = l.root) :
    l.address = a ∨ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d)))
```

## AspisRR322Authentication.lean:160 — item29_genNK_saved_authentication

```lean
theorem item29_genNK_saved_authentication {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (v : Invocation SRun)
    (member : v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l)
    (path : Path (BinMultiproof.slots 18 l.position)) (a : Bytes)
    (recorded : RecordedInputs H (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 (fullTrace item29Node H path a))
    (root : RoundKS28.fold (childrenNode item29Node) path (H a) H = l.root) :
    l.address = a ∨ BinCombinedMerkleCollision.Coll iv Q (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))))
```

## AspisRR322Budget.lean:16 — indexed_no_openings

```lean
theorem indexed_no_openings (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (explicitOpenings σ) ((indexedEvents node σ) base K root n i off) = []
```

## AspisRR322Budget.lean:24 — query_no_openings

```lean
theorem query_no_openings (node : NodeAddress) (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State)) :
    (explicitOpenings σ) ((log.map (Round320.queryEvent node x)).map SEvent.ordinary) = []
```

## AspisRR322Budget.lean:30 — joint_openings

```lean
theorem joint_openings (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings ((jointRun node σ) base n K x) =
      [(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue node σ) base K n 0),
       (indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue node σ) base K n 0)]
```

## AspisRR322Budget.lean:41 — openings_result

```lean
theorem openings_result (r : SRun) (result : Reply) :
    Round71.openings {r with result
```

## AspisRR322Budget.lean:45 — codeAt_openingBudget

```lean
theorem codeAt_openingBudget (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    Round71.OpeningBudget (eval H (codeAt node σ base n seed x h)).2.privateRun
```

## AspisRR322Budget.lean:57 — publishedAt_openingBudget

```lean
theorem publishedAt_openingBudget (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    Round71.OpeningBudget (eval H (publishedCodeAt node σ base n seed x h)).2.privateRun
```

## AspisRR322Budget.lean:63 — callN_sourceBudget

```lean
theorem callN_sourceBudget (node : NodeAddress) (tape : Nat → State) :
    Round71.SourceOpeningBudget (callCodeN node tape)
```

## AspisRR322Classified.lean:20 — joint_log_chained

```lean
theorem joint_log_chained (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x ((jointLog node σ) base n K x)
```

## AspisRR322Classified.lean:49 — joint_structured

```lean
theorem joint_structured (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured (jointRun node σ base n K x)
```

## AspisRR322Classified.lean:78 — empty_tree

```lean
theorem empty_tree (node : NodeAddress) (x : Public) (h : History) :
    Round321.WellFormedTree node x h ⟨[],[],none⟩
```

## AspisRR322Classified.lean:90 — joint_satisfier

```lean
theorem joint_satisfier (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    HonestRunsClassified node (jointCode node σ base n)
```

## AspisRR322Classified.lean:119 — published_classified

```lean
theorem published_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) :
    HonestRunsClassified node (publishedCode node σ base)
```

## AspisRR322Classified.lean:147 — callN_classified

```lean
theorem callN_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18) (tape : Nat → State) :
    HonestRunsClassified node (callCodeN node tape)
```

## AspisRR322Classified.lean:159 — item29_call_classified

```lean
theorem item29_call_classified (tape : Nat → State) :
    HonestRunsClassified item29Node (callCodeN item29Node tape)
```

## AspisRR322Ownership.lean:15 — indexed_ids

```lean
theorem indexed_ids (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ (indexedEvents node σ) b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId
```

## AspisRR322Ownership.lean:32 — joint_ids

```lean
theorem joint_ids (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries ((jointRun node σ) b n H x) id) :
    id = b.instanceId
```

## AspisRR322Ownership.lean:47 — published_ids

```lean
theorem published_ids (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) (id : CommitmentId)
    (carried : Round95.Carries (eval H (publishedCodeAt node σ base n seed x h)).2.privateRun id) :
    id = base.instanceId
```

## AspisRR322Ownership.lean:60 — callN_ids

```lean
theorem callN_ids (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCodeN node tape seed x h)).2.privateRun id) :
    id.attempt = h.replies.length
```

## AspisRR322Ownership.lean:75 — counted_lift

```lean
theorem counted_lift {Tape O R : Type} (H : Bytes → State) (j : Nat)
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : Counted H j (k (eval H P).2)) : Counted H j (seq (lift origin P) k)
```

## AspisRR322Ownership.lean:82 — counted_invoke

```lean
theorem counted_invoke {Tape O : Type} (H : Bytes → State) (j : Nat)
    (code : Public → History → Program Bytes State (JointCall Tape)) (x : Public) (h : History)
    (hlen : h.replies.length = j) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, hh.replies.length = j → Counted H (j+1) (k reply hh)) :
    Counted H j (invoke code x h k)
```

## AspisRR322Ownership.lean:92 — counted_subRun

```lean
theorem counted_subRun {Tape O : Type} (H : Bytes → State) (j : Nat)
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (hlen : h.replies.length = j) (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ inp hh qq, hh.replies.length = j → Counted H j (k (inp,hh,qq))) :
    Counted H j (seq (subRun P h q) k)
```

## AspisRR322Ownership.lean:101 — gameNK_counted

```lean
theorem gameNK_counted {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (hlen : h.replies.length = j) :
    Counted H j (gameNKAt sample code nc pc D d C j xs hs q h acc)
```

## AspisRR322Ownership.lean:127 — counted_index

```lean
theorem counted_index {Tape O : Type} (H : Bytes → State) (P : Trace Tape O)
    (j : Nat) (good : Counted H j P) (i : Nat) (v : Invocation Tape)
    (hit : (run H P).2.2.2[i]? = some v) : v.history.replies.length = j+i
```

## AspisRR322Ownership.lean:144 — genNK_instance_per_call

```lean
theorem genNK_instance_per_call (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    Round95.InstancePerCall (run H (genNK node tape C D d)).2.2.2
```

## AspisRR322Ownership.lean:161 — genNK_honest_runs

```lean
theorem genNK_honest_runs (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    HonestRunsClassified node (callCodeN node tape) ∧
      Round95.InstancePerCall (run H (genNK node tape C D d)).2.2.2
```

## AspisRR322Ownership.lean:170 — item29_genNK_honest_runs

```lean
theorem item29_genNK_honest_runs {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    HonestRunsClassified item29Node (callCodeN item29Node tape) ∧
      Round95.InstancePerCall
        (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2
```

## AspisRR322Paths.lean:28 — fold_append

```lean
theorem fold_append (node : NodeAddress) (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    RoundKS28.fold (childrenNode node) (appendPath p q) v H =
      RoundKS28.fold (childrenNode node) q (RoundKS28.fold (childrenNode node) p v H) H
```

## AspisRR322Paths.lean:38 — trace_append

```lean
theorem trace_append (node : NodeAddress) (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    RoundKS28.trace (childrenNode node) (appendPath p q) v H =
      RoundKS28.trace (childrenNode node) p v H ++
        RoundKS28.trace (childrenNode node) q (RoundKS28.fold (childrenNode node) p v H) H
```

## AspisRR322Paths.lean:49 — build_path

```lean
theorem build_path (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.validAt node x h r id t root i) (member : (j,l) ∈ b.leaves) :
    ∃ slots : List (Fin 2), slots.length = n ∧ l.position = position slots i ∧
      ∃ path : Path slots, RoundKS28.fold (childrenNode node) path (H l.address) H = b.root ∧
        RecordedInputs H (Round321.sharedLog node x h r)
          (fullTrace node H path l.address)
```

## AspisRR322Paths.lean:119 — historical_path

```lean
theorem historical_path (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    (good : Round321.WellFormedTree node x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ n, ∃ path : Path (BinMultiproof.slots n l.position),
      RoundKS28.fold (childrenNode node) path (H l.address) H = l.root ∧
      RecordedInputs H (Round321.sharedLog node x h r)
        (fullTrace node H path l.address)
```

## AspisRR322Provider.lean:17 — events_final

```lean
theorem events_final (node : NodeAddress) (K : Bytes → State) (x : Public)
    (s : Acc) (es : List Event) (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads node x es, q.2 = K q.1) :
    (es.foldl (Round320.eventStep node x) s).table =
      LazyContext.finalTable s.table (allReads node x es)
```

## AspisRR322Provider.lean:37 — providerAt

```lean
theorem providerAt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (cellCount n+75) (codeAt node σ base n)
```

## AspisRR322Provider.lean:60 — published_provider

```lean
theorem published_provider (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (publishedCode node σ base)
```

## AspisRR322Provider.lean:69 — callN_provider

```lean
theorem callN_provider (node : NodeAddress) (tape : Nat → State) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (callCodeN node tape)
```

## AspisRR322Provider.lean:74 — replay_output

```lean
theorem replay_output (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (codeAt node σ base n 0 x h)).2 =
      Round320.replay node x h (eval H (codeAt node σ base n 0 x h)).2.privateRun
```

## AspisRR322Provider.lean:82 — published_replay_output

```lean
theorem published_replay_output (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (x : Public) (h : History) (H : Bytes → State) :
    (eval H (publishedCode node σ base 0 x h)).2 =
      Round320.replay node x h (eval H (publishedCode node σ base 0 x h)).2.privateRun
```

## AspisRR322Provider.lean:95 — callN_law

```lean
theorem callN_law (node : NodeAddress) (tape : Nat → State) :
    ConditionalTableLawFixed (simulator node (runsN node tape)) 1 (callCodeN node tape)
```

## AspisRR322Roots.lean:38 — tree_implies_commit

```lean
theorem tree_implies_commit (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (good : Round321.WellFormedTree node x h r) : WellFormedCommit node x h r
```

## AspisRR322Roots.lean:54 — built_root_read

```lean
theorem built_root_read (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (root : State) (good : Round321.WellFormedTree node x h r)
    (built : Round54.BuiltRoot r root) : RootRead node x h r root
```

## AspisRR322Roots.lean:76 — wellformed_completed

```lean
theorem wellformed_completed (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (good : Round321.WellFormedTree node x h r) : CompletedRootsBody node x h r
```

## AspisRR322Roots.lean:80 — root_read_logged

```lean
theorem root_read_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (root : State) (reader : RootRead node x h r root) :
    ∃ address, (address,root) ∈ Round321.sharedLog node x h r
```

## AspisRR322Roots.lean:92 — valid_result

```lean
theorem valid_result (node : NodeAddress) (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    b.validAt node x h {r with result
```

## AspisRR322Roots.lean:102 — wellformed_result

```lean
theorem wellformed_result (node : NodeAddress) (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round321.WellFormedTree node x h {r with result
```

## AspisRR322Roots.lean:110 — genNK_visit_completed_roots

```lean
theorem genNK_visit_completed_roots (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : Round226.CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    CompletedRootsBody node v.publicInput v.history v.call.privateRun
```
