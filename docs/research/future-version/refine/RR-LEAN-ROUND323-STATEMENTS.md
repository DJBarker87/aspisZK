Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

Full round-323 theorem statements. All declarations are model theorems or model-local helpers, not source refinements. Every hypothesis is explicit below; its classification and discharge are recorded in `RR-LEAN-ROUND323-RECORD.md`.

## accepted_paths

`AspisRR323Accepted.lean:19`. Model helper: acceptance constructs recorded paths at the chosen node function.

```lean
theorem accepted_paths (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
            (fullTrace node H path (leaf p kind pos))
```

## accepted_authentication

`AspisRR323Accepted.lean:59`. Model helper: authenticates a recorded comparison path within the single-pass run.

```lean
theorem accepted_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
            (fullTrace node H path (leaf p kind pos)) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            Round50.RecordedInputs H
              (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
              (fullTrace node H other b) →
            RoundKS28.fold (childrenNode node) other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              RoundKS28.trace (childrenNode node) path (H (leaf p kind pos)) H =
                RoundKS28.trace (childrenNode node) other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q
                (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P))
```

## accepted_reused_authentication

`AspisRR323Authentication.lean:28`. W1 model join: selects the actual indexed accepted submission; derives all paths, completed roots, and saved leaf identities.

```lean
theorem accepted_reused_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (inRange : i < k)
    (accepted : (run H (genNK node tape C D
      (RoundKS14.decision (childrenNode node)))).2.1.subs[i]? = some (inp,true)) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      (BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      ∀ kind, kind < 3 →
      ∀ v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2,
      committedRoot p kind ∈ (Round321.drawn node v.publicInput v.history v.call).roots →
      ∃ done id t rootEvent, ∃ b : TreeBuild 18,
        v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
        b.event = rootEvent ∧ b.root = committedRoot p kind ∧
        b.validAt node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
        ∀ pos, pos < 22 → ∃ j l,
          (j,l) ∈ b.leaves ∧ Round49.Saved v.call.privateRun t l ∧
          l.instanceId = id ∧ l.root = committedRoot p kind ∧
          l.position = index q kind pos ∧ l.address = leaf p kind pos)
```

## item29_accepted_reused_authentication

`AspisRR323Authentication.lean:63`. W1 item-29 model instance: discharges all node conditions. This is not the terminal-arm probability bound.

```lean
theorem item29_accepted_reused_authentication
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (inRange : i < k)
    (accepted : (run H (genNK item29Node tape C D
      (RoundKS14.decision RoundKS14.separatedNode))).2.1.subs[i]? = some (inp,true)) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      (BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))) ∨
      ∀ kind, kind < 3 →
      ∀ v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2,
      committedRoot p kind ∈ (Round321.drawn item29Node v.publicInput v.history v.call).roots →
      ∃ done id t rootEvent, ∃ b : TreeBuild 18,
        v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
        b.event = rootEvent ∧ b.root = committedRoot p kind ∧
        b.validAt item29Node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
        ∀ pos, pos < 22 → ∃ j l,
          (j,l) ∈ b.leaves ∧ Round49.Saved v.call.privateRun t l ∧
          l.instanceId = id ∧ l.root = committedRoot p kind ∧
          l.position = index q kind pos ∧ l.address = leaf p kind pos)
```

## build_leaf_alignment

`AspisRR323Build.lean:25`. Model helper: root-down authentication derives the build height and exact leaf position or collision.

```lean
theorem build_leaf_alignment (node : NodeAddress)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {O : Type} (iv : State) (Q : Nat) (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ q ∈ Round321.sharedLog node x h r, q ∈ view.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (valid : b.validAt node x h r id t root i)
    (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
    (recorded : RecordedInputs H view.1 (fullTrace node H p (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : RoundKS28.fold (childrenNode node) p (H (BinMerkle32Leaf.leafInput tag packed salt)) H = b.root) :
    (n = ss.length ∧ ∃ j l, (j,l) ∈ b.leaves ∧
      l.position = position ss i ∧ l.address = BinMerkle32Leaf.leafInput tag packed salt) ∨
      BinCombinedMerkleCollision.Coll iv Q view
```

## gameNKAt_subs_prefix

`AspisRR323Entry.lean:17`. Model execution helper: the outcome extends the incoming accumulator.

```lean
theorem gameNKAt_subs_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ tail, (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).2.1.subs = acc ++ tail
```

## countedSegmentAt_submission

`AspisRR323Entry.lean:44`. Model execution helper: selected input and verdict are at the indexed submission.

```lean
theorem countedSegmentAt_submission {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ pre tail, pre.length = i ∧
      (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).2.1.subs =
      acc ++ pre ++ (inp, (eval H (AspisR33.HitMass.verifier D d inp)).2) :: tail
```

## campOriginsAt_projection

`AspisRR323Entry.lean:85`. Model execution helper: removes origin bookkeeping at arbitrary decisions.

```lean
theorem campOriginsAt_projection (D : LiteralByteProtocol.Decoder) (d : Decision) (A : RoundKSC2.OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (Round317.campOriginsAt D d A n L h)).1,(eval H (Round317.campOriginsAt D d A n L h)).2.1) =
      eval H (RoundKS2.camp D d (RoundKSC2.eraseAdv A) n L h)
```

## campaign_entry_prefix

`AspisRR323Entry.lean:106`. Model correspondence: same indexed input, verdict and exact ordered prefix; no freshness equivalence is claimed.

```lean
theorem campaign_entry_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (j : Nat) (hj : j < k) :
    ∃ L inp verdict tail,
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[j]? =
        some (L,(inp,verdict)) ∧
      (run H (genNK node tape C D d)).1 = L ++ tail ∧
      (run H (genNK node tape C D d)).2.1.subs[j]? = some (inp,verdict) ∧
      (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial j)).2 = some inp ∧
      L = (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial j)).1 ++
        (eval H (HitMass.verifier D d inp)).1 ∧
      verdict = (eval H (HitMass.verifier D d inp)).2
```

## genNK_verifier_reads

`AspisRR323Join.lean:19`. Model helper: embeds the selected verifier reads in the actual full genNK log.

```lean
theorem genNK_verifier_reads (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp) :
    ∀ entry ∈ (eval H (HitMass.verifier D d inp)).1,
      entry ∈ (eval H (erase (genNK node tape C D d))).1
```

## genNK_accepted_paths

`AspisRR323Join.lean:37`. Model helper: derives accepted paths and records every input in actual genNK.

```lean
theorem genNK_accepted_paths (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1
            (fullTrace node H path (leaf p kind pos))
```

## genNK_accepted_saved_authentication

`AspisRR323Join.lean:68`. Model helper: acceptance discharges the comparison-path input of round 322; the displayed saved root and position equations remain local comparison inputs.

```lean
theorem genNK_accepted_saved_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
      ∀ v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2,
      ∀ t l, Round49.Saved v.call.privateRun t l →
        l.position = index q kind pos → l.root = committedRoot p kind →
        l.address = leaf p kind pos ∨ BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
```

## item29_decision

`AspisRR323Join.lean:100`. Model identity: binary-children item29Node and separatedNode decisions agree definitionally.

```lean
theorem item29_decision : RoundKS14.decision (childrenNode item29Node) =
    RoundKS14.decision RoundKS14.separatedNode
```

## nodes_level

`AspisRR323Node.lean:25`. Model data helper: a node receipt has level below the enclosing build height.

```lean
theorem nodes_level {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId)
    (t : Tree) (i : Nat) (q : NodeReceipt) (member : q ∈ b.nodes k id t i) : q.level < n
```

## nodes_top

`AspisRR323Node.lean:37`. Model helper: a receipt at full build height is its root receipt.

```lean
theorem nodes_top (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId) (t : Tree) (root : State)
    (i : Nat) (valid : b.validAt node x h r id t root i) (q : NodeReceipt)
    (member : q ∈ b.nodes k id t i) (height : q.level+1 = n) :
    b.root = H (nodeAddress node q) ∧ q.index = i
```

## node_checked_height

`AspisRR323Node.lean:58`. Model helper: the checked path fixes the received node receipt height.

```lean
theorem node_checked_height (node : NodeAddress)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {O : Type} (iv : State) (Q : Nat) (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q view)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ q ∈ Round321.sharedLog node x h r, q ∈ view.1)
    {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId) (t : Tree) (root : State)
    (i : Nat) (valid : b.validAt node x h r id t root i)
    (q : NodeReceipt) (member : q ∈ b.nodes k id t i)
    (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
    (recorded : RecordedInputs H view.1 (fullTrace node H p (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : RoundKS28.fold (childrenNode node) p (H (BinMerkle32Leaf.leafInput tag packed salt)) H =
      H (nodeAddress node q)) : q.level+1 = ss.length
```

## gameNKAt_sub_data

`AspisRR323Prefix.lean:17`. Model execution helper: exact submission step, with the chosen decision.

```lean
theorem gameNKAt_sub_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let L := (eval H P).1
    let inp := (eval H P).2
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let v := eval H (AspisR33.HitMass.verifier D d inp)
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1,
      h1.replies⟩
    let rest := run H (gameNKAt sample code nc pc D d (f v.2) j xs hs (q + L.length) h2
      (acc ++ [(inp, v.2)]))
    run H (gameNKAt sample code nc pc D d (.submit P f) j xs hs q h acc) =
      (L ++ (v.1 ++ rest.1), rest.2.1,
        List.replicate L.length VisitTrace.Origin.adversary ++
          (List.replicate v.1.length VisitTrace.Origin.verifier ++ rest.2.2.1),
        rest.2.2.2)
```

## gameNKAt_call_data

`AspisRR323Prefix.lean:41`. Model execution helper: exact honest-call step.

```lean
theorem gameNKAt_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := run H (gameNKAt sample code nc pc D d (f c.2.reply) (j+1) (P.2 :: xs) (P.2 :: hs) q h' acc)
    run H (gameNKAt sample code nc pc D d (.call f) j xs hs q h acc) =
      (P.1 ++ (c.1 ++ rest.1), rest.2.1,
        List.replicate P.1.length VisitTrace.Origin.sampler ++
          (List.replicate c.1.length VisitTrace.Origin.simulator ++ rest.2.2.1),
        ⟨P.2, hx, c.2, rest.1⟩ :: rest.2.2.2)
```

## gameNKAt_ask_data

`AspisRR323Prefix.lean:63`. Model execution helper: exact direct-query step.

```lean
theorem gameNKAt_ask_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (a : Bytes) (f : State → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    run H (gameNKAt sample code nc pc D d (.ask a f) j xs hs q h acc) =
      ((a, H a) :: (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).1,
        (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.1,
        VisitTrace.Origin.adversary :: (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.1,
        (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.2)
```

## countedSegmentAt_verifier_prefix

`AspisRR323Prefix.lean:82`. Model execution helper: the selected prefix and verifier are consecutive in the full run.

```lean
theorem countedSegmentAt_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail, (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).1 =
      (eval H (countedSegmentAt sample code nc pc D d C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D d inp)).1 ++ tail
```

## path_root_read

`AspisRR323Received.lean:26`. Model path helper: a nonempty recorded path has a recorded final root read.

```lean
theorem path_root_read (node : NodeAddress) (H : Bytes → State) (log : List (Bytes × State))
    {ss : List (Fin 2)} (p : Path ss) (v : State) (nonempty : 0 < ss.length)
    (recorded : RecordedInputs H log (RoundKS28.trace (childrenNode node) p v H)) :
    ∃ c : Children, (childrenNode node c,H (childrenNode node c)) ∈ log ∧
      RoundKS28.fold (childrenNode node) p v H = H (childrenNode node c)
```

## genNK_drawn_read

`AspisRR323Received.lean:44`. Model execution helper: each drawn value is a received value in the actual call log.

```lean
theorem genNK_drawn_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    ∃ address, (address,root) ∈ v.call.log
```

## genNK_received_completed

`AspisRR323Received.lean:63`. Model authentication helper: a drawn value that is a checked height-18 root is a completed root outside collision.

```lean
theorem genNK_received_completed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))))
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (tag : Fin 256) (packed salt : Bytes) (slot : Nat)
    (path : Path (BinMultiproof.slots 18 slot))
    (recorded : RecordedInputs H (eval H (erase (genNK node tape C D d))).1
      (fullTrace node H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (fold : RoundKS28.fold (childrenNode node) path
      (H (BinMerkle32Leaf.leafInput tag packed salt)) H = root) :
    Round54.BuiltRoot v.call.privateRun root
```

## genNK_accepted_reused_authentication

`AspisRR323Reused.lean:28`. Model join: at the selected accepted prefix, derives each reused completed build and all checked saved leaves.

```lean
theorem genNK_accepted_reused_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      (BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      ∀ kind, kind < 3 →
      ∀ v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2,
      committedRoot p kind ∈ (Round321.drawn node v.publicInput v.history v.call).roots →
      ∃ done id t rootEvent, ∃ b : TreeBuild 18,
        v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
        b.event = rootEvent ∧ b.root = committedRoot p kind ∧
        b.validAt node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
        ∀ pos, pos < 22 → ∃ j l,
          (j,l) ∈ b.leaves ∧ Round49.Saved v.call.privateRun t l ∧
          l.instanceId = id ∧ l.root = committedRoot p kind ∧
          l.position = index q kind pos ∧ l.address = leaf p kind pos)
```

## item29_node_conditions

`AspisRR323Reused.lean:112`. Model instance: discharges node width, head and binary-children injectivity.

```lean
theorem item29_node_conditions :
    (∀ l r, (item29Node l r).length = 66) ∧
    (∀ l r, Round84.octet (item29Node l r) 0 = 18) ∧
    Function.Injective (childrenNode item29Node)
```
