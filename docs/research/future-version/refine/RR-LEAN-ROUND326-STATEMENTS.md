Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. All declarations below are model bookkeeping or model event/mass helpers. None is the scalar terminal residual probability bound or a complete terminal consumer.

`AspisRR326Reuse.lean:20` — `AspisRR.Round326.leafRead_save`. Projects a node-parametric owning read to a structured honest save.

```lean
theorem leafRead_save (node : NodeAddress) (z : Round56.Observation) (k : Nat)
    (v : Invocation SRun) (event : Nat) (t : Tree) (l : Leaf)
    (atCall : z.2.2.2[k]? = some v) (read : Semantics.LeafRead node z v event t l) :
    Round67.HonestSave z.2.2.2 t l
```

`AspisRR326Reuse.lean:30` — `AspisRR.Round326.accepted_candidate_linkage`. Authenticates the exact completed instance named by the candidate, off the full-log collision.

```lean
theorem accepted_candidate_linkage (node : NodeAddress)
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
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true)
    (z : Round56.Observation) (inputEq : z.2.1.1.forgery = inp)
    (calls : ∀ v ∈ z.2.2.2,
      v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D z p q kind j v)
    (inst : Semantics.Instance v id t (committedRoot p kind))
    (pos : Nat) (bound : pos < 22) :
    ∃ l, Round67.HonestSave z.2.2.2 t l ∧ l.instanceId = id ∧ l.address = leaf p kind pos
```

`AspisRR326Reuse.lean:88` — `AspisRR.Round326.accepted_reuse_charged`. Charges raw semantic reuse for a selected accepted input and an actual call sublist.

```lean
theorem accepted_reuse_charged (node : NodeAddress)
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
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true)
    (z : Round56.Observation) (inputEq : z.2.1.1.forgery = inp)
    (calls : ∀ v ∈ z.2.2.2,
      v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2)
    (reuse : Semantics.Reuse node D z) :
    Round67.DuplicateHonestLeaf z ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
```

`AspisRR326Indexed.lean:30` — `AspisRR.Round326.selected_block_data`. Derives the counted submission input and its verifier verdict from the canonical block split.

```lean
theorem selected_block_data (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial
      (pre.filter KBlk.isSub).length)).2 = some inp ∧
    (eval H (AspisR33.HitMass.verifier D d inp)).2 = ok
```

`AspisRR326Indexed.lean:52` — `AspisRR.Round326.submission_collision_full`. Includes the prefix collision in the full-log collision event at the same Q.

```lean
theorem submission_collision_full (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (hit : Semantics.Collision iv Q (submissionObservation pre L V inp ok)) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d)))
```

`AspisRR326Indexed.lean:71` — `AspisRR.Round326.indexed_reuse_charged`. Charges raw semantic reuse at an actual accepting indexed submission.

```lean
theorem indexed_reuse_charged (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (reuse : Semantics.Reuse node D (submissionObservation pre L V inp true)) :
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
```

`AspisRR326Indexed.lean:96` — `AspisRR.Round326.item29_indexed_reuse_charged`. Discharges the node grammar conditions for the item-29 indexed charge.

```lean
theorem item29_indexed_reuse_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H =
      pre ++ KBlk.sub L inp true V :: post)
    (reuse : Semantics.Reuse item29Node D (submissionObservation pre L V inp true)) :
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))))
```

`AspisRR326Charge.lean:28` — `AspisRR.Round326.observed_reuse_inclusion`. Charges the union over all accepting indexed raw-reuse events.

```lean
theorem observed_reuse_inclusion (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (hit : observedK (Semantics.Reuse node D)
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H)) :
    observedK Round67.DuplicateHonestLeaf
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) ∨
    BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
```

`AspisRR326Charge.lean:49` — `AspisRR.Round326.raw_reuse_mass`. Integrates the raw-reuse charge under the actual genNK law.

```lean
theorem raw_reuse_mass (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q) :
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Semantics.Reuse node D) ≤
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) Round67.DuplicateHonestLeaf +
    lazyMean (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))) emptyTable
      (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0)
```

`AspisRR326Charge.lean:76` — `AspisRR.Round326.item29_raw_reuse_mass`. Specialises the actual-law raw-reuse mass charge to item 29.

```lean
theorem item29_raw_reuse_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q) :
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
      (Semantics.Reuse item29Node D) ≤
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
      Round67.DuplicateHonestLeaf +
    lazyMean (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))) emptyTable
      (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0)
```

`AspisRR326Charge.lean:91` — `AspisRR.Round326.indexed_inclusion`. Removes the raw-reuse alternative from the indexed retained residual inclusion.

```lean
theorem indexed_inclusion (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (hit : Round325.reused node T coins (submissionObservation pre L V inp true)) :
    acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
        (submissionObservation pre L V inp true) ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))
        (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      Semantics.Outside2 node D (submissionObservation pre L V inp true)
```

`AspisRR326Composition.lean:18` — `AspisRR.Round326.indexed_mass_composition`. Composes the indexed retained residual union with coefficient one for collision and duplicate mass.

```lean
theorem indexed_mass_composition (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Round325.reused node T coins) ≤
      observedKMass node tape C D (RoundKS14.decision (childrenNode node))
        (acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins) +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node))
        (Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))) +
      lazyMean (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node)) Round67.DuplicateHonestLeaf +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Semantics.Outside2 node D)
```

`AspisRR326Composition.lean:68` — `AspisRR.Round326.item29_indexed_mass_composition`. Discharges the node grammar conditions for the indexed mass composition.

```lean
theorem item29_indexed_mass_composition {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Round325.reused item29Node T coins) ≤
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins) +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Semantics.TerminalArm item29Node D (RoundKS14.decision RoundKS14.separatedNode)) +
      lazyMean (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        Round67.DuplicateHonestLeaf +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Semantics.Outside2 item29Node D)
```

`AspisRR326Terminal.lean:19` — `AspisRR.Round326.blocksAt_verifiers`. Identifies each canonical verifier block with the chosen decision execution.

```lean
theorem blocksAt_verifiers {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) :
    ∀ b ∈ blocksAt sample code nc pc D d H C j h,
      match b with
      | .sub _ inp ok V => eval H (HitMass.verifier D d inp) = (V,ok)
      | _ => True
```

`AspisRR326Terminal.lean:48` — `AspisRR.Round326.indexed_terminal_replay`. Derives terminal replay acceptance and its exact verifier log at the indexed cut.

```lean
theorem indexed_terminal_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp true V :: post) :
    (Semantics.terminal D d (submissionObservation pre L V inp true)).1 = V ∧
    (Semantics.terminal D d (submissionObservation pre L V inp true)).2.2 = true
```

`AspisRR326Terminal.lean:88` — `AspisRR.Round326.information_or_terminal`. Local same-node known-label/terminal-preimage coverage under consistency and acceptance.

```lean
theorem information_or_terminal (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (H : Bytes → State)
    (consistent : ∀ av ∈ z.1, av.2 = H av.1) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D z p q kind k v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (accepted : z.2.1.2 = true)
    (replayed : (Semantics.terminal D (RoundKS14.decision (childrenNode node)) z).2.2 = true)
    (bound : pos < 22) (read : Semantics.LeafRead node z v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node z.2.2.2 id l.label ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node)) z
```

`AspisRR326Recovery.lean:18` — `AspisRR.Round326.submission_consistent`. Derives prefix consistency from the actual complete oracle execution.

```lean
theorem submission_consistent (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∀ av ∈ (submissionObservation pre L V inp ok).1, av.2 = H av.1
```

`AspisRR326Recovery.lean:33` — `AspisRR.Round326.indexed_information_or_terminal`. Discharges consistency and replay acceptance in actual indexed known-label coverage.

```lean
theorem indexed_information_or_terminal (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node (pre.flatMap KBlk.vis) id l.label ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))
        (submissionObservation pre L V inp true)
```

`AspisRR326Recovery.lean:57` — `AspisRR.Round326.indexed_residual_known_label`. Derives historical knowledge of each such label in the retained indexed residual event.

```lean
theorem indexed_residual_known_label (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node (pre.flatMap KBlk.vis) id l.label
```
