Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

Complete new statements in namespace `AspisRR.Round331`. All are model helpers. Definitions and proofs are in the referenced sources. The final two fixture corollaries retain the fixed EMPTY public-input transcript-fixture scope.

`AspisRR331Chronology.lean:25` — `campaign_visit_decomposition`

Generic in the honest sampler: yes. Named code hypothesis: ChronologicalProviderFixed; actual invocation membership. Fixture satisfier: Round322.callN_provider. No sampler property.

```lean
theorem campaign_visit_decomposition {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    (run H (campaign sample code nc pc D decision C)).1 =
      v.history.log ++ v.call.log ++ v.after
```

`AspisRR331Chronology.lean:39` — `campaign_visit_chained`

Generic in the honest sampler: yes. Named code hypotheses: ChronologicalProviderFixed and TranscriptChained; actual invocation membership. Fixture satisfiers: Round322.callN_provider and (Round322.callN_classified node width head tape).1.2. No sampler property.

```lean
theorem campaign_visit_chained {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    LogTranscriptChained v.publicInput v.call.log
```

`AspisRR331Chronology.lean:63` — `campaign_inside_challenge_binding`

Generic in the honest sampler: yes. Named code hypotheses as above; full-log read budget; actual call and local challenge read; actual selected-chain receipt. No collision exclusion is assumed: collision is a conclusion alternative. No sampler property.

```lean
theorem campaign_inside_challenge_binding {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2)
    (x : Public) (root : State) (payload : Nat → Bytes)
    (d : Fin 8) (j idx : Nat) (state answer : State)
    (selectedChain : ChainAt x (run H (campaign sample code nc pc D decision C)).1
      root payload (64+d.val) j state)
    (inside : v.call.log[idx]? = some (Fixed.challengeInput state,answer)) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample code nc pc D decision C)))
```

`AspisRR331Chronology.lean:100` — `genNK_inside_challenge_binding`

Generic in the honest sampler: no (fixture corollary). Fixture facts: callN_provider and callN_classified node width head tape, both universal over public inputs and histories. No sampleN/fixedPublic fact is used.

```lean
theorem genNK_inside_challenge_binding (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (x : Public) (root : State) (payload : Nat → Bytes)
    (d : Fin 8) (j idx : Nat) (state answer : State)
    (selectedChain : ChainAt x (run H (genNK node tape C D decision)).1
      root payload (64+d.val) j state)
    (inside : v.call.log[idx]? = some (Fixed.challengeInput state,answer)) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D decision)))
```

`AspisRR331Boundary.lean:55` — `submissionTraceAt_roots`

Generic in the honest sampler: yes. No sampler or code property. All arguments are source/evaluator parameters. Applies to every submission index, including out-of-range indices.

```lean
theorem submissionTraceAt_roots {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (i : Nat) (H : Bytes → State) :
    (run H (submissionTraceAt sample code nc pc D decision fallback C j xs hs q h i)).2.2.2.flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) =
      submissionRoots node (blocksAt sample code nc pc D decision H C j h) i
```

`AspisRR331Boundary.lean:82` — `submissionTraceAt_counted`

Generic in the honest sampler: yes. Only the counted compiler reaching the displayed input; a local boundary-selection receipt. No sampler/code property.

```lean
theorem submissionTraceAt_counted {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (present : (eval H (countedSegmentAt sample code nc pc D decision C j h i)).2 = some inp) :
    let T := submissionTraceAt sample code nc pc D decision fallback C j xs hs q h i
    (run H T).1 = (eval H (countedSegmentAt sample code nc pc D decision C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D decision inp)).1 ∧
    (run H T).2.1.1.forgery = inp ∧
    (run H T).2.1.2 = (eval H (AspisR33.HitMass.verifier D decision inp)).2
```

`AspisRR331Boundary.lean:125` — `submissionRoots_selected`

Generic in the honest sampler: yes. List identity; independent of any execution or sampler. The displayed block selects the index.

```lean
theorem submissionRoots_selected (node : NodeAddress) (pre post : List KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool) :
    submissionRoots node (pre ++ .sub L inp ok V :: post) (pre.filter KBlk.isSub).length =
      (pre.flatMap KBlk.vis).flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots)
```

`AspisRR331Boundary.lean:138` — `selected_submission_boundary`

Generic in the honest sampler: yes. Only the displayed selected canonical block equation. No sampler/code property and no equality identifying an observer is assumed.

```lean
theorem selected_submission_boundary {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    (run H T).1 = pre.flatMap KBlk.log ++ L ++ V ∧
    (run H T).2.1.1.forgery = inp ∧ (run H T).2.1.2 = ok ∧
    Round321.own node T (eval H (erase T)) =
      (pre.flatMap KBlk.vis).flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots)
```

`AspisRR331Chain.lean:19` — `recorded_first_chain`

Generic in the honest sampler: yes. Full-log read budget, existing collision complement, canonical producer receipts and phase bound n <= 88. Applies to every trace, so is independent of sampler and call code.

```lean
theorem recorded_first_chain {O : Type} (T : Trace SRun O) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase T)))
    (x : Public) (root : State) (payload : Nat → Bytes) (n : Nat) (bound : n ≤ 88)
    (recorded : BuildRecorded H (run H T).1 x root payload n) :
    ChainAt x (run H T).1 root payload n
      (firstIdx (buildAddress H x root payload n) (run H T).1)
      (buildState H x root payload n)
```

`AspisRR331Chain.lean:61` — `chain_initial_target_before_cut`

Generic in the honest sampler: yes. Actual indexed cut and actual ChainAt with its endpoint before the cut. The parsed C1 target is constructed. Applies to every trace; no sampler/code property.

```lean
theorem chain_initial_target_before_cut {O : Type} (T : Trace SRun O)
    (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T [] [])[i]? = some f)
    (x : Public) (root : State) (payload : Nat → Bytes) (n j : Nat) (state : State)
    (chain : ChainAt x (run H T).1 root payload n j state) (earlier : j < i) :
    ∃ answer, (Fixed.semanticStartAddress x root,answer) ∈ f.beforeLog ∧
      BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress x root) = some root
```

`AspisRR331Chain.lean:80` — `campaign_inside_recorded_binding`

Generic in the honest sampler: yes. Named code hypotheses ChronologicalProviderFixed and TranscriptChained; full-log read budget; actual cut/call; inside-call interval; canonical producer receipts and challenge-address identification. The collision event is a conclusion alternative.

```lean
theorem campaign_inside_recorded_binding {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2)
    (started : v.history.log.length ≤ i)
    (unfinished : i < v.history.log.length + v.call.log.length)
    (x : Public) (root : State) (payload : Nat → Bytes) (d : Fin 8)
    (recorded : BuildRecorded H (run H (campaign sample code nc pc D decision C)).1
      x root payload (64+d.val))
    (address : f.address = Fixed.challengeInput (buildState H x root payload (64+d.val))) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample code nc pc D decision C)))
```

`AspisRR331Selected.lean:21` — `selected_submission_own`

Generic in the honest sampler: yes. Only the displayed selected canonical block equation. No sampler/code property. The stopped source trace is constructed, not supplied.

```lean
theorem selected_submission_own {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    Round321.own node T (Semantics.view (submissionObservation pre L V inp ok)) =
      Round329.entryRoots node (submissionObservation pre L V inp ok)
```

`AspisRR331Selected.lean:47` — `selected_submission_reused_iff`

Generic in the honest sampler: yes. Only the displayed selected canonical block equation. Identifies two existing reuse predicates; no new event, provider or law assumption.

```lean
theorem selected_submission_reused_iff {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) (coins : HonestIdeal.Coins) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    Round325.reused node T coins (submissionObservation pre L V inp ok) ↔
      Round329.entryReused node coins (submissionObservation pre L V inp ok)
```

`AspisRR331Selected.lean:71` — `selected_inside_collision`

Generic in the honest sampler: yes. Named code properties as above; displayed selected block, existing NewStatement clause at that occurrence, full-log read budget, actual cut, owner membership in preceding calls, inside-call interval and canonical challenge receipts. These are local event/case antecedents, not campaign restrictions.

```lean
theorem selected_inside_collision {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code) (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post)
    (fresh : NewStatement (Semantics.view (submissionObservation pre L V inp ok)))
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (owner : v ∈ pre.flatMap KBlk.vis)
    (started : v.history.log.length ≤ i)
    (unfinished : i < v.history.log.length + v.call.log.length)
    (root : State) (payload : Nat → Bytes) (d : Fin 8)
    (recorded : BuildRecorded H (run H (campaign sample code nc pc D decision C)).1
      inp.statement root payload (64+d.val))
    (address : f.address = Fixed.challengeInput (buildState H inp.statement root payload (64+d.val))) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample code nc pc D decision C)))
```

`AspisRR331Selected.lean:107` — `genNK_selected_submission_own`

Generic in the honest sampler: no (fixture corollary). Only definitional specialization to Round196.sampleN and callCodeN; no fixture property, including fixedPublic, is used.

```lean
theorem genNK_selected_submission_own (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D decision H = pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D decision fallback C 0 [] [] 0 Round168.Fixed.initial
      (pre.filter KBlk.isSub).length
    (run H T).1 = (submissionObservation pre L V inp ok).1 ∧
    (run H T).2.1.1.forgery = inp ∧ (run H T).2.1.2 = ok ∧
    Round321.own node T (Semantics.view (submissionObservation pre L V inp ok)) =
      Round329.entryRoots node (submissionObservation pre L V inp ok)
```
