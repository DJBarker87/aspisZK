# Round 155 statement inventory

All declarations below are MODEL mathematics. No emitted-code refinement or real-program security theorem is established. Namespace: AspisRR.Round155; noncomputable section; autoImplicit=false. The source files supply their stated open namespaces. Finite-law helper variables are universally quantified with their declared typeclass instances. All other binders are transcribed below.

## AspisRR155Average.lean

AspisRR155Average.lean:17. MODEL theorem; the full statement is:

```lean
theorem averaged_targets (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (iv : State) :
    AverageMissingTarget (campaigns base D x) D 1 ∧
    AverageCollisionTarget (campaigns base D x) iv (Round89.cellCount 18+1187) 1 ∧
    AverageDuplicateTarget (campaigns base D x) 1 ∧
    AverageOutsideTarget (campaigns base D x) D 1 ∧
    AverageReuseTarget (campaigns base D x) D 1
```

AspisRR155Average.lean:27. MODEL theorem; the full statement is:

```lean
theorem END_average_instantiated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    mean (fun t : Fin 1 => weakMass (erase (campaigns base D x t))) ≤ residualExpression + 5
```

AspisRR155Average.lean:45. MODEL theorem; the full statement is:

```lean
theorem closed_joint_satisfier (D : LiteralByteProtocol.Decoder) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode fixedBase) ∧
    ConditionalTableLawFixed (Round47.simulator (publishedRuns fixedBase)) 1 (publishedCode fixedBase) ∧
    Round71.SourceOpeningBudget (publishedCode fixedBase) ∧
    (∀ H, Round95.HonestRunsClassified (publishedCode fixedBase)
      (run H (campaign fixedBase D fixedPublic)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign fixedBase D fixedPublic))).1 ≤
      Round89.cellCount 18+1187) ∧
    (∀ H, (eval H (erase (campaign fixedBase D fixedPublic))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign fixedBase D fixedPublic) = 1) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign fixedBase D fixedPublic) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign fixedBase D fixedPublic) D 1 ∧
    CollisionTarget (campaign fixedBase D fixedPublic) iv (Round89.cellCount 18+1187) 1 ∧
    DuplicateTarget (campaign fixedBase D fixedPublic) 1 ∧
    OutsideTarget (campaign fixedBase D fixedPublic) D 1 ∧ ReuseTarget (campaign fixedBase D fixedPublic) D 1
```

## AspisRR155Campaign.lean

Ambient declaration (universally quantified where used):

```lean
variable {O R X : Type}
```

AspisRR155Campaign.lean:26. MODEL theorem; the full statement is:

```lean
theorem seq_assoc (P : Trace SRun O) (k : O → Trace SRun R) (l : R → Trace SRun X) :
    seq (seq P k) l = seq P (fun o => seq (k o) l)
```

AspisRR155Campaign.lean:33. MODEL theorem; the full statement is:

```lean
theorem run_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O) :
    run H (lift (Tape := SRun) origin P) =
      ((eval H P).1,(eval H P).2,List.replicate (eval H P).1.length origin,[])
```

AspisRR155Campaign.lean:40. MODEL theorem; the full statement is:

```lean
theorem shape (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) :
    campaign base D x = .ask .sampler [] (fun v =>
      seq (lift .simulator (track (publishedCode base 0 x (sampledHistory v)) (sampledHistory v)))
        (fun rh => .visit x (sampledHistory v) rh.1
          (Round154.Toy.finish (outcome x rh.1)
            (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome x rh.1).forgery))))
```

AspisRR155Campaign.lean:51. MODEL theorem; the full statement is:

```lean
theorem actual (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (H : Bytes → State) :
    let h := sampledHistory (H [])
    let c := (eval H (publishedCode base 0 x h)).2
    let V := AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome x c).forgery
    (run H (campaign base D x)).1 =
      ([],H []) :: (eval H (publishedCode base 0 x h)).1 ++ (eval H V).1 ∧
    (run H (campaign base D x)).2.1.1 = outcome x c ∧
    (run H (campaign base D x)).2.2.2 = [⟨x,h,c,(eval H V).1⟩]
```

AspisRR155Campaign.lean:67. MODEL theorem; the full statement is:

```lean
theorem sampler_count (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H (seq (lift origin P) k) log calls).filter
      (fun f => f.origin = .sampler)).length =
      (if origin = .sampler then (eval H P).1.length else 0) +
      ((Round72.cuts H (k (eval H P).2) (log ++ (eval H P).1) calls).filter
        (fun f => f.origin = .sampler)).length
```

AspisRR155Campaign.lean:83. MODEL theorem; the full statement is:

```lean
theorem finish_sampler (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H (Round154.Toy.finish o P) log calls).filter
      (fun f => f.origin = .sampler)).length = 0
```

AspisRR155Campaign.lean:93. MODEL theorem; the full statement is:

```lean
theorem samplerTotal (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : Round75.samplerReads H (campaign base D x) = 1
```

AspisRR155Campaign.lean:102. MODEL theorem; the full statement is:

```lean
theorem honest (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : Round95.HonestRunsClassified (publishedCode base)
      (run H (campaign base D x)).2.2.2
```

AspisRR155Campaign.lean:109. MODEL theorem; the full statement is:

```lean
theorem budget (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : firstReads emptyTable (eval H (erase (campaign base D x))).1 ≤
      Round89.cellCount 18+1187
```

AspisRR155Campaign.lean:129. MODEL theorem; the full statement is:

```lean
theorem hashBudget (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : (eval H (erase (campaign base D x))).2.1.hashCalls ≤ 0
```

AspisRR155Campaign.lean:134. MODEL theorem; the full statement is:

```lean
theorem saving_le_length (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) :
    Round71.k calls cut id ≤ calls.length
```

AspisRR155Campaign.lean:138. MODEL theorem; the full statement is:

```lean
theorem ownerBound (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign base D x) [] [])[j]? = some cut)
    (_sel : Round110.selector (Round105.prefixOfCut cut) = some s) :
    Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1
```

## AspisRR155Envelope.lean

AspisRR155Envelope.lean:16. MODEL theorem; the full statement is:

```lean
theorem openings_eq (r : SRun) : Round71.openings r = explicitOpenings r.events
```

AspisRR155Envelope.lean:32. MODEL theorem; the full statement is:

```lean
theorem explicit_append (es fs : List SEvent) :
    explicitOpenings (es ++ fs) = explicitOpenings es ++ explicitOpenings fs
```

AspisRR155Envelope.lean:36. MODEL theorem; the full statement is:

```lean
theorem uniform_no_openings (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    explicitOpenings (Round89.uniformEvents base K root n i off) = []
```

AspisRR155Envelope.lean:44. MODEL theorem; the full statement is:

```lean
theorem query_no_openings (x : Public) (log : List (Bytes × State)) :
    explicitOpenings ((log.map (Round87.queryEvent x)).map SEvent.ordinary) = []
```

AspisRR155Envelope.lean:50. MODEL theorem; the full statement is:

```lean
theorem joint_openings (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings (Round89.jointRun base n K x) =
      [Round89.uniformLeaf base 0 (K (Round89.uniformAddress base)) (Round89.uniformValue base K n),
       Round89.uniformLeaf base 1 (K (Round89.uniformAddress base)) (Round89.uniformValue base K n)]
```

AspisRR155Envelope.lean:59. MODEL theorem; the full statement is:

```lean
theorem sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (code base)
```

AspisRR155Envelope.lean:71. MODEL theorem; the full statement is:

```lean
theorem classified (base : Leaf) : Round89.HonestRunsClassified (code base)
```

## AspisRR155FiniteLaw.lean

Ambient declaration (universally quantified where used):

```lean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
```

AspisRR155FiniteLaw.lean:23. MODEL theorem; the full statement is:

```lean
theorem score_flatMap {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → ℚ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum
```

AspisRR155FiniteLaw.lean:29. MODEL theorem; the full statement is:

```lean
theorem score_div (xs : Law O) (f : O → ℚ) (d : ℚ) :
    ((xs.map fun ow => (ow.1,ow.2/d)).map (fun ow => ow.2*f ow.1)).sum =
      ((xs.map (fun ow => ow.2*f ow.1)).sum)/d
```

AspisRR155FiniteLaw.lean:36. MODEL theorem; the full statement is:

```lean
theorem sum_div (xs : List ℚ) (d : ℚ) :
    (xs.map fun q => q/d).sum = xs.sum/d
```

AspisRR155FiniteLaw.lean:42. MODEL theorem; the full statement is:

```lean
theorem outputs_score (P : Program I A O) (tab : Table I A) (f : O → ℚ) :
    ((outputs P tab).map (fun ow => ow.2 * f ow.1)).sum =
      lazyMean P tab (fun r => f r.2)
```

AspisRR155FiniteLaw.lean:64. MODEL theorem; the full statement is:

```lean
theorem outputs_nonnegative (P : Program I A O) (tab : Table I A) :
    ∀ ow ∈ outputs P tab, 0 ≤ ow.2
```

AspisRR155FiniteLaw.lean:78. MODEL theorem; the full statement is:

```lean
theorem outputs_isLaw (P : Program I A O) (tab : Table I A) : IsLaw (outputs P tab)
```

## AspisRR155Published.lean

AspisRR155Published.lean:16. MODEL theorem; the full statement is:

```lean
theorem lengthBytes_size (n : Nat) : (RawTranscriptFrameBytes.lengthBytes n).length = 4
```

AspisRR155Published.lean:18. MODEL theorem; the full statement is:

```lean
theorem payload_size (row : Nat) : (Round87.payload row).length ≤ SelectedTranscriptParams.D
```

AspisRR155Published.lean:52. MODEL theorem; the full statement is:

```lean
theorem publish_replay (n : Nat) (x : Public) (h : History) (r : SRun) :
    publish n x (Round47.replay x h r) =
      Round47.replay x h {r with result := some (proofInput x (rootOf n r))}
```

AspisRR155Published.lean:60. MODEL theorem; the full statement is:

```lean
theorem published_eval (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History)
    (H : Bytes → State) :
    eval H (publishedCodeAt base n seed x h) =
      ((eval H (codeAt base n seed x h)).1,publish n x (eval H (codeAt base n seed x h)).2)
```

AspisRR155Published.lean:69. MODEL theorem; the full statement is:

```lean
theorem published_law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (publishedRuns base)) 1 (publishedCode base)
```

AspisRR155Published.lean:94. MODEL theorem; the full statement is:

```lean
theorem published_provider (base : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode base)
```

AspisRR155Published.lean:102. MODEL theorem; the full statement is:

```lean
theorem published_sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (publishedCode base)
```

AspisRR155Published.lean:108. MODEL theorem; the full statement is:

```lean
theorem valid_result (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : Round50.TreeBuild n) (i : Nat) :
    b.valid x h {r with result := result} id t root i ↔ b.valid x h r id t root i
```

AspisRR155Published.lean:117. MODEL theorem; the full statement is:

```lean
theorem wellformed_result (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round50.WellFormedTree x h {r with result := result} ↔ Round50.WellFormedTree x h r
```

AspisRR155Published.lean:123. MODEL theorem; the full statement is:

```lean
theorem published_classified (base : Leaf) : Round89.HonestRunsClassified (publishedCode base)
```

## AspisRR155ReplayLaw.lean

AspisRR155ReplayLaw.lean:16. MODEL theorem; the full statement is:

```lean
theorem outputs_witness {I A O : Type} [DecidableEq I] [Fintype A] [Inhabited A]
    (P : Program I A O) (tab : Table I A) (ow : O × ℚ) (mem : ow ∈ outputs P tab) :
    ∃ H : I → A, (∀ a v, tab a = some v → H a = v) ∧ (eval H P).2 = ow.1
```

AspisRR155ReplayLaw.lean:48. MODEL theorem; the full statement is:

```lean
theorem replay_output (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (codeAt base n 0 x h)).2 =
      Round47.replay x h (eval H (codeAt base n 0 x h)).2.privateRun
```

AspisRR155ReplayLaw.lean:58. MODEL theorem; the full statement is:

```lean
theorem lawAt (base : Leaf) (n : Nat) :
    ConditionalTableLawFixed (Round47.simulator (runsAt base n)) 1 (codeAt base n)
```

AspisRR155ReplayLaw.lean:79. MODEL theorem; the full statement is:

```lean
theorem reads_final (K : Bytes → State) (s : Acc) (rs : List (Bytes × State))
    (agree : TableAgrees K s.table) (consistent : ∀ q ∈ rs, q.2 = K q.1) :
    (rs.foldl readOne s).table = LazyContext.finalTable s.table rs
```

AspisRR155ReplayLaw.lean:108. MODEL theorem; the full statement is:

```lean
theorem events_final (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads x es, q.2 = K q.1) :
    (es.foldl (PVSim.Round23.step x) s).table = LazyContext.finalTable s.table (allReads x es)
```

AspisRR155ReplayLaw.lean:126. MODEL theorem; the full statement is:

```lean
theorem providerAt (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (Round89.cellCount n+75) (codeAt base n)
```

AspisRR155ReplayLaw.lean:151. MODEL theorem; the full statement is:

```lean
theorem law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (runs base)) 1 (code base)
```

AspisRR155ReplayLaw.lean:154. MODEL theorem; the full statement is:

```lean
theorem provider (base : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (code base)
```

## AspisRR155Satisfier.lean

AspisRR155Satisfier.lean:15. MODEL theorem; the full statement is:

```lean
theorem joint_satisfier (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode base) ∧
    ConditionalTableLawFixed (Round47.simulator (publishedRuns base)) 1 (publishedCode base) ∧
    Round71.SourceOpeningBudget (publishedCode base) ∧
    (∀ H, Round95.HonestRunsClassified (publishedCode base) (run H (campaign base D x)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign base D x))).1 ≤ Round89.cellCount 18+1187) ∧
    (∀ H, (eval H (erase (campaign base D x))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign base D x) = 1) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign base D x) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign base D x) D 1 ∧
    CollisionTarget (campaign base D x) iv (Round89.cellCount 18+1187) 1 ∧
    DuplicateTarget (campaign base D x) 1 ∧ OutsideTarget (campaign base D x) D 1 ∧
    ReuseTarget (campaign base D x) D 1
```

AspisRR155Satisfier.lean:35. MODEL theorem; the full statement is:

```lean
theorem forgery_fields (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) :
    (eval H (erase (campaign base D x))).2.1.forgery.statement = x ∧
    (eval H (erase (campaign base D x))).2.1.forgery.stored = []
```

AspisRR155Satisfier.lean:42. MODEL theorem; the full statement is:

```lean
theorem rejected (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : (eval H (erase (campaign base D x))).2.2 ≠ true
```

AspisRR155Satisfier.lean:56. MODEL theorem; the full statement is:

```lean
theorem not_new (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : ¬ NewStatement (eval H (erase (campaign base D x)))
```

AspisRR155Satisfier.lean:67. MODEL theorem; the full statement is:

```lean
theorem evaluated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign base D x)) = 0 ∧
    lazyMean (erase (campaign base D x)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign base D x)))) = 0 ∧
    mass (campaign base D x) (reused (campaign base D x) coins) = 0 ∧
    mass (campaign base D x)
      (Round117.acceptedResidual D iv (Round89.cellCount 18+1187) (campaign base D x) coins) = 0
```

AspisRR155Satisfier.lean:111. MODEL theorem; the full statement is:

```lean
theorem residual_positive : 0 < residualExpression
```

AspisRR155Satisfier.lean:117. MODEL theorem; the full statement is:

```lean
theorem END_instantiated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign base D x)) ≤ residualExpression + 5
```

## AspisRR155Saving.lean

AspisRR155Saving.lean:13. MODEL theorem; the full statement is:

```lean
theorem step_save_preserves (x : Public) (s : Acc) (e : Event) (l : Leaf)
    (saved : l.saved ∈ s.tr) : l.saved ∈ (PVSim.Round23.step x s e).tr
```

AspisRR155Saving.lean:23. MODEL theorem; the full statement is:

```lean
theorem events_save_preserves (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (saved : l.saved ∈ s.tr) : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr
```

AspisRR155Saving.lean:29. MODEL theorem; the full statement is:

```lean
theorem event_save_present (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (saved : .save l ∈ es) : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr
```

AspisRR155Saving.lean:39. MODEL theorem; the full statement is:

```lean
theorem saved_trace (x : Public) (h : History) (r : SRun) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : l.saved ∈ Round47.trace x h (Round47.replay x h r)
```

AspisRR155Saving.lean:45. MODEL theorem; the full statement is:

```lean
theorem singleton_saving (x : Public) (h : History) (r : SRun) (after : List (Bytes × State))
    (t : Tree) (l : Leaf) (saved : Round49.Saved r t l) :
    Round71.k [⟨x,h,Round47.replay x h r,after⟩] 1 l.instanceId = 1
```

AspisRR155Saving.lean:62. MODEL theorem; the full statement is:

```lean
theorem actual_saving_count (base : Leaf) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round71.k (run H (campaign base D fixedPublic)).2.2.2 1 base.instanceId = 1
```

## AspisRR155SourceShape.lean

AspisRR155SourceShape.lean:13. MODEL theorem; the full statement is:

```lean
theorem rootOf_joint (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public) :
    rootOf n (Round89.jointRun base n H x) = Round89.uniformValue base H n
```

AspisRR155SourceShape.lean:17. MODEL theorem; the full statement is:

```lean
theorem source_eval (base : Leaf) (n : Nat) (seed : Fin 1) (H : Bytes → State)
    (x : Public) (pub : Round84.SourcePublic x) (h : History) :
    eval H (publishedCodeAt base n seed x h) =
      (Round89.jointLog base n H x,
       Round47.replay x h {Round89.jointRun base n H x with
         result := some (proofInput x (Round89.uniformValue base H n))})
```

AspisRR155SourceShape.lean:27. MODEL theorem; the full statement is:

```lean
theorem published_fields (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let call := (eval H (publishedCode base 0 x h)).2
    call.reply = some (proofInput x (rootOf 18 (eval H (code base 0 x h)).2.privateRun)) ∧
    (call.reply.getD (proofInput x (fun _ => 0))).statement = x ∧
    (call.reply.getD (proofInput x (fun _ => 0))).stored = []
```

AspisRR155SourceShape.lean:37. MODEL theorem; the full statement is:

```lean
theorem source_shape (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public)
    (pub : Round84.SourcePublic x) (h : History) (agree : TableAgrees H h.table) :
    let call := (eval H (publishedCodeAt base n 0 x h)).2
    let root := Round89.uniformValue base H n
    let l := Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root
    let m := Round89.uniformLeaf base 1 (H (Round89.uniformAddress base)) root
    call.reply = some (proofInput x root) ∧
    call.privateRun.eventAt (Round89.cellCount n) = some (.treeBuilt base.instanceId .C1 n
      (Round89.uniformBuild base H root n 0 0).event root) ∧
    Round49.Saved call.privateRun .C1 l ∧
    Round71.openings call.privateRun = [l,m] ∧
    call.log = Round89.jointLog base n H x
```

## AspisRR155Witness.lean

AspisRR155Witness.lean:17. MODEL theorem; the full statement is:

```lean
theorem fixed_public_source : Round84.SourcePublic fixedPublic
```

AspisRR155Witness.lean:19. MODEL theorem; the full statement is:

```lean
theorem sampled_agrees (H : Bytes → State) : TableAgrees H (sampledHistory (H [])).table
```

AspisRR155Witness.lean:27. MODEL theorem; the full statement is:

```lean
theorem actual_source_call (base : Leaf) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let x := fixedPublic
    let root := Round89.uniformValue base H 18
    let l := Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root
    let m := Round89.uniformLeaf base 1 (H (Round89.uniformAddress base)) root
    ∃ v : Invocation SRun,
      (run H (campaign base D x)).2.2.2 = [v] ∧
      v.call.reply = some (proofInput x root) ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt base.instanceId .C1 18
        (Round89.uniformBuild base H root 18 0 0).event root) ∧
      Round49.Saved v.call.privateRun .C1 l ∧
      Round71.openings v.call.privateRun = [l,m] ∧
      v.call.log = Round89.jointLog base 18 H x ∧
      (run H (campaign base D x)).1 = ([],H []) :: v.call.log ++ v.after
```

AspisRR155Witness.lean:52. MODEL theorem; the full statement is:

```lean
theorem count18 : Round89.cellCount 18 = 524287
```

AspisRR155Witness.lean:58. MODEL theorem; the full statement is:

```lean
theorem honest_issued_length (base : Leaf) (H : Bytes → State) :
    (eval H (publishedCode base 0 fixedPublic (sampledHistory (H [])))).1.length = 524362
```
