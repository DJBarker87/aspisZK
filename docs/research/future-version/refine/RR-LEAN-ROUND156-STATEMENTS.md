# Round 156 statement inventory

All statements are MODEL mathematics in namespace AspisRR.Round156, in a noncomputable section with autoImplicit=false. There are no ambient variable binders. The source open declarations resolve abbreviations. No emitted-code refinement or real-program security claim is made. Every hypothesis is transcribed below.

## AspisRR156Budgets.lean

AspisRR156Budgets.lean:13. MODEL theorem. Full statement:

```lean
theorem histories_agree (H : Bytes → State) :
    TableAgrees H (firstHistory H).table ∧ TableAgrees H (nextHistory H).table
```

AspisRR156Budgets.lean:19. MODEL theorem. Full statement:

```lean
theorem budget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264
```

AspisRR156Budgets.lean:33. MODEL theorem. Full statement:

```lean
theorem samplerTotal (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign D) = 2
```

AspisRR156Budgets.lean:47. MODEL theorem. Full statement:

```lean
theorem ownerBound (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1
```

AspisRR156Budgets.lean:67. MODEL theorem. Full statement:

```lean
theorem hashBudget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign D))).2.1.hashCalls ∧
    (eval H (erase (campaign D))).2.1.hashCalls ≤ 1
```

## AspisRR156Campaign.lean

AspisRR156Campaign.lean:32. MODEL theorem. Full statement:

```lean
theorem shape (D : LiteralByteProtocol.Decoder) :
    campaign D = .ask .sampler [] fun v =>
      seq (lift .simulator (track (code 0 Round155.fixedPublic (Round155.sampledHistory v))
        (Round155.sampledHistory v))) fun rh =>
        .visit Round155.fixedPublic (Round155.sampledHistory v) rh.1
          (.ask .sampler [] fun w =>
            seq (lift .simulator (track (code 0 Round155.fixedPublic (secondHistory rh w))
              (secondHistory rh w))) fun sh =>
              .visit Round155.fixedPublic (secondHistory rh w) sh.1
                (.ask .adversary probe fun _ =>
                  Round154.Toy.finish (outcome sh.1)
                    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome sh.1).forgery)))
```

AspisRR156Campaign.lean:49. MODEL theorem. Full statement:

```lean
theorem actual (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).1 =
      ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal D H)).1 ∧
    (run H (campaign D)).2.1.1 = outcome (secondTrack H).2.1 ∧
    (run H (campaign D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        ([],H []) :: (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal D H)).1⟩]
```

AspisRR156Campaign.lean:67. MODEL theorem. Full statement:

```lean
theorem ledger_lengths (H : Bytes → State) :
    (firstHistory H).replies.length = 0 ∧ (nextHistory H).replies.length = 1
```

AspisRR156Campaign.lean:72. MODEL theorem. Full statement:

```lean
theorem honest (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified code (run H (campaign D)).2.2.2
```

AspisRR156Campaign.lean:99. MODEL theorem. Full statement:

```lean
theorem hash_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.1.hashCalls = 1
```

AspisRR156Campaign.lean:104. MODEL theorem. Full statement:

```lean
theorem two_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).2.2.2.length = 2
```

## AspisRR156Code.lean

AspisRR156Code.lean:25. MODEL theorem. Full statement:

```lean
theorem provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) code
```

AspisRR156Code.lean:28. MODEL theorem. Full statement:

```lean
theorem law : ConditionalTableLawFixed (Round47.simulator runs) 1 code
```

AspisRR156Code.lean:35. MODEL theorem. Full statement:

```lean
theorem sourceBudget : Round71.SourceOpeningBudget code
```

AspisRR156Code.lean:38. MODEL theorem. Full statement:

```lean
theorem classified : Round89.HonestRunsClassified code
```

AspisRR156Code.lean:52. MODEL theorem. Full statement:

```lean
theorem uniform_ids (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ Round89.uniformEvents b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId
```

AspisRR156Code.lean:69. MODEL theorem. Full statement:

```lean
theorem joint_ids (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries (Round89.jointRun b n H x) id) :
    id = b.instanceId
```

AspisRR156Code.lean:82. MODEL theorem. Full statement:

```lean
theorem code_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (code 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length
```

AspisRR156Code.lean:92. MODEL theorem. Full statement:

```lean
theorem base_salts_distinct : (base 0).salt ≠ (base 1).salt
```

## AspisRR156End.lean

AspisRR156End.lean:16. MODEL theorem. Full statement:

```lean
theorem RR_end_one (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

## AspisRR156K.lean

AspisRR156K.lean:14. MODEL theorem. Full statement:

```lean
theorem instance_alone_counterexample (x : Public) (l : Leaf) :
    Round95.InstancePerCall [Round67.observer x l,Round67.observer x l] ∧
    Round71.k [Round67.observer x l,Round67.observer x l] 2 l.instanceId = 2
```

AspisRR156K.lean:43. MODEL theorem. Full statement:

```lean
theorem trace_save_carries (v : Invocation SRun) (id : CommitmentId) (root label : State)
    (pos : Nat) (structured : Round68.RunSavesStructured v.call.privateRun)
    (saved : .save id root pos label ∈ Round47.trace v.publicInput v.history v.call) :
    Round95.Carries v.call.privateRun id
```

AspisRR156K.lean:60. MODEL theorem. Full statement:

```lean
theorem k_le_one (calls : List (Invocation SRun))
    (fresh : Round95.InstancePerCall calls)
    (structured : ∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun)
    (cut : Nat) (id : CommitmentId) : Round71.k calls cut id ≤ 1
```

AspisRR156K.lean:89. MODEL theorem. Full statement:

```lean
theorem instance_prefix (calls tail : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (calls ++ tail)) : Round95.InstancePerCall calls
```

## AspisRR156Satisfier.lean

AspisRR156Satisfier.lean:14. MODEL theorem. Full statement:

```lean
theorem joint_satisfier (D : LiteralByteProtocol.Decoder) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) code ∧
    ConditionalTableLawFixed (Round47.simulator runs) 1 code ∧
    Round71.SourceOpeningBudget code ∧
    (∀ H, Round95.HonestRunsClassified code (run H (campaign D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase (campaign D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (campaign D) = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign D) D 1 ∧ CollisionTarget (campaign D) iv (2*Round89.cellCount 18+1264) 1 ∧
    DuplicateTarget (campaign D) 1 ∧ OutsideTarget (campaign D) D 1 ∧ ReuseTarget (campaign D) D 1
```

AspisRR156Satisfier.lean:35. MODEL theorem. Full statement:

```lean
theorem residual_positive : 0 < residualExpression
```

AspisRR156Satisfier.lean:41. MODEL theorem. Full statement:

```lean
theorem END_instantiated (D : LiteralByteProtocol.Decoder) (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D)) ≤
      lazyMean (erase (campaign D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D)))) + residualExpression + 5
```

## AspisRR156Witness.lean

AspisRR156Witness.lean:17. MODEL theorem. Full statement:

```lean
theorem tracked_calls (H : Bytes → State) :
    (firstTrack H).2.1 = (eval H (Round155.publishedCode (base 0) 0 Round155.fixedPublic (firstHistory H))).2 ∧
    (secondTrack H).2.1 = (eval H (Round155.publishedCode (base 1) 0 Round155.fixedPublic (nextHistory H))).2
```

AspisRR156Witness.lean:22. MODEL theorem. Full statement:

```lean
theorem call_saves (H : Bytes → State) :
    Round49.Saved (firstTrack H).2.1.privateRun .C1 (leaf H 0 0) ∧
    Round49.Saved (firstTrack H).2.1.privateRun .C1 (leaf H 0 1) ∧
    Round49.Saved (secondTrack H).2.1.privateRun .C1 (leaf H 1 0)
```

AspisRR156Witness.lean:40. MODEL theorem. Full statement:

```lean
theorem nonvacuous (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ v w : Invocation SRun,
      (run H (campaign D)).2.2.2 = [v,w] ∧
      Round95.Carries v.call.privateRun (base 0).instanceId ∧
      Round95.Carries w.call.privateRun (base 1).instanceId ∧
      (base 0).instanceId.attempt ≠ (base 1).instanceId.attempt ∧
      Round49.Saved v.call.privateRun .C1 (leaf H 0 0) ∧
      Round49.Saved w.call.privateRun .C1 (leaf H 1 0) ∧
      (leaf H 0 0).salt ≠ (leaf H 1 0).salt ∧ probe = (leaf H 0 0).address
```

AspisRR156Witness.lean:55. MODEL theorem. Full statement:

```lean
theorem duplicate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round67.DuplicateHonestLeaf (run H (campaign D))
```

AspisRR156Witness.lean:67. MODEL theorem. Full statement:

```lean
theorem duplicate_mass (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign D) Round67.DuplicateHonestLeaf = 1
```

AspisRR156Witness.lean:78. MODEL theorem. Full statement:

```lean
theorem duplicate_target_iff (D : LiteralByteProtocol.Decoder) (eps : ℚ) :
    Round154.DuplicateTarget (campaign D) eps ↔ 1 ≤ eps
```

