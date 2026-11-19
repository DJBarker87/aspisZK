Full statements for Round 165. All results are model mathematics.
The namespaces and source locations below identify the new variants; earlier declarations retain their statements.

## AspisRR.Round165.accepted_missing_arms

`lean/refine/AspisRR165Accepted.lean:34`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_missing_arms (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    AcceptedMissing D z ↔
      (z.2.1.2 = true ∧ Round56.MissingLabelSHA D z) ∨ Round164.TerminalArm D z
```

## AspisRR.Round165.residual_eq

`lean/refine/AspisRR165Accepted.lean:55`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem residual_eq (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    acceptedResidual D iv Q T coins = Round117.acceptedResidual D iv Q T coins
```

## AspisRR.Round165.reused_inclusion

`lean/refine/AspisRR165Accepted.lean:68`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem reused_inclusion (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) (a : reused T coins z) :
    Round117.acceptedResidual D iv Q T coins z ∨ AcceptedMissing D z ∨
      Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round80.Outside2 D z ∨ Round162.AcceptedReuse D z
```

## AspisRR.Round165.terminal_included

`lean/refine/AspisRR165Accepted.lean:87`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem terminal_included (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : Round164.TerminalArm D z) :
    AcceptedMissing D z ∧ ∃ id, Round133.HiddenLabelQuery (Round133.terminalReads D z)
      (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id)
```

## AspisRR.Round165.RR_end_average_collision_duplicate_reuse

`lean/refine/AspisRR165Average.lean:18`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_average_collision_duplicate_reuse {Tape : Type} [Fintype Tape] [Nonempty Tape] (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t H, (eval H (erase (T t))).2.1.hashCalls ≤ Q_H) →
    (∀ t H, Round75.samplerReads H (T t) = Q_S) →
    AverageAcceptedMissingTarget T D eps_missing → AverageOutsideTarget T D eps_outside →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```

## AspisRR.Round165.TerminalOnly.Round119.accepted_residual_bound

`lean/refine/AspisRR165Bound.lean:16`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_residual_bound (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22)
```

## AspisRR.Round165.TerminalOnly.Round110.earliest_chosen_coverage

`lean/refine/AspisRR165Coverage.lean:18`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem earliest_chosen_coverage (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        selector (Round105.prefixOfCut f) = some chosen ∧
        (eval H (selectProgram j T)).2 = some chosen ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        chosen.block = d ∧
        Eligible' (Round105.prefixOfCut f) chosen ∧
          (chosen.root = committedRoot p chosen.kind.val ∧
           Round69.openedPositions f.beforeCalls f.beforeCalls.length chosen.owner.2.1 =
             Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1 ∧
           (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length chosen.owner.2.1
             (index q chosen.kind.val pos.val)) ∧
           Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
           Round96.rawChoice q ⊆ Round73.opened f (chosen.owner.2.1,chosen.kind.val) ∧
           Round73.opened f (chosen.owner.2.1,chosen.kind.val) =
             Round70.pullback chosen.kind.val
               (Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1) ∧
           (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
             264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1)
```

## AspisRR.Round165.TerminalOnly.Round103.earliest_attachment

`lean/refine/AspisRR165Earliest.lean:21`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem earliest_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        decodeRootAt f.beforeLog f.address d.val kind = some (committedRoot p kind) ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        (∃ w, f.beforeCalls[s.1]? = some w ∧
          Round56.Instance w s.2.1 s.2.2 (committedRoot p kind)) ∧
        Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
          Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
        (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
        (Round73.opened f (s.2.1,kind)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1
```

## AspisRR.Round165.reused_mass_composition

`lean/refine/AspisRR165End.lean:22`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem reused_mass_composition (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (Round154.reused T coins) ≤
      mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (AcceptedMissing D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D)
```

## AspisRR.Round165.RR_end_one_collision_charged

`lean/refine/AspisRR165End.lean:56`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_one_collision_charged (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_duplicate eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    AcceptedMissingTarget T D eps_missing →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + eps_duplicate + eps_outside
```

## AspisRR.Round165.RR_end_one_collision_duplicate_reuse

`lean/refine/AspisRR165End.lean:92`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_one_collision_duplicate_reuse (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    AcceptedMissingTarget T D eps_missing →
    Round160.FreshSaltInventory T N address coord → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```

## AspisRR.Round165.TerminalOnly.Round116.accepted_E_inclusion

`lean/refine/AspisRR165Inclusion.lean:29`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_E_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E_j iv Q H T j
```

## AspisRR.Round165.TerminalOnly.Round115.accepted_E_double_prime_inclusion

`lean/refine/AspisRR165Origin.lean:19`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_E_double_prime_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E''_j iv Q H T j
```

## AspisRR.Round165.TerminalOnly.Round96.candidate_positions

`lean/refine/AspisRR165Positions.lean:20`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem candidate_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∀ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) → Covered' z q kind id
```

## AspisRR.Round165.TerminalOnly.Round110.earliest_prefix_attachment

`lean/refine/AspisRR165Prefix.lean:20`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem earliest_prefix_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection)
        (chosen : Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        (eval H (prefixProgram j T [] [])).2 = some (prefixOfCut f) ∧
        selectorFor (prefixOfCut f) d kind = some (committedRoot p kind,s) ∧
        selector (prefixOfCut f) = some chosen ∧ Eligible' (prefixOfCut f) chosen ∧
        (eval H (selectProgram j T)).2 = some chosen ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
          Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
        (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
        (Round73.opened f (s.2.1,kind)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1
```

## AspisRR.Round165.TerminalOnly.Round96.selected_prior

`lean/refine/AspisRR165Prior.lean:20`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem selected_prior (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [], ∀ s : Selection,
      selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s →
      Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
        Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
      (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
        (index q kind pos.val)) ∧
      Round70.choice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round70.choice q ⊆ Round73.opened f (s.2.1,kind)
```

## AspisRR.Round165.TerminalOnly.Round113.accepted_E_prime_inclusion

`lean/refine/AspisRR165Receipt.lean:19`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_E_prime_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E'_j D iv Q H T j
```

## AspisRR.Round165.Routing.bound_done

`lean/refine/AspisRR165Routing.lean:20`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem bound_done {O : Type} (H : Bytes → State) (o : O) : ReadBound H (.done o)
```

## AspisRR.Round165.Routing.bound_bind

`lean/refine/AspisRR165Routing.lean:23`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem bound_bind {O R : Type} (H : Bytes → State) (p : Program Bytes State O)
    (f : O → Program Bytes State R) (hp : ReadBound H p) (hf : ∀ o, ReadBound H (f o)) :
    ReadBound H (bind p f)
```

## AspisRR.Round165.Routing.bound_ask

`lean/refine/AspisRR165Routing.lean:32`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem bound_ask {O : Type} (H : Bytes → State) (a : Bytes)
    (f : State → Program Bytes State O) (ha : a.length ≤ 4096)
    (hf : ∀ v, ReadBound H (f v)) : ReadBound H (.ask a f)
```

## Private helper short_eval

`lean/refine/AspisRR165Routing.lean:47`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem short_eval {C : Type} (H : Addr SelectedTranscriptParams.L → State)
    (s : Sampler (Addr SelectedTranscriptParams.L) State C) (h : Short s) :
    ∀ av ∈ (eval H s.toProgram).1, av.1.toBytes.length ≤ 4096
```

## Private helper squeeze_length

`lean/refine/AspisRR165Routing.lean:59`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem squeeze_length (s : State) :
    (squeezeA SelectedTranscriptParams.params s).toBytes.length = 33
```

## Private helper advance_length

`lean/refine/AspisRR165Routing.lean:63`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem advance_length (s : State) :
    (advanceA SelectedTranscriptParams.params s).toBytes.length = 33
```

## Private helper absorb_length

`lean/refine/AspisRR165Routing.lean:67`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem absorb_length (s : State) (m : SelectedTranscriptParams.Message) (l : AspisV8R19.DuplexFrames.Byte) :
    (absorbA SelectedTranscriptParams.params s l m.val m.property).toBytes.length ≤ 4096
```

## Private helper short_chain

`lean/refine/AspisRR165Routing.lean:75`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem short_chain {C : Type} (out : List State → List State → C)
    (n : Nat) (s : State) (bs xs : List State) :
    Short (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs)
```

## Private helper short_sampler

`lean/refine/AspisRR165Routing.lean:84`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
private theorem short_sampler (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    Short (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m))
```

## AspisRR.Round165.Routing.sampler_bound

`lean/refine/AspisRR165Routing.lean:121`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem sampler_bound (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    ReadBound H (LiteralByteSampler.samp i P m).toProgram
```

## AspisRR.Round165.Routing.rows_bound

`lean/refine/AspisRR165Routing.lean:129`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem rows_bound (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (s : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (P : LiteralTranscript.Prefix)
    (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    ReadBound H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) s pf n i P)
```

## AspisRR.Round165.Routing.leaf_length

`lean/refine/AspisRR165Routing.lean:141`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem leaf_length (p : Parsed) (kind pos : Nat) :
    (leaf p kind pos).length ≤ 4096
```

## AspisRR.Round165.Routing.leaves_bound

`lean/refine/AspisRR165Routing.lean:148`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem leaves_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (ps : List Nat) (live : Live) : ReadBound H (hashLeaves p q kind ps live)
```

## AspisRR.Round165.Routing.level_bound

`lean/refine/AspisRR165Routing.lean:165`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem level_bound (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    ReadBound H (runLevel fuel live nodes)
```

## AspisRR.Round165.Routing.levels_bound

`lean/refine/AspisRR165Routing.lean:193`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem levels_bound (H : Bytes → State) (n : Nat) (live : Live) (nodes : Bytes) :
    ReadBound H (runLevels n live nodes)
```

## AspisRR.Round165.Routing.inPlace_bound

`lean/refine/AspisRR165Routing.lean:204`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem inPlace_bound (H : Bytes → State) (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
    ReadBound H (verifyInPlaceB n root live nodes)
```

## AspisRR.Round165.Routing.tail_bound

`lean/refine/AspisRR165Routing.lean:211`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem tail_bound (H : Bytes → State) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
    ReadBound H (tailB n cap start p kind live)
```

## AspisRR.Round165.Routing.slot_bound

`lean/refine/AspisRR165Routing.lean:220`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem slot_bound (H : Bytes → State) (n cap start : Nat) (ps : List Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ReadBound H (slotB n cap start ps p q kind)
```

## AspisRR.Round165.Routing.short_bound

`lean/refine/AspisRR165Routing.lean:229`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem short_bound (H : Bytes → State) (ps : List (Program Bytes State Bool))
    (each : ∀ p ∈ ps, ReadBound H p) : ReadBound H (OraclePortShortCircuit.short ps)
```

## AspisRR.Round165.Routing.merged_bound

`lean/refine/AspisRR165Routing.lean:240`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem merged_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) :
    ReadBound H (verifyMergedAll p q)
```

## AspisRR.Round165.Routing.decision_bound

`lean/refine/AspisRR165Routing.lean:247`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem decision_bound (H : Bytes → State) (s : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage) :
    ReadBound H (AspisR33.dV_aspisR33 s tr m)
```

## AspisRR.Round165.Routing.verifier_bound

`lean/refine/AspisRR165Routing.lean:257`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem verifier_bound (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (size : 75 + pub.pubBytes.length ≤ 4096) :
    ReadBound H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)
```

## AspisRR.Round165.Routing.accepted_no_whole_stored

`lean/refine/AspisRR165Routing.lean:269`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_no_whole_stored (D : LiteralByteProtocol.Decoder) :
    AspisRefine.Transport.ModelAccepts D AspisRefine.HonestCausalSchedule.H (Round158.acceptedInput D) ∧
    ∀ av ∈ (eval AspisRefine.HonestCausalSchedule.H
      (AspisR33.Decision.verifier D (Round158.acceptedInput D).stored
        (AspisR33.dV_aspisR33 (Round158.acceptedInput D).stored)
        (Round158.acceptedInput D).statement (Round158.acceptedInput D).proof)).1,
      ¬ ∃ pre post : Bytes, av.1 = pre ++ (Round158.acceptedInput D).stored ++ post
```

## AspisRR.Round165.TerminalOnly.Round111.earliest_E_i_inclusion

`lean/refine/AspisRR165Scanner.lean:18`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem earliest_E_i_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        slotCut D H T i = some f ∧
        Round110.selector (Round105.prefixOfCut f) = some chosen ∧ chosen.block = d ∧
        E_i D H T i ∧
        (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1
```

## AspisRR.Round165.TerminalOnly.Round117.accepted_residual_sum

`lean/refine/AspisRR165Sum.lean:25`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_residual_sum (x0 : Public) (iv : State) (n c Q K : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
    lazyMean (Round104.materialize T) emptyTable
      (fun r => (gateCount (Round72.cuts (Round56.oracle r.2) T [] []) : ℚ)) *
        ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22)
```

## AspisRR.Round165.information_or_terminal

`lean/refine/AspisRR165Terminal.lean:22`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem information_or_terminal (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (j pos : Nat) (l : Leaf)
    (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
    (built : Round56.Instance v id t (committedRoot p kind))
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
    (bound : pos < 22)
    (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
    (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
    (addr : l.address = leaf p kind pos) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
      Round164.TerminalArm D (VisitTrace.run H T)
```

## AspisRR.Round165.accepted_first_definer_terminal_cases

`lean/refine/AspisRR165Terminal.lean:63`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem accepted_first_definer_terminal_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
            (Round56.ReuseAt z id (leaf p kind pos) ∨
              Round56.OutsideAt z v id t (leaf p kind pos) ∨
              (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              Round164.TerminalArm D z)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z))
```

## AspisRR.Round165.TerminalOnly.RR_end_average_collision_duplicate_reuse

`lean/refine/AspisRR165TerminalAverage.lean:18`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_average_collision_duplicate_reuse {Tape : Type} [Fintype Tape] [Nonempty Tape] (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t H, (eval H (erase (T t))).2.1.hashCalls ≤ Q_H) →
    (∀ t H, Round75.samplerReads H (T t) = Q_S) →
    AverageTerminalMissingTarget T D eps_missing → AverageOutsideTarget T D eps_outside →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```

## AspisRR.Round165.TerminalOnly.reused_inclusion

`lean/refine/AspisRR165TerminalEnd.lean:29`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem reused_inclusion (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    ∀ H, reused T coins (run H T) →
      Round117.acceptedResidual D iv Q T coins (run H T) ∨
      Round164.TerminalArm D (run H T) ∨ Round56.Collision iv Q (run H T) ∨
      Round67.DuplicateHonestLeaf (run H T) ∨ Round80.Outside2 D (run H T)
```

## AspisRR.Round165.TerminalOnly.reused_mass_composition

`lean/refine/AspisRR165TerminalEnd.lean:59`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem reused_mass_composition (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (Round154.reused T coins) ≤
      mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) +
      mass T (Round164.TerminalArm D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D)
```

## AspisRR.Round165.TerminalOnly.residual_bound_one

`lean/refine/AspisRR165TerminalEnd.lean:93`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem residual_bound_one (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
     :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)
```

## AspisRR.Round165.TerminalOnly.RR_end_one_collision_charged

`lean/refine/AspisRR165TerminalEnd.lean:130`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_one_collision_charged (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_duplicate eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    TerminalMissingTarget T D eps_missing →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + eps_duplicate + eps_outside
```

## AspisRR.Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse

`lean/refine/AspisRR165TerminalEnd.lean:166`. Model theorem; establishes the displayed conclusion with exactly the displayed binders. No emitted-code or client attachment is established.

```lean
theorem RR_end_one_collision_duplicate_reuse (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    TerminalMissingTarget T D eps_missing →
    Round160.FreshSaltInventory T N address coord → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```
