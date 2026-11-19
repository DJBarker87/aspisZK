# Round 162 — full new statements

All results are model theorems. No emitted function or real-client attachment is established.
The compiled final `#check` and `#print axioms` output is in RR-LEAN-ROUND162-RECEIPTS.json, attempt rr-r162-audit-1.

## AspisRR162Average.lean

SHA256: 97fce171087c89549a62e42fae74ca1463ece4ad247a77205e9a7da1db44482d

### RR_end_average_collision_duplicate_reuse — AspisRR162Average.lean:18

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
    AverageMissingTarget T D eps_missing → AverageOutsideTarget T D eps_outside →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```

## AspisRR162Binding.lean

SHA256: 4de937bc701227bcbec0de06fa713023d925c5067a7e5ac30a3044fb1d6483ec

### AcceptedReuse — AspisRR162Binding.lean:18

```lean
def AcceptedReuse (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  z.2.1.2 = true ∧ Round56.Reuse D z
```

### reuse_ignores_decision — AspisRR162Binding.lean:23

```lean
theorem reuse_ignores_decision (D : LiteralByteProtocol.Decoder)
    (log : List (Bytes × State)) (o : Outcome) (origins : List VisitTrace.Origin)
    (calls : List (Invocation SRun)) (a b : Bool) :
    Round56.Reuse D (log,(o,a),origins,calls) ↔
      Round56.Reuse D (log,(o,b),origins,calls) := Iff.rfl
```

### accepted_candidate_linkage — AspisRR162Binding.lean:32

```lean
theorem accepted_candidate_linkage (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    Round95.HonestRunsClassified code (run H T).2.2.2 →
    firstReads emptyTable (eval H (erase T)).1 ≤ Q →
    (run H T).2.1.2 = true → ¬ Round56.Collision iv Q (run H T) →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree),
      Round56.Candidate D (run H T) p q kind k v →
      Round56.Instance v id t (committedRoot p kind) →
      ∀ pos, pos < 22 → ∃ l,
        Round67.HonestSave (run H T).2.2.2 t l ∧
        l.instanceId = id ∧ l.address = leaf p kind pos
```

### accepted_reuse_included_duplicate — AspisRR162Binding.lean:94

```lean
theorem accepted_reuse_included_duplicate (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round95.HonestRunsClassified code (run H T).2.2.2 →
    firstReads emptyTable (eval H (erase T)).1 ≤ Q →
    AcceptedReuse D (run H T) → ¬ Round56.Collision iv Q (run H T) →
    Round67.DuplicateHonestLeaf (run H T)
```

## AspisRR162End.lean

SHA256: a858fddae70c8966a877c3dcf743bf25e8c0faacdd6b7b8c501ee166474bb0dc

### residual_bound_one — AspisRR162End.lean:19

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
    mass T (Round117.acceptedResidual D iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)
```

### RR_end_one_collision_charged — AspisRR162End.lean:56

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
    MissingTarget T D eps_missing →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + eps_duplicate + eps_outside
```

### RR_end_one_collision_duplicate_reuse — AspisRR162End.lean:92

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
    MissingTarget T D eps_missing →
    Round160.FreshSaltInventory T N address coord → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside
```

## AspisRR162Mass.lean

SHA256: c22e758fef9ddedcd641ef4cc9371dd3a5b039bfeedd053d084575c433ef3ea0

### AcceptedReuseTarget — AspisRR162Mass.lean:19

```lean
def AcceptedReuseTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  mass T (AcceptedReuse D) ≤ eps
```

### accepted_reuse_mass_le — AspisRR162Mass.lean:24

```lean
theorem accepted_reuse_mass_le (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (AcceptedReuse D) ≤ mass T Round67.DuplicateHonestLeaf + mass T (Round56.Collision iv Q)
```

### accepted_reuse_target — AspisRR162Mass.lean:50

```lean
theorem accepted_reuse_target (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (N : Nat) (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    Round160.FreshSaltInventory T N address coord →
    AcceptedReuseTarget T D (Round160.duplicateEps N + Round159.collisionEps Q)
```

### reused_mass_composition — AspisRR162Mass.lean:72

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
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D)
```

### average_accepted_reuse_target — AspisRR162Mass.lean:106

```lean
theorem average_accepted_reuse_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (iv : State) (n c Q N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    averageMass T (fun _ => AcceptedReuse D) ≤
      Round160.duplicateEps N + Round159.collisionEps Q
```

## AspisRR162Teeth.lean

SHA256: f11f6302f1b77ede7b7994d8e8f68bd8d032e3d073a246295c345431def4af5d

### indexed_campaign_fails_fresh_inventory — AspisRR162Teeth.lean:25

```lean
theorem indexed_campaign_fails_fresh_inventory (input : Input) (D : LiteralByteProtocol.Decoder)
    (N : Nat) (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    ¬ Round160.FreshSaltInventory (Round158.campaign input D) N address coord
```

### round161_teeth — AspisRR162Teeth.lean:47

```lean
theorem round161_teeth (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    Round56.Reuse D (run AspisRefine.HonestCausalSchedule.H
      (Round158.campaign (Round161.fixtureInput D) D)) ∧
    ¬ Round67.DuplicateHonestLeaf (run AspisRefine.HonestCausalSchedule.H
      (Round158.campaign (Round161.fixtureInput D) D)) ∧
    ¬ Round160.FreshSaltInventory (Round158.campaign (Round161.fixtureInput D) D) N address coord
```

### round158_accepted_reuse — AspisRR162Teeth.lean:59

```lean
theorem round158_accepted_reuse (D : LiteralByteProtocol.Decoder) :
    AcceptedReuseTarget (Round158.T D) D
      (Round160.duplicateEps Round160.leafCensus + Round159.collisionEps Round158.Q)
```

### round158_END — AspisRR162Teeth.lean:70

```lean
theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 2 +
      Round159.collisionEps Round158.Q + Round160.duplicateEps Round160.leafCensus
```
