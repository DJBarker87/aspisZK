# Round 160 theorem statements

All declarations are in `AspisRR.Round160`. Names and open namespaces have
the meanings in the cited source file. All results are model theorems.

## AspisRR160Duplicate.lean:17 — duplicateEps

```lean
def duplicateEps (N : Nat) : ℚ
```

## AspisRR160Duplicate.lean:19 — duplicateEps_formula

```lean
theorem duplicateEps_formula (N : Nat) :
    duplicateEps N = (Nat.choose N 2 : ℚ) / (256^32 : ℚ)
```

## AspisRR160Duplicate.lean:28 — FreshSaltInventory

```lean
def FreshSaltInventory (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) : Prop :=
  Function.Injective address ∧
  ∀ (H : Bytes → State) (t : Tree) (l : Leaf),
    Round67.HonestSave (run H T).2.2.2 t l → ∃ i,
      Round67.coordinate t l = coord i ∧ l.salt = H (address i) ∧
      (address i, H (address i)) ∈ (run H T).1
```

## AspisRR160Duplicate.lean:38 — salt_log_law

```lean
theorem salt_log_law (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (distinct : Function.Injective address) :
    mass T Round67.DuplicateHonestLeaf =
      AspisV8R19.OracleResampling.mean (fun salt : Fin N → State =>
        lazyMean (Round104.materialize T) (Round102.install address salt emptyTable)
          (fun r => if Round67.DuplicateHonestLeaf r.2 then (1:ℚ) else 0))
```

## AspisRR160Duplicate.lean:49 — salt_vector_domination

```lean
theorem salt_vector_domination (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : FreshSaltInventory T N address coord) :
    mass T Round67.DuplicateHonestLeaf ≤
      AspisV8R19.OracleResampling.mean (fun salt : Fin N → State =>
        if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0)
```

## AspisRR160Duplicate.lean:86 — duplicate_target

```lean
theorem duplicate_target (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : FreshSaltInventory T N address coord) :
    DuplicateTarget T (duplicateEps N)
```

## AspisRR160Duplicate.lean:98 — average_duplicate_target

```lean
theorem average_duplicate_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Tape → Fin N → Bytes)
    (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (source : ∀ t, FreshSaltInventory (T t) N (address t) (coord t)) :
    AverageDuplicateTarget T (duplicateEps N)
```

## AspisRR160End.lean:17 — RR_end_one_collision_duplicate

```lean
theorem RR_end_one_collision_duplicate (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside eps_reuse : ℚ) :
    let T
```

## AspisRR160Nonvacuity.lean:19 — leafCensus

```lean
def leafCensus : Nat
```

## AspisRR160Nonvacuity.lean:21 — fixture_formula_small

```lean
theorem fixture_formula_small : duplicateEps leafCensus < 1
```

## AspisRR160Nonvacuity.lean:27 — END_counterexample

```lean
theorem END_counterexample (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) Round156.code ∧
    ConditionalTableLawFixed (Round47.simulator Round156.runs) 1 Round156.code ∧
    Round71.SourceOpeningBudget Round156.code ∧
    (∀ H, Round95.HonestRunsClassified Round156.code (run H (Round156.campaign D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (Round156.campaign D))).1 ≤
      2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase (Round156.campaign D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (Round156.campaign D) = 2) ∧
    CollisionTarget (Round156.campaign D) 0 (2*Round89.cellCount 18+1264)
      (Round159.collisionEps (2*Round89.cellCount 18+1264)) ∧
    mass (Round156.campaign D) Round67.DuplicateHonestLeaf = 1 ∧
    ¬ DuplicateTarget (Round156.campaign D) (duplicateEps leafCensus)
```

## AspisRR160Nonvacuity.lean:48 — salt_transport_counterexample

```lean
theorem salt_transport_counterexample (D : LiteralByteProtocol.Decoder) :
    ¬ mass (Round156.campaign D) Round67.DuplicateHonestLeaf ≤
      AspisV8R19.OracleResampling.mean (fun salt : Fin leafCensus → State =>
        if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0)
```

## AspisRR160Nonvacuity.lean:66 — round156_fails_fresh_inventory

```lean
theorem round156_fails_fresh_inventory (D : LiteralByteProtocol.Decoder)
    (address : Fin leafCensus → Bytes)
    (coord : Fin leafCensus → CommitmentId × Tree × Nat) :
    ¬ FreshSaltInventory (Round156.campaign D) leafCensus address coord
```

## AspisRR160Nonvacuity.lean:76 — round158_duplicate

```lean
theorem round158_duplicate (D : LiteralByteProtocol.Decoder) :
    mass (Round158.T D) Round67.DuplicateHonestLeaf = 0 ∧
    DuplicateTarget (Round158.T D) (duplicateEps leafCensus)
```

## AspisRR160Nonvacuity.lean:85 — round158_average

```lean
theorem round158_average (D : LiteralByteProtocol.Decoder) :
    AverageDuplicateTarget (fun _ : Unit => Round158.T D) (duplicateEps leafCensus)
```

## AspisRR160Nonvacuity.lean:95 — round158_END

```lean
theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 3 +
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ) + duplicateEps leafCensus
```
