# Round 159 theorem statements

All declarations are in `AspisRR.Round159`; names and open namespaces have
the meanings in the cited source file. These are model theorems.

## AspisRR159Collision.lean:19 — collisionEps_eq_kappa

```lean
theorem collisionEps_eq_kappa (Q : Nat) :
    collisionEps Q = BinCombinedMerkleCollision.kappa Q
```

## AspisRR159Collision.lean:24 — collisionEps_formula

```lean
theorem collisionEps_formula (Q : Nat) :
    collisionEps Q = 6 * (Q : ℚ)^2 / (256^32 : ℚ)
```

## AspisRR159Collision.lean:29 — collision_log_law

```lean
theorem collision_log_law (T : Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat) :
    mass T (Round56.Collision iv Q) =
      lazyMean (erase T) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then (1:ℚ) else 0)
```

## AspisRR159Collision.lean:38 — collision_target

```lean
theorem collision_target (T : Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    CollisionTarget T iv Q (collisionEps Q)
```

## AspisRR159Collision.lean:45 — average_collision_target

```lean
theorem average_collision_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) :
    AverageCollisionTarget T iv Q (collisionEps Q)
```

## AspisRR159End.lean:17 — RR_end_one_collision

```lean
theorem RR_end_one_collision (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    MissingTarget T D eps_missing →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + collisionEps Q + eps_duplicate + eps_outside + eps_reuse
```

## AspisRR159Nonvacuity.lean:18 — collision_nonvacuity

```lean
theorem collision_nonvacuity (D : LiteralByteProtocol.Decoder) :
    0 < mass (Round158.T D) (Round56.Collision 0 Round158.Q) ∧
    (1 / (256^32 : ℚ)) ^ 1049838 ≤
      mass (Round158.T D) (Round56.Collision 0 Round158.Q) ∧
    mass (Round158.T D) (Round56.Collision 0 Round158.Q) ≤
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ)
```

## AspisRR159Nonvacuity.lean:32 — END_nonvacuity

```lean
theorem END_nonvacuity (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 3 +
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ)
```
