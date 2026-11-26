Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

All declarations below are in namespace `AspisRR.Round333`. These are model helpers and local diagnostics. The two requested complete joins remain unproved.

`AspisRR333Receipts.lean:18`

```lean
theorem selected_prefix_prover {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    ∃ P : Prover, eval H (AspisR33.HitMass.original D decision P) =
      ((submissionObservation pre L V inp ok).1,(inp,ok))
```

`AspisRR333Receipts.lean:46`

```lean
theorem always_accepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (P : Prover) :
    (eval H (AspisR33.HitMass.original D (fun _ _ _ => .done true) P)).2.2 = true
```

`AspisRR333Receipts.lean:58`

```lean
theorem arbitrary_decision_parser_obstruction (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (x : Public) (stored : Bytes) :
    ∃ inp : Input, inp.statement = x ∧ inp.stored = stored ∧
      (eval H (AspisR33.HitMass.original D (fun _ _ _ => .done true) (.done inp))).2.2 = true ∧
      ∀ p : Parsed, AspisOneTx.parseReachedS inp.stored
        (AspisR33.Run.reached40 D (.done inp) H) ≠ some p
```

`AspisRR333Routing.lean:14`

```lean
private theorem short_targets (a : Bytes) (short : a.length < 32) (j : Fin 5) :
    BinRawByteCollisionTargets.pred j a = none
```

`AspisRR333Routing.lean:28`

```lean
private theorem nodeC_targets_ne (z : Fin 256) (neq : (18 : Fin 256) ≠ z)
    (neqRight : (2 : Fin 256) ≠ z) (j : Fin 5) :
    BinRawByteCollisionTargets.pred j (nodeC 0xFF (fun _ => 1) (fun _ => 2)) ≠
      some (fun _ => z)
```

`AspisRR333Routing.lean:52`

```lean
theorem retained_collision_left_order_obstruction :
    ∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right)
```
