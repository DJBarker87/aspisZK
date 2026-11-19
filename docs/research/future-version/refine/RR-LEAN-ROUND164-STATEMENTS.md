# Round 164 statements

All statements are model results in `AspisRR.Round164`. Complete binders follow.

## publication_obstruction

`lean/refine/AspisRR164Obstruction.lean:17`

```lean
theorem publication_obstruction :
    mean (fun labels : Fin 1 → State =>
      if Round56.SuppliedLabel (bytes (labels 0)) (labels 0) then (1:ℚ) else 0) = 1 ∧
    (∀ labels : Fin 1 → State,
      Round133.W [(.adversary,bytes (labels 0))] = 1) ∧
    ¬ ((1:ℚ) ≤ 64 / (2:ℚ)^256)
```

## stored_routing_not_universal

`lean/refine/AspisRR164Obstruction.lean:33`

```lean
theorem stored_routing_not_universal (o : Outcome) :
    ¬ StoredRouting (.done (o,false)) (fun z => z.1)
```

## target_statement

`lean/refine/AspisRR164Target.lean:66`

```lean
theorem target_statement (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (B C_H k : Nat) :
    MissingWindowTarget T D B C_H k ↔
      mass T (Round64.MissingLabelSHA2 D) ≤
        64 * ((C_H : ℚ) + k * Round133.C_V) * B / (2 : ℚ)^256
```

## parsed_gate

`lean/refine/AspisRR164Teeth.lean:18`

```lean
theorem parsed_gate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (p : Parsed)
    (parsed : AspisOneTx.parseSummed (run H (Round163.T D)).2.1.1.forgery.stored = some p) :
    H Round163.probe = 0
```

## missing_collision

`lean/refine/AspisRR164Teeth.lean:32`

```lean
theorem missing_collision (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (hit : Round64.MissingLabelSHA2 D (run H (Round163.T D))) :
    Round56.Collision 0 Round163.Q (run H (Round163.T D))
```

## satisfier_missing

`lean/refine/AspisRR164Teeth.lean:45`

```lean
theorem satisfier_missing (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (Round163.T D) (Round64.MissingLabelSHA2 D) ∧
    mass (Round163.T D) (Round64.MissingLabelSHA2 D) ≤
      6 * 1574126^2 / (256^32 : ℚ) ∧
    6 * 1574126^2 / (256^32 : ℚ) < missingEps 524288 0 1 ∧
    MissingWindowTarget (Round163.T D) D 524288 0 1
```

## event_log_law

`lean/refine/AspisRR164Terminal.lean:16`

```lean
theorem event_log_law (T : Trace SRun (Outcome × Bool)) (B : Nat)
    (address : Fin B → Bytes) (distinct : Function.Injective address)
    (E : Round56.Observation → Prop) :
    mass T E = mean (fun labels : Fin B → State =>
      lazyMean (Round104.materialize T) (Round102.install address labels emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0))
```

## terminal_producer

`lean/refine/AspisRR164Terminal.lean:31`

```lean
theorem terminal_producer (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : TerminalArm D z) :
    ∃ id, Round153.HonestLabelWindow Round153.byteCandidates
      (fun _ _ => Round132.shownFor z.2.2.2 id) (terminalView D z)
```

## table_score_mono

`lean/refine/AspisRR164Terminal.lean:46`

```lean
theorem table_score_mono {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f g : View Bytes State O → ℚ)
    (bound : ∀ H, f (eval (complete t H) p) ≤ g (eval (complete t H) p)) :
    lazyMean p t f ≤ lazyMean p t g
```

## bind_done_law

`lean/refine/AspisRR164Terminal.lean:69`

```lean
theorem bind_done_law {X Y : Type} (p : Program Bytes State X)
    (f : X → Y) (t : Table Bytes State) (score : Y → ℚ) :
    lazyMean (bind p (fun x => .done (f x))) t (fun r => score r.2) =
      lazyMean p t (fun r => score (f r.2))
```

## terminal_bound

`lean/refine/AspisRR164Terminal.lean:83`

```lean
theorem terminal_bound (T : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (B C_H k : Nat) (address : Fin B → Bytes)
    (inventory : FreshLabelInventory T B address)
    (relation : Bytes → Bytes → (State ≃ State) → Prop)
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (u : Table Bytes State)
    (transport : TerminalTransport T D B address relation q u)
    (paid : ∀ H reads, (eval (complete u H) q).2 = some reads → Round132.C_H reads ≤ C_H)
    (verifier : ∀ H reads, (eval (complete u H) q).2 = some reads →
      Round133.verifierCompressions reads ≤ k * Round133.C_V) :
    mass T (TerminalArm D) ≤ missingEps B C_H k
```

