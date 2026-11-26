# Round 154 statements

All declarations below are model or program-algebra results in `AspisRR.RoundSalt154`, except the diagnostic `KernelProbe.pair_step`. Names resolve with the imports and opens in the referenced module. The private associativity helper has no concrete program argument.

`lean/refine/AspisRRSalt154Algebra.lean:43`

```lean
theorem constructor_bridge (honest : Program Bytes State Exit)
    (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Fin 8 → Program Bytes State Built) (k : Fin 8) (H : Bytes → State)
    (projection : projectCallView (eval H enriched) = eval H honest) :
    RoundSalt153.selected (eval H (commonBody (localBody honest post terminal)
      (fun j => observationBody honest enriched post (forced j)))).2 k =
      (eval H (endBody honest post terminal (forced k))).2
```

`lean/refine/AspisRRSalt154Algebra.lean:57`

```lean
private theorem assoc {A B C : Type} (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : B → Program Bytes State C) :
    bind (bind p f) g = bind p (fun a => bind (f a) g)
```

`lean/refine/AspisRRSalt154Algebra.lean:69`

```lean
theorem experiment_factor (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (out : Input → Outcome) (dec : LiteralByteProtocol.Decoder) (decision : Decision) :
    AspisRR.experiment dec decision
      (bind (Round87.capture honest) fun p => bind (post p) fun f => .done (out f)) =
    localBody honest post (fun f => AspisRR.experiment dec decision (.done (out f)))
```

`lean/refine/AspisRRSalt154Algebra.lean:78`

```lean
theorem constructor_build (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Program Bytes State Built) (H : Bytes → State) :
    (eval H (endBody honest post terminal forced)).2.1.1 = (eval H forced).2
```

`lean/refine/AspisRRSalt154Bridge.lean:15`

```lean
theorem common_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.commonEnd D s m post dec = commonBody (localEnd D s m post dec)
      (fun k : Fin 8 => observationProgram D s m k post)
```

`lean/refine/AspisRRSalt154Bridge.lean:23`

```lean
theorem end_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    endObservation D s m k post dec =
      endBody (call D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
          (.done (localOutcome D m.val f)))
        (forcedBuild D m.val (tapeOf s m.val) k.val)
```

`lean/refine/AspisRRSalt154Bridge.lean:35`

```lean
theorem observation_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) :
    observationProgram D s m k post =
      observationBody (call D m.val (tapeOf s m.val))
        (enrichedCall D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (forcedBuild D m.val (tapeOf s m.val) k.val)
```

`lean/refine/AspisRRSalt154Bridge.lean:46`

```lean
theorem local_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    localEnd D s m post dec = AspisRR.experiment dec (RoundSalt68.terminal nodeC)
      (bind (Round87.capture (call D m.val (tapeOf s m.val))) fun p =>
       bind (post (reply D m.val (tapeOf s m.val) p)) fun f =>
       .done (localOutcome D m.val f))
```

`lean/refine/AspisRRSalt154Bridge.lean:56`

```lean
theorem local_program {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    localEnd D s m post dec = localBody (call D m.val (tapeOf s m.val))
      (fun p => post (reply D m.val (tapeOf s m.val) p))
      (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
        (.done (localOutcome D m.val f)))
```

`lean/refine/AspisRRSalt154Bridge.lean:68`

```lean
theorem common_program {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.commonEnd D s m post dec =
      commonBody (localBody (call D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
          (.done (localOutcome D m.val f))))
        (fun k : Fin 8 => observationBody (call D m.val (tapeOf s m.val))
          (enrichedCall D m.val (tapeOf s m.val))
          (fun p => post (reply D m.val (tapeOf s m.val) p))
          (forcedBuild D m.val (tapeOf s m.val) k.val))
```

`lean/refine/AspisRRSalt154Bridge.lean:85`

```lean
theorem common_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.selected (eval H (RoundSalt153.commonEnd D s m post dec)).2 k =
      (eval H (endObservation D s m k post dec)).2
```

`lean/refine/AspisRRSalt154Executed.lean:16`

```lean
theorem end_build_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.1.1 =
      (eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).2
```

`lean/refine/AspisRRSalt154Executed.lean:29`

```lean
theorem executed_end_build {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built)
    (entered : (k.val,t) ∈ (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts)
    (completed : t.built = some b) :
    b = (eval H (endObservation D s m k post dec)).2.1.1
```

`lean/refine/AspisRRSalt154History.lean:24`

```lean
theorem history_trace (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State) :
    (eval H (historyBody enriched post terminal)).2.1 = (eval H enriched).2
```

`lean/refine/AspisRRSalt154History.lean:30`

```lean
theorem history_run (honest : Program Bytes State Exit)
    (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State)
    (projection : projectCallView (eval H enriched) = eval H honest) :
    (eval H (historyBody enriched post terminal)).2.2 =
      eval H (localBody honest post terminal)
```

`lean/refine/AspisRRSalt154History.lean:42`

```lean
theorem history_log (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State) :
    (eval H (historyBody enriched post terminal)).1 =
      (eval H (historyBody enriched post terminal)).2.2.1
```

`lean/refine/AspisRRSalt154History.lean:59`

```lean
theorem history_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    historyEnd D s m post dec = historyBody (enrichedCall D m.val (tapeOf s m.val))
      (fun p => post (reply D m.val (tapeOf s m.val) p))
      (fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f)))
```

`lean/refine/AspisRRSalt154History.lean:69`

```lean
theorem history_call_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.1 =
      (eval H (enrichedCall D m.val (tapeOf s m.val))).2
```

`lean/refine/AspisRRSalt154History.lean:80`

```lean
theorem history_retained_run {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.2 = eval H (localEnd D s m post dec)
```

`lean/refine/AspisRRSalt154History.lean:94`

```lean
theorem history_reads_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).1 = (eval H (localEnd D s m post dec)).1
```

`lean/refine/AspisRRSalt154History.lean:107`

```lean
theorem history_one_call {Private : Type} (D : OrderedData Private)
    (s : Fin (8*1) → NZ) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s (0 : Fin 1) post dec)).2.2 =
      eval H (orderedEnd D s (.call (fun r => .submit (post r))) dec)
```

`lean/refine/AspisRRSalt154History.lean:116`

```lean
theorem history_attempts_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.1.attempts =
      (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts
```

`lean/refine/AspisRRSalt154History.lean:123`

```lean
theorem executed_history_end_build {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    b = (eval H (endObservation D s m k post dec)).2.1.1
```

`lean/refine/AspisRRSalt154History.lean:136`

```lean
theorem history_publication_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ {n : Nat}
      (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
      (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder),
      D.publish m.val (tapeOf s m.val) (eval H (call D m.val (tapeOf s m.val))) =
        g m.val (publicReplay shown m.val (eval H (historyEnd D s m post dec)).2.1)
```

`lean/refine/AspisRRSalt154KernelProbe.lean:19`

```lean
theorem pair_step {A B : Type} (x : A) (y : B) (z : A × B)
    (hx : x = z.1) (hy : y = z.2) : (x,y) = z
```

`lean/refine/AspisRRSalt154KernelProbe.lean:27`

```lean
theorem common_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    ((eval H (observationProgram D s m k post)).2,eval H (localEnd D s m post dec)) =
      (eval H (endObservation D s m k post dec)).2
```

`lean/refine/AspisRRSalt154Mass.lean:27`

```lean
theorem common_coordinate_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (c : CallCoordinate)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    commonCoordinateMass D shown m c post dec =
      terminalMass D shown m c.1 c.2.1 c.2.2 post dec
```

`lean/refine/AspisRRSalt154Mass.lean:48`

```lean
theorem common_union_mass_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    commonUnionMass D shown m post dec ≤
      (6291456:ℚ) * (66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) +
        2*Z/(2:ℚ)^256 + seedTwo n + saltTwo n + entropyTerm n)
```

`lean/refine/AspisRRSalt154Sizes.lean:15`

```lean
theorem union_units_formula (n Z : Nat) :
    unionUnits n Z = (6291456:ℚ) *
      (66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
        seedTwo n + saltTwo n + entropyTerm n) * (2:ℚ)^100
```

`lean/refine/AspisRRSalt154Sizes.lean:26`

```lean
theorem union_contract_checks :
    unionUnits 1 1 < 1 ∧ unionUnits 1 (2^40) < 1 ∧
    unionUnits 1000 1 < 1 ∧ unionUnits 1000 (2^40) < 1
```
