# Round 167 theorem statements

All declarations below are in `AspisRR.Round167`. These are model results.
Generic `I`, `A`, `O` are types; tables have decidable address equality.
Lazy-law results additionally use a finite nonempty answer type. `State` is
the existing 32-byte carrier. Names and definitions resolve through the imports
in the referenced source. Every explicit premise is included below.

## parent_child

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:21`

```lean
theorem parent_child (label : State) :
    ((Fixed.nodeAddress label 0).drop 1).take 32 = bytes label
```

## parent_address_injective

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:27`

```lean
theorem parent_address_injective :
    Function.Injective (fun label : State => Fixed.nodeAddress label 0)
```

## parent_not_leaf_or_derivation

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:36`

```lean
theorem parent_not_leaf_or_derivation (guess : State)
    (salt : Fin Round163.N → State) (i : Fin Round163.N) :
    Fixed.nodeAddress guess 0 ≠ Round166.leafAddress salt i ∧
    Fixed.nodeAddress guess 0 ≠ Round163.address i
```

## parent_test_same

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:47`

```lean
theorem parent_test_same (label : State) :
    lazyMean (parentTest label label) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1
```

## parent_test_different

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:54`

```lean
theorem parent_test_different (label guess : State) (ne : guess ≠ label) :
    lazyMean (parentTest label guess) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1 / (Fintype.card State : ℚ)
```

## parent_supplies_guess

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:68`

```lean
theorem parent_supplies_guess (guess : State) :
    Round56.SuppliedLabel (Fixed.nodeAddress guess 0) guess
```

## parent_blindness_counterexample

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:77`

```lean
theorem parent_blindness_counterexample :
    lazyMean (parentTest 0 0) emptyTable (fun r => if r.2 then (1:ℚ) else 0) = 1 ∧
    lazyMean (parentTest (fun _ => 1) 0) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1 / (256^32 : ℚ) ∧
    (1 / (256^32 : ℚ)) < 1
```

## fixed_satisfier_derivation_not_guessing

`docs/research/future-version/lean/refine/AspisRR167BlindnessObstruction.lean:91`

```lean
theorem fixed_satisfier_derivation_not_guessing (n : Nat)
    (sample : Nat → Fin n → Program Bytes State AspisRR.Public)
    (code : Fin n → AspisRR.Public → History →
      Program Bytes State (JointCall PVSim.Round23.Provenance.SRun))
    (nc pc : Nat → Fin n) (adv : AspisRR.Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := AspisRR.VisitTrace.experiment D AspisR33.dV_aspisR33
      (AspisRR.VisitTrace.game sample code nc pc
        (.hash (Round163.address 0) (fun _ => adv))
        0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round154.mass T (Round166.firstDerivationHit (Round163.address 0)) = 1 ∧
    ¬ Round154.mass T (Round166.firstDerivationHit (Round163.address 0)) ≤
      (Round163.N : ℚ) / (256^32 : ℚ)
```

## fixed_input_windows

`docs/research/future-version/lean/refine/AspisRR167Kernel.lean:32`

```lean
theorem fixed_input_windows (B : Nat) (log : List (Bytes × State)) :
    mean (fun labels : Fin B → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ labelInput labels input then (1:ℚ) else 0) ≤
      (Round133.W (inputReads log) : ℚ) * B / (2:ℚ)^256
```

## reference_window_bound

`docs/research/future-version/lean/refine/AspisRR167Kernel.lean:52`

```lean
theorem reference_window_bound (B W : Nat) (p : Program Bytes State O)
    (base : Table Bytes State)
    (budget : ∀ H, Round133.W (inputReads (eval (complete base H) p).1) ≤ W) :
    mean (fun labels : Fin B → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ labelInput labels input then (1:ℚ) else 0)) ≤
      (W:ℚ) * B / (2:ℚ)^256
```

## reference_secret_bound

`docs/research/future-version/lean/refine/AspisRR167Kernel.lean:68`

```lean
theorem reference_secret_bound (N Q : Nat) (decode : Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (budget : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun secret : Fin N → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ secretInput secret decode input
        then (1:ℚ) else 0)) ≤ (Q:ℚ) * N / (2:ℚ)^256
```

## boundary_first_bad_bound

`docs/research/future-version/lean/refine/AspisRR167Kernel.lean:102`

```lean
theorem boundary_first_bad_bound (B N W Q : Nat) (decode : Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin B → State) → (Fin N → State) → List (Bytes × State))
    (shape : ∀ labels secret entry, entry ∈ entries labels secret →
      boundaryDanger labels secret decode entry.1)
    (windows : ∀ H, Round133.W (inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun labels => mean (fun secret =>
      lazyMean p (cacheWrites (entries labels secret) base) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
          then (1:ℚ) else 0))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*N/(2:ℚ)^256
```

## stopBefore_eval_eq

`docs/research/future-version/lean/refine/AspisRR167Observed.lean:19`

```lean
theorem stopBefore_eval_eq (danger : I → Prop) (p : Program I A O)
    (H K : I → A) (agree : ∀ input, ¬ danger input → H input = K input) :
    eval H (stopBefore danger p) = eval K (stopBefore danger p)
```

## stopBefore_lazyMean_eq

`docs/research/future-version/lean/refine/AspisRR167Observed.lean:32`

```lean
theorem stopBefore_lazyMean_eq [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input)
    (score : View I A (Option O) → ℚ) :
    lazyMean (stopBefore danger p) t score = lazyMean (stopBefore danger p) u score
```

## boundary_observation_blindness

`docs/research/future-version/lean/refine/AspisRR167Observed.lean:58`

```lean
theorem boundary_observation_blindness [Fintype A] [Nonempty A]
    (danger : I → Prop) (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O)
    (score : View I A (Option O) → ℚ) :
    lazyMean (stopBefore danger p) (cacheWrites entries base) score =
      lazyMean (stopBefore danger p) base score
```

## staged_boundary_bound

`docs/research/future-version/lean/refine/AspisRR167Staged.lean:22`

```lean
theorem staged_boundary_bound (B N S C_H k Q : Nat) (decode : Bytes → Bytes)
    (p : (Fin S → State) → Program Bytes State O)
    (base : (Fin S → State) → Table Bytes State)
    (entries : (Fin S → State) → (Fin B → State) → (Fin N → State) → List (Bytes × State))
    (shape : ∀ salt, Function.Injective salt → ∀ labels secret entry,
      entry ∈ entries salt labels secret → boundaryDanger labels secret decode entry.1)
    (windows : ∀ salt, Function.Injective salt → ∀ H,
      Round133.W (inputReads (eval (complete (base salt) H) (p salt)).1) ≤
        64 * (C_H + k * Round133.C_V))
    (queries : ∀ salt, Function.Injective salt → ∀ H,
      (eval (complete (base salt) H) (p salt)).1.length ≤ Q) :
    mean (fun salt : Fin S → State => if Function.Injective salt then
      mean (fun labels => mean (fun secret =>
        lazyMean (p salt) (cacheWrites (entries salt labels secret) (base salt)) (fun r =>
          if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
            then (1:ℚ) else 0))) else 1) ≤ terminalEps B C_H k Q N S
```

## firstUnsafe_eval_eq

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:22`

```lean
theorem firstUnsafe_eval_eq (danger : I → Prop) (p : Program I A O)
    (H K : I → A) (agree : ∀ input, ¬ danger input → H input = K input) :
    eval H (firstUnsafe danger p) = eval K (firstUnsafe danger p)
```

## firstUnsafe_hit

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:35`

```lean
theorem firstUnsafe_hit (danger : I → Prop) (p : Program I A O) (H : I → A) :
    (eval H (firstUnsafe danger p)).2.isSome = true ↔
      ∃ input answer, (input,answer) ∈ (eval H p).1 ∧ danger input
```

## cacheWrites_safe

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:60`

```lean
theorem cacheWrites_safe (danger : I → Prop) (entries : List (I × A))
    (base : Table I A) (shape : ∀ entry ∈ entries, danger entry.1)
    (input : I) (safe : ¬ danger input) : cacheWrites entries base input = base input
```

## cache_suffix_blindness

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:75`

```lean
theorem cache_suffix_blindness (danger : I → Prop) (entries : List (I × A))
    (base : Table I A) (shape : ∀ entry ∈ entries, danger entry.1)
    (p : Program I A O) (H : I → A) :
    eval (complete (cacheWrites entries base) H) (firstUnsafe danger p) =
      eval (complete base H) (firstUnsafe danger p)
```

## firstUnsafe_lazyMean_eq

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:86`

```lean
theorem firstUnsafe_lazyMean_eq [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input)
    (score : View I A (Option I) → ℚ) :
    lazyMean (firstUnsafe danger p) t score =
      lazyMean (firstUnsafe danger p) u score
```

## firstUnsafe_detect_law

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:111`

```lean
theorem firstUnsafe_detect_law [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t : Table I A) :
    lazyMean p t (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean (firstUnsafe danger p) t (fun r => if r.2.isSome then (1:ℚ) else 0)
```

## cache_first_bad_law

`docs/research/future-version/lean/refine/AspisRR167Suffix.lean:143`

```lean
theorem cache_first_bad_law [Fintype A] [Nonempty A]
    (danger : I → Prop) (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O) :
    lazyMean p (cacheWrites entries base) (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0)
```

## parent_cache_shape

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:18`

```lean
theorem parent_cache_shape (label root : State) (secret : Fin 0 → State)
    (decode : Bytes → Bytes) :
    ∀ entry ∈ [(Fixed.nodeAddress label 0,root)],
      boundaryDanger (fun _ : Fin 1 => label) secret decode entry.1
```

## terminalEps_formula

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:29`

```lean
theorem terminalEps_formula (B C_H k Q N S : Nat) :
    terminalEps B C_H k Q N S =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 +
      (Q:ℚ)*N/(256^32:ℚ) + (Nat.choose S 2:ℚ)/(256^32:ℚ)
```

## missingEps_le_terminalEps

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:36`

```lean
theorem missingEps_le_terminalEps (B C_H k Q N S : Nat) :
    Round164.missingEps B C_H k ≤ terminalEps B C_H k Q N S
```

## satisfier_terminal_target

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:46`

```lean
theorem satisfier_terminal_target (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.TerminalMissingTarget (Round163.T D) D
      (terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N)
```

## satisfier_terminal_eps_lt_one

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:52`

```lean
theorem satisfier_terminal_eps_lt_one :
    terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N < 1
```

## satisfier_END

`docs/research/future-version/lean/refine/AspisRR167Teeth.lean:60`

```lean
theorem satisfier_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins)
    (eps_outside : ℚ) (outside : OutsideTarget (Round163.T D) D eps_outside) :
    weakMass (erase (Round163.T D)) ≤
      lazyMean (erase (Round163.T D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round163.T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N +
      6*1574126^2/(256^32 : ℚ) +
      (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + eps_outside
```
