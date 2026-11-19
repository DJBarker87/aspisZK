# Round 174 theorem statements

All declarations are in `AspisRR.Round174`, in a noncomputable section with `autoImplicit false`. The exact imports, definitions and typeclass context are in the linked source. These are model statements.

## AspisRR174Eligible

[AspisRR174Eligible.lean:35](../lean/refine/AspisRR174Eligible.lean#L35)

```lean
theorem hiddenCoord_parts (j : Fin B) :
    (hiddenCoord j).val / Round168.Fixed.L = j.val / perCall ∧
    (hiddenCoord j).val % Round168.Fixed.L = j.val % perCall + 2
```

[AspisRR174Eligible.lean:42](../lean/refine/AspisRR174Eligible.lean#L42)

```lean
theorem hiddenCoord_injective : Function.Injective hiddenCoord
```

[AspisRR174Eligible.lean:53](../lean/refine/AspisRR174Eligible.lean#L53)

```lean
theorem hiddenIndex_parts (a : Fin 2) (p : Fin Round168.Fixed.L) (h : 2 ≤ p.val) :
    (hiddenCoord (hiddenIndex a p h)).val = a.val*Round168.Fixed.L+p.val
```

[AspisRR174Eligible.lean:61](../lean/refine/AspisRR174Eligible.lean#L61)

```lean
theorem eligible_iff_unopened (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round173.queryCap
      (run H (Round168.Fixed.campaign tape f D))) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    p ∈ Round173.eligible tape H a ↔ 2 ≤ p.val
```

[AspisRR174Eligible.lean:82](../lean/refine/AspisRR174Eligible.lean#L82)

```lean
theorem hiddenAddress_injective (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) : Function.Injective (hiddenAddress salt)
```

[AspisRR174Eligible.lean:93](../lean/refine/AspisRR174Eligible.lean#L93)

```lean
theorem eligible_presampling {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        lazyMean p (stagedTable coins salt labels) score)
      else lazyMean p (Round102.install (Round168.address coins) salt emptyTable) score)
```

[AspisRR174Eligible.lean:113](../lean/refine/AspisRR174Eligible.lean#L113)

```lean
theorem staged_values (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    (∀ i, complete (stagedTable coins salt labels) H (Round168.address coins i) = salt i) ∧
    (∀ j, complete (stagedTable coins salt labels) H (hiddenAddress salt j) = labels j)
```

[AspisRR174Eligible.lean:125](../lean/refine/AspisRR174Eligible.lean#L125)

```lean
theorem actual_hidden_address (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) (j : Fin B) :
    let K := complete (stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.indexedAddress t (Round156.base ((hiddenCoord j).val / Round168.Fixed.L)) K
      ((hiddenCoord j).val % Round168.Fixed.L) = hiddenAddress salt j
```

## AspisRR174Phases

[AspisRR174Phases.lean:33](../lean/refine/AspisRR174Phases.lean#L33)

```lean
theorem campaign_phase_log (tape : Nat → State) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (Round168.Fixed.campaign tape f D)).1 = phaseLog tape f D H
```

[AspisRR174Phases.lean:42](../lean/refine/AspisRR174Phases.lean#L42)

```lean
theorem campaign_phase_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (score : View Bytes State Round56.Observation → ℚ) :
    lazyMean (Round104.materialize (Round168.campaign coins f D)) emptyTable score =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          Round171.renewalMean
            (Round172.logicalReads (stagedTable coins salt labels)
              (Round104.materialize (Round168.campaign coins f D)))
            (fun r => score r.2))
        else Round171.renewalMean
          (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable)
            (Round104.materialize (Round168.campaign coins f D)))
          (fun r => score r.2))
```

[AspisRR174Phases.lean:67](../lean/refine/AspisRR174Phases.lean#L67)

```lean
theorem continuation_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        Round171.renewalMean (Round172.logicalReads (stagedTable coins salt labels) p)
          (fun r => score r.2))
      else Round171.renewalMean
        (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable) p)
        (fun r => score r.2))
```

[AspisRR174Phases.lean:87](../lean/refine/AspisRR174Phases.lean#L87)

```lean
theorem charged_terminal_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          lazyMean (Round104.materialize (Round168.campaign coins f D))
            (stagedTable coins salt labels)
            (fun r => if Round170.chargedTerminal D iv Round168.Fixed.Q r.2 then (1:ℚ) else 0))
        else 0)
```

## AspisRR174Terminal

[AspisRR174Terminal.lean:21](../lean/refine/AspisRR174Terminal.lean#L21)

```lean
theorem hiddenIndex_inverse (a : Fin 2) (p : Fin Round168.Fixed.L) (h : 2 ≤ p.val) :
    hiddenCall (hiddenIndex a p h) = a ∧ hiddenPosition (hiddenIndex a p h) = p
```

[AspisRR174Terminal.lean:29](../lean/refine/AspisRR174Terminal.lean#L29)

```lean
theorem actual_hidden_label (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) (j : Fin B) :
    let K := complete (stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    (Round173.leafAt t K (hiddenCall j) (hiddenPosition j)).label = labels j
```

[AspisRR174Terminal.lean:54](../lean/refine/AspisRR174Terminal.lean#L54)

```lean
theorem terminal_first_bad_iff (labels : Fin B → State) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) :
    terminalFirstBad labels D z ↔
      ∃ input answer, (input,answer) ∈ (Round64.terminal D z).1 ∧
        ∃ j, Round56.SuppliedLabel input (labels j)
```

[AspisRR174Terminal.lean:63](../lean/refine/AspisRR174Terminal.lean#L63)

```lean
theorem charged_terminal_first_bad (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State)
    (charged : Round170.chargedTerminal D iv Round168.Fixed.Q
      (run (complete (stagedTable coins salt labels) H) (Round168.campaign coins f D))) :
    terminalFirstBad labels D
      (run (complete (stagedTable coins salt labels) H) (Round168.campaign coins f D))
```

[AspisRR174Terminal.lean:90](../lean/refine/AspisRR174Terminal.lean#L90)

```lean
theorem charged_terminal_domination (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          lazyMean (Round104.materialize (Round168.campaign coins f D))
            (stagedTable coins salt labels)
            (fun r => if terminalFirstBad labels D r.2 then (1:ℚ) else 0))
        else 0)
```

## AspisRR174Guards

[AspisRR174Guards.lean:24](../lean/refine/AspisRR174Guards.lean#L24)

```lean
theorem guard_partition (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (label : State) :
    label ∈ Round170.treeGuards σ b H n i ↔
      label ∈ saltGuards σ b n i ∨ label ∈ childGuards σ b H n i
```

[AspisRR174Guards.lean:35](../lean/refine/AspisRR174Guards.lean#L35)

```lean
theorem salt_guards_length (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    (saltGuards σ b n i).length = 2^n
```

[AspisRR174Guards.lean:41](../lean/refine/AspisRR174Guards.lean#L41)

```lean
theorem child_guards_length (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) : (childGuards σ b H n i).length + 1 = 2^n
```

[AspisRR174Guards.lean:56](../lean/refine/AspisRR174Guards.lean#L56)

```lean
theorem campaign_guard_census (σ τ : Leaf → Nat → State) (b c : Leaf) (H : Bytes → State) :
    (saltGuards σ b 18 0).length + (saltGuards τ c 18 0).length = saltGuardCount ∧
    (childGuards σ b H 18 0).length + (childGuards τ c H 18 0).length = childGuardCount
```

[AspisRR174Guards.lean:71](../lean/refine/AspisRR174Guards.lean#L71)

```lean
theorem salt_guard_not_boundary (b : Leaf) (H : Bytes → State) :
    (∃ v ∈ Round170.treeGuards (fun _ _ => 0) b H 0 0,
      Round56.SuppliedLabel (bytes (0:State)) v) ∧
    ¬ Round167.boundaryDanger (fun _ : Fin B => (1:State))
      (fun _ : Fin 2 => (1:State)) Round168.seedCandidate (bytes (0:State))
```

## AspisRR174Continuation

[AspisRR174Continuation.lean:30](../lean/refine/AspisRR174Continuation.lean#L30)

```lean
theorem honest_pair_eval (tape : Nat → State) (H : Bytes → State) :
    eval H (honestPair tape) =
      (pairLog tape H,((Round168.Fixed.firstTrack tape H).2.1.reply,
        (Round168.Fixed.secondTrack tape H).2.1.reply))
```

[AspisRR174Continuation.lean:45](../lean/refine/AspisRR174Continuation.lean#L45)

```lean
theorem two_call_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (twoCallProgram tape post) =
      let suffix := eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)
      (pairLog tape H ++ suffix.1,suffix.2)
```

[AspisRR174Continuation.lean:55](../lean/refine/AspisRR174Continuation.lean#L55)

```lean
theorem honest_pair_phases (tape : Nat → State) (H : Bytes → State) :
    pairLog tape H =
      Round168.Fixed.sampleLog tape H 0 ++
      (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
        (Round156.base 0) H 18 0 ++
       Round173.semanticLog H Round155.fixedPublic
         (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0) ++
       [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
          H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
        (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
          H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))]) ++
      Round168.Fixed.sampleLog tape H 1 ++
      (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
        (Round156.base 1) H 18 0 ++
       Round173.semanticLog H Round155.fixedPublic
         (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0) ++
       [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
          H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
        (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
          H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))])
```

[AspisRR174Continuation.lean:79](../lean/refine/AspisRR174Continuation.lean#L79)

```lean
theorem two_call_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State O → ℚ) :
    let p := twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        Round171.renewalMean (Round172.logicalReads (stagedTable coins salt labels) p)
          (fun r => score r.2))
      else Round171.renewalMean
        (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable) p)
        (fun r => score r.2))
```
