# Round 166 theorem statements

All locations are repository-relative. All results are model theorems.

## AspisRR166AdaptiveLaw.lean

`AspisRR.Round166.adaptive_presampling` — `docs/research/future-version/lean/refine/AspisRR166AdaptiveLaw.lean:17`

```lean
theorem adaptive_presampling (N B : Nat) (first : Fin N → I)
    (second : (Fin N → A) → Fin B → I) (good : (Fin N → A) → Prop)
    (firstDistinct : Function.Injective first)
    (secondDistinct : ∀ s, good s → Function.Injective (second s))
    (separate : ∀ s, good s → ∀ i j, first i ≠ second s j)
    (p : Program I A O) (t : Table I A)
    (firstFresh : ∀ i, t (first i) = none)
    (secondFresh : ∀ s, good s → ∀ j, t (second s j) = none)
    (score : View I A O → ℚ) :
    lazyMean p t score = mean (fun s : Fin N → A =>
      if good s then mean (fun labels : Fin B → A =>
        lazyMean p (Round102.install (second s) labels (Round102.install first s t)) score)
      else lazyMean p (Round102.install first s t) score)
```

`AspisRR.Round166.adaptive_event_log_law` — `docs/research/future-version/lean/refine/AspisRR166AdaptiveLaw.lean:43`

```lean
theorem adaptive_event_log_law
    (T : VisitTrace.Trace PVSim.Round23.Provenance.SRun (AspisRR.Outcome × Bool))
    (N B : Nat) (derive : Fin N → AspisV8R19.DuplexFrames.Bytes)
    (leaf : (Fin N → State) → Fin B → AspisV8R19.DuplexFrames.Bytes)
    (good : (Fin N → State) → Prop)
    (deriveDistinct : Function.Injective derive)
    (leafDistinct : ∀ s, good s → Function.Injective (leaf s))
    (separate : ∀ s, good s → ∀ i j, derive i ≠ leaf s j)
    (E : Round56.Observation → Prop) :
    Round154.mass T E = mean (fun salt : Fin N → State =>
      if good salt then mean (fun labels : Fin B → State =>
        lazyMean (Round104.materialize T)
          (Round102.install (leaf salt) labels (Round102.install derive salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize T) (Round102.install derive salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0))
```

`AspisRR.Round166.staged_answers` — `docs/research/future-version/lean/refine/AspisRR166AdaptiveLaw.lean:64`

```lean
theorem staged_answers (N B : Nat) (first : Fin N → I) (second : Fin B → I)
    (fd : Function.Injective first) (sd : Function.Injective second)
    (separate : ∀ i j, first i ≠ second j)
    (s : Fin N → A) (labels : Fin B → A) (t : Table I A) (H : I → A) :
    (∀ i, complete (Round102.install second labels (Round102.install first s t)) H
      (first i) = s i) ∧
    (∀ j, complete (Round102.install second labels (Round102.install first s t)) H
      (second j) = labels j)
```

## AspisRR166Publication.lean

`AspisRR.Round166.Publication.code_eval` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:23`

```lean
theorem code_eval (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    eval H (code f σ b seed x h) =
      ((eval H (Round163Core.code σ b seed x h)).1,
        publish f x (eval H (Round163Core.code σ b seed x h)).2)
```

`AspisRR.Round166.Publication.classified` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:32`

```lean
theorem classified (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    Round89.HonestRunsClassified (code f σ b)
```

`AspisRR.Round166.Publication.provider` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:52`

```lean
theorem provider (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (code f σ b)
```

`AspisRR.Round166.Publication.sourceBudget` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:60`

```lean
theorem sourceBudget (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    Round71.SourceOpeningBudget (code f σ b)
```

`AspisRR.Round166.Publication.law` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:71`

```lean
theorem law (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (runs f σ b)) 1 (code f σ b)
```

`AspisRR.Round166.Publication.copied_commit` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:101`

```lean
theorem copied_commit (j : Nat) (x : Public) (r : SRun) (t : Tree)
    (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.commit t l v p c o)) :
    (copyAt j x r).stored = bytes l.label
```

`AspisRR.Round166.Publication.copied_hidden_unshown` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:115`

```lean
theorem copied_hidden_unshown (x : Public) (l : Leaf) :
    (copiedHidden x l).call.reply = some {Round155.fallback x with stored
```

`AspisRR.Round166.Publication.staged_publication_counterexample` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:131`

```lean
theorem staged_publication_counterexample :
    (∀ salt : State, ([] : Bytes) ≠ [16] ++ bytes salt) ∧
    (∀ salt label : State, bytes label ≠ [16] ++ bytes salt) ∧
    mean (fun salt : State => mean (fun label : State =>
      if Round56.SuppliedLabel (bytes label) label then (1:ℚ) else 0)) = 1 ∧
    ¬ ((1:ℚ) ≤ 64 / (2:ℚ)^256)
```

`AspisRR.Round166.Publication.installed_copy_probability` — `docs/research/future-version/lean/refine/AspisRR166Publication.lean:157`

```lean
theorem installed_copy_probability :
    mean (fun salt : Fin 1 → State => mean (fun labels : Fin 1 → State =>
      lazyMean copyProgram
        (Round102.install (fun _ : Fin 1 => [16] ++ bytes (salt 0)) labels
          (Round102.install (fun _ : Fin 1 => ([] : Bytes)) salt emptyTable))
        (fun r => if r.2 = bytes (labels 0) then (1:ℚ) else 0))) = 1
```

## AspisRR166SaltHit.lean

`AspisRR.Round166.leaf_touch_salt_window` — `docs/research/future-version/lean/refine/AspisRR166SaltHit.lean:15`

```lean
theorem leaf_touch_salt_window (salt : Fin Round163.N → State) (i : Fin Round163.N)
    (input : Bytes) (touch : input = leafAddress salt i) :
    Round56.SuppliedLabel input (salt i)
```

`AspisRR.Round166.fixed_derivation_hit_mass` — `docs/research/future-version/lean/refine/AspisRR166SaltHit.lean:35`

```lean
theorem fixed_derivation_hit_mass (n : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (address : Bytes) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc (.hash address (fun _ => adv))
        0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round154.mass T (firstDerivationHit address) = 1
```

## AspisRR166SaltedAddresses.lean

`AspisRR.Round166.leafAddress_length` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:20`

```lean
theorem leafAddress_length (salt : Fin Round163.N → State) (i : Fin Round163.N) :
    (leafAddress salt i).length = 514
```

`AspisRR.Round166.derivation_length` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:25`

```lean
theorem derivation_length (i : Fin Round163.N) : (Round163.address i).length = 138
```

`AspisRR.Round166.derivation_leaf_separate` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:28`

```lean
theorem derivation_leaf_separate (salt : Fin Round163.N → State)
    (i j : Fin Round163.N) : Round163.address i ≠ leafAddress salt j
```

`AspisRR.Round166.leafAddress_injective` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:35`

```lean
theorem leafAddress_injective (salt : Fin Round163.N → State)
    (distinct : Function.Injective salt) : Function.Injective (leafAddress salt)
```

`AspisRR.Round166.satisfier_adaptive_law` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:46`

```lean
theorem satisfier_adaptive_law (D : LiteralByteProtocol.Decoder)
    (E : Round56.Observation → Prop) :
    Round154.mass (Round163.T D) E = mean (fun salt : Fin Round163.N → State =>
      if Function.Injective salt then mean (fun labels : Fin Round163.N → State =>
        lazyMean (Round104.materialize (Round163.T D))
          (Round102.install (leafAddress salt) labels
            (Round102.install Round163.address salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (Round163.T D))
        (Round102.install Round163.address salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0))
```

`AspisRR.Round166.noninjective_salt_bound` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:69`

```lean
theorem noninjective_salt_bound (N : Nat) :
    mean (fun salt : Fin N → State =>
      if ¬ Function.Injective salt then (1:ℚ) else 0) ≤ Round160.duplicateEps N
```

`AspisRR.Round166.actual_leaf_address` — `docs/research/future-version/lean/refine/AspisRR166SaltedAddresses.lean:99`

```lean
theorem actual_leaf_address (salt labels : Fin Round163.N → State)
    (distinct : Function.Injective salt) (H : Bytes → State)
    (i : Fin Round163.N) :
    let K := complete (Round102.install (leafAddress salt) labels
      (Round102.install Round163.address salt emptyTable)) H
    Round163.indexedAddress (Round156.base (i.val / Round163.L)) K
      (i.val % Round163.L) = leafAddress salt i
```

## AspisRR166StoppedObstruction.lean

`AspisRR.Round166.fresh_cached_right` — `docs/research/future-version/lean/refine/AspisRR166StoppedObstruction.lean:14`

```lean
theorem fresh_cached_right (D : I → I → (A ≃ A) → Prop) (i : I)
    (p : A → Program I A O) (q : Program I A O) (t u : Table I A) (a : A)
    (cached : t i = some a) (coverage : FreshCoverage D (.ask i p) q t u) :
    u i = some a
```

`AspisRR.Round166.stopped_cached_right` — `docs/research/future-version/lean/refine/AspisRR166StoppedObstruction.lean:26`

```lean
theorem stopped_cached_right (D : I → I → (A ≃ A) → Prop) (i : I)
    (p : A → Program I A (Option O)) (q : Program I A (Option O))
    (t u : Table I A) (a : A) (cached : t i = some a)
    (coverage : Round132.StoppedCoverage D (.ask i p) q t u) : u i = some a
```

`AspisRR.Round166.installed_read_no_stopped_reference` — `docs/research/future-version/lean/refine/AspisRR166StoppedObstruction.lean:43`

```lean
theorem installed_read_no_stopped_reference (i : Bytes)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (q : Program Bytes State (Option Unit)) (u : Table Bytes State) :
    ¬ (∀ label : State, Round132.StoppedCoverage D
      (.ask i (fun _ => .done (some ()))) q (put emptyTable i label) u)
```

`AspisRR.Round166.discarded_read_public_law` — `docs/research/future-version/lean/refine/AspisRR166StoppedObstruction.lean:59`

```lean
theorem discarded_read_public_law (i : Bytes) (label : State) :
    lazyMean (.ask i (fun _ : State => .done (some ()))) (put emptyTable i label)
      (fun r => if r.2 = some () then (1:ℚ) else 0) = 1
```

## AspisRR166TerminalTeeth.lean

`AspisRR.Round166.satisfier_terminal_target` — `docs/research/future-version/lean/refine/AspisRR166TerminalTeeth.lean:18`

```lean
theorem satisfier_terminal_target (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (Round163.T D) (Round164.TerminalArm D) ∧
    mass (Round163.T D) (Round164.TerminalArm D) ≤
      6 * 1574126^2 / (256^32 : ℚ) ∧
    Round165.TerminalOnly.TerminalMissingTarget (Round163.T D) D
      (Round164.missingEps 524288 0 1)
```

`AspisRR.Round166.satisfier_terminal_eps_lt_one` — `docs/research/future-version/lean/refine/AspisRR166TerminalTeeth.lean:31`

```lean
theorem satisfier_terminal_eps_lt_one : Round164.missingEps 524288 0 1 < 1
```

`AspisRR.Round166.satisfier_END` — `docs/research/future-version/lean/refine/AspisRR166TerminalTeeth.lean:36`

```lean
theorem satisfier_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins)
    (eps_outside : ℚ) (outside : OutsideTarget (Round163.T D) D eps_outside) :
    weakMass (erase (Round163.T D)) ≤
      lazyMean (erase (Round163.T D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round163.T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round164.missingEps 524288 0 1 + 6*1574126^2/(256^32 : ℚ) +
      (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + eps_outside
```
