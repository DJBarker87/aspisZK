# Round 171 theorem statements

All statements are model theorems. Source locations below are repository relative.

## `indexed_root_issued`

`lean/refine/AspisRR171PublicationFinding.lean:16`

```lean
theorem indexed_root_issued (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) :
    (Fixed.nodeAddress (Round163Core.indexedValue σ b H n (2*i))
      (Round163Core.indexedValue σ b H n (2*i+1)),
      Round163Core.indexedValue σ b H (n+1) i) ∈
        Round163Core.indexedLog σ b H (n+1) i
```

## `campaign_root_issued`

`lean/refine/AspisRR171PublicationFinding.lean:29`

```lean
theorem campaign_root_issued (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) :
    (firstRootAddress t H,Round168.Fixed.indexedValue t (Round156.base 0) H 18 0) ∈
      (run H (Round168.Fixed.campaign t f D)).1
```

## `round168_leaf_ne_public_root`

`lean/refine/AspisRR171PublicationFinding.lean:51`

```lean
theorem round168_leaf_ne_public_root (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (iv : State) (j : Nat) (bound : j < Round168.Fixed.L)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q
      (run H (Round168.Fixed.campaign t f D))) :
    H (Round168.Fixed.indexedAddress t (Round156.base 0) H j) ≠
      Round168.Fixed.indexedValue t (Round156.base 0) H 18 0
```

## `oneLeaf_product`

`lean/refine/AspisRR171PublicationFinding.lean:91`

```lean
theorem oneLeaf_product (salt : State) (score : State × State → ℚ) :
    lazyMean (oneLeaf salt) emptyTable (fun r => score r.2) =
      mean (fun label : State => mean (fun root : State => score (label,root)))
```

## `rootSlice_denominator`

`lean/refine/AspisRR171PublicationFinding.lean:113`

```lean
theorem rootSlice_denominator (root : State) :
    mean (fun label : State => if label ≠ root then (1:ℚ) else 0) =
      1 - 1/(Fintype.card State : ℚ)
```

## `conditional_uniformity_counterexample`

`lean/refine/AspisRR171PublicationFinding.lean:125`

```lean
theorem conditional_uniformity_counterexample (root : State) :
    0 < mean (fun label : State => if label ≠ root then (1:ℚ) else 0) ∧
    rootSlice root (fun label => if label = root then (1:ℚ) else 0) = 0 ∧
    mean (fun label : State => if label = root then (1:ℚ) else 0) =
      1/(2:ℚ)^256 ∧
    rootSlice root (fun label => if label = root then (1:ℚ) else 0) ≠
      mean (fun label : State => if label = root then (1:ℚ) else 0)
```

## `renewalMean_const`

`lean/refine/AspisRR171FreshLaw.lean:28`

```lean
theorem renewalMean_const (p : Program I A O) (c : ℚ) :
    renewalMean p (fun _ => c) = c
```

## `renewalMean_mono`

`lean/refine/AspisRR171FreshLaw.lean:34`

```lean
theorem renewalMean_mono (p : Program I A O) (f g : View I A O → ℚ)
    (bound : ∀ r, f r ≤ g r) : renewalMean p f ≤ renewalMean p g
```

## `fresh_log_law`

`lean/refine/AspisRR171FreshLaw.lean:46`

```lean
theorem fresh_log_law (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t (fun r => if FreshLog t r.1 then score r else 0) =
      renewalMean p (fun r => if FreshLog t r.1 then score r else 0)
```

## `fresh_log_domination`

`lean/refine/AspisRR171FreshLaw.lean:64`

```lean
theorem fresh_log_domination (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) (positive : ∀ r, 0 ≤ score r) :
    lazyMean p t (fun r => if FreshLog t r.1 then score r else 0) ≤
      renewalMean p score
```

## `fresh_log_no_repeat`

`lean/refine/AspisRR171FreshLaw.lean:76`

```lean
theorem fresh_log_no_repeat (t : Table I A) (tr : List (I × A))
    (fresh : FreshLog t tr) (input : I) (cached : t input ≠ none) :
    input ∉ tr.map Prod.fst
```

## `fresh_log_nodup`

`lean/refine/AspisRR171FreshLaw.lean:92`

```lean
theorem fresh_log_nodup (t : Table I A) (tr : List (I × A))
    (fresh : FreshLog t tr) : (tr.map Prod.fst).Nodup
```

## `oneLeaf_off_collision_domination`

`lean/refine/AspisRR171FreshLaw.lean:104`

```lean
theorem oneLeaf_off_collision_domination
    (salt : State)
    (score : State × State → ℚ)
    (positive : ∀ r, 0 ≤ score r) :
    lazyMean (oneLeaf salt) emptyTable (fun r =>
      if r.2.1 ≠ r.2.2 then score r.2 else 0) ≤
      mean (fun label : State =>
        mean (fun root : State => score (label,root)))
```

## `publication_frontier_write_shape`

`lean/refine/AspisRR171FrontierBound.lean:30`

```lean
theorem publication_frontier_write_shape {B N R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin N → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin N → State) → Fin R → State)
    (extra : (Fin B → State) → (Fin N → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin B → State) (secret : Fin N → State) (H : Bytes → State) :
    let r
```

## `publication_frontier_first_bad_law`

`lean/refine/AspisRR171FrontierBound.lean:49`

```lean
theorem publication_frontier_first_bad_law {O : Type}
    {b n r : Nat}
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin b → State) (secret : Fin n → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger
```

## `publication_frontier_stopped_law`

`lean/refine/AspisRR171FrontierBound.lean:81`

```lean
theorem publication_frontier_stopped_law {O : Type} {b n r : Nat}
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin b → State) (secret : Fin n → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger
```

## `publication_frontier_bound`

`lean/refine/AspisRR171FrontierBound.lean:115`

```lean
theorem publication_frontier_bound {O : Type} (b n r W Q : Nat)
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin r → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤ W)
    (queries : ∀ (roots : Fin r → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ (W:ℚ)*b/(2:ℚ)^256 + (Q:ℚ)*n/(2:ℚ)^256
```

## `parent_frontier_membership`

`lean/refine/AspisRR171FrontierBound.lean:181`

```lean
theorem parent_frontier_membership (b n r : Nat) (left : Fin r → Fin b)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (decode : Bytes → Bytes) :
    PublicationFrontier left
      (fun labels secret i => Fixed.nodeAddress (labels (left i)) (right labels secret i))
      right (fun _ _ _ => []) decode
```

## `terminalEps_formula`

`lean/refine/AspisRR171End.lean:23`

```lean
theorem terminalEps_formula (B C_H k Q S : Nat) :
    terminalEps B C_H k Q S =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256
```

## `frontier_work_bound`

`lean/refine/AspisRR171End.lean:29`

```lean
theorem frontier_work_bound {O : Type} (B S R C_H k Q : Nat)
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (extra : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin R → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤
        64*(C_H+k*Round133.C_V))
    (queries : ∀ (roots : Fin R → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin B → State => mean (fun secret : Fin S → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ terminalEps B C_H k Q S
```

## `round168_charged_terminal`

`lean/refine/AspisRR171End.lean:55`

```lean
theorem round168_charged_terminal (coins : Fin Round168.coinCount)
    (D : LiteralByteProtocol.Decoder) :
    mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) ≤
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2
```

## `round168_END`

`lean/refine/AspisRR171End.lean:76`

```lean
theorem round168_END (coins : Fin Round168.coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (Round168.T coins D) D eps_outside) :
    weakMass (erase (Round168.T coins D)) ≤
      lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 +
      6*1574126^2/(256^32:ℚ) + eps_outside
```

## `round168_average_END`

`lean/refine/AspisRR171End.lean:106`

```lean
theorem round168_average_END (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, OutsideTarget (Round168.T coins D) D eps_outside) :
    mean (fun coins => weakMass (erase (Round168.T coins D))) ≤
      mean (fun coins => lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 +
      6*1574126^2/(256^32:ℚ) + eps_outside
```

## `complement_mass`

`lean/refine/AspisRR171Nonvacuity.lean:16`

```lean
theorem complement_mass (T : Trace SRun (Outcome × Bool))
    (E : Round56.Observation → Prop) :
    mass T (fun z => ¬ E z) + mass T E = 1
```

## `round168_clean_mass_positive`

`lean/refine/AspisRR171Nonvacuity.lean:31`

```lean
theorem round168_clean_mass_positive (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    0 < mass (Round168.campaign coins f D)
      (fun z => ¬ Round56.Collision iv Round168.Fixed.Q z)
```

## `round168_clean_oracle_exists`

`lean/refine/AspisRR171Nonvacuity.lean:48`

```lean
theorem round168_clean_oracle_exists (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    ∃ H : Bytes → State, ¬ Round56.Collision iv Round168.Fixed.Q
      (run H (Round168.campaign coins f D))
```

