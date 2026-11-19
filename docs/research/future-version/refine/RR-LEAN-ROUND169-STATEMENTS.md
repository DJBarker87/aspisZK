# Round 169 theorem statements

All declarations are MODEL results in namespace `AspisRR.Round169`. The source imports, open namespaces, local instances and definitions give the notation below. `O` is an arbitrary output type in the suffix theorems. No emitted-source refinement is asserted.

## `boundary_alias_bound`

Location: [AspisRR169AliasBudget.lean:31](../lean/refine/AspisRR169AliasBudget.lean#L31).

```lean
theorem boundary_alias_bound (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ)
    (unit : ∀ roots view, 0 ≤ score roots view ∧ score roots view ≤ 1) :
    mean (fun left : State => mean (fun right : State => actualBoundary left right p score)) ≤
      mean (fun left : State => mean (fun right : State => referenceBoundary left right p score)) +
        1/(2:ℚ)^256
```

## `campaign_zero_leaf`

Location: [AspisRR169CampaignAlias.lean:23](../lean/refine/AspisRR169CampaignAlias.lean#L23).

```lean
theorem campaign_zero_leaf (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt)
    (H : Bytes → State) (position : Nat) (bound : position < Round168.Fixed.L) :
    zeroLeafOracle coins salt H
      (Round168.Fixed.indexedAddress (Round168.expand (Round168.decodeCoins coins))
        (Round156.base 0) (zeroLeafOracle coins salt H) position) = 0
```

## `campaign_honest_parent_alias`

Location: [AspisRR169CampaignAlias.lean:46](../lean/refine/AspisRR169CampaignAlias.lean#L46).

```lean
theorem campaign_honest_parent_alias (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt) (H : Bytes → State) :
    let K := zeroLeafOracle coins salt H
    let t := Round168.expand (Round168.decodeCoins coins)
    let value := Round168.Fixed.indexedValue t (Round156.base 0) K
    Fixed.nodeAddress (value 0 2) (value 0 3) =
      Fixed.nodeAddress (value 0 4) (value 0 5)
```

## `deriveFour_length`

Location: [AspisRR169FourLeaves.lean:29](../lean/refine/AspisRR169FourLeaves.lean#L29).

```lean
theorem deriveFour_length (secret : PairTape) (i : Fin 4) : (deriveFour secret i).length = 138
```

## `leafFour_length`

Location: [AspisRR169FourLeaves.lean:32](../lean/refine/AspisRR169FourLeaves.lean#L32).

```lean
theorem leafFour_length (salt : FourTape) (i : Fin 4) : (leafFour salt i).length = 514
```

## `deriveFour_injective`

Location: [AspisRR169FourLeaves.lean:36](../lean/refine/AspisRR169FourLeaves.lean#L36).

```lean
theorem deriveFour_injective (secret : PairTape) : Function.Injective (deriveFour secret)
```

## `leafFour_injective`

Location: [AspisRR169FourLeaves.lean:45](../lean/refine/AspisRR169FourLeaves.lean#L45).

```lean
theorem leafFour_injective (salt : FourTape) (good : Function.Injective salt) :
    Function.Injective (leafFour salt)
```

## `four_separate`

Location: [AspisRR169FourLeaves.lean:53](../lean/refine/AspisRR169FourLeaves.lean#L53).

```lean
theorem four_separate (secret : PairTape) (salt : FourTape) (i j : Fin 4) :
    deriveFour secret i ≠ leafFour salt j
```

## `four_presampling`

Location: [AspisRR169FourLeaves.lean:62](../lean/refine/AspisRR169FourLeaves.lean#L62).

```lean
theorem four_presampling (secret : PairTape) (score : State × State → ℚ) :
    lazyMean (honestFour secret) emptyTable (fun r => score r.2) =
      mean (fun salt : FourTape => if Function.Injective salt then
        mean (fun labels : FourTape => lazyMean (honestFour secret)
          (Round102.install (leafFour salt) labels
            (Round102.install (deriveFour secret) salt emptyTable)) (fun r => score r.2))
      else lazyMean (honestFour secret) (Round102.install (deriveFour secret) salt emptyTable)
        (fun r => score r.2))
```

## `four_staged_publication`

Location: [AspisRR169FourLeaves.lean:87](../lean/refine/AspisRR169FourLeaves.lean#L87).

```lean
theorem four_staged_publication (secret : PairTape) (salt : FourTape) (labels : PairTape)
    (good : Function.Injective salt) (score : State × State → ℚ) :
    lazyMean (honestFour secret)
      (Round102.install (leafFour salt) (fourLabels labels)
        (Round102.install (deriveFour secret) salt emptyTable)) (fun r => score r.2) =
      lazyMean (publishParents (labels 0) (labels 1)) emptyTable (fun r => score r.2)
```

## `four_leaf_publication_counterexample`

Location: [AspisRR169FourLeaves.lean:123](../lean/refine/AspisRR169FourLeaves.lean#L123).

```lean
theorem four_leaf_publication_counterexample (secret : PairTape) (salt : FourTape)
    (good : Function.Injective salt) :
    let staged := fun labels : PairTape => lazyMean (honestFour secret)
      (Round102.install (leafFour salt) (fourLabels labels)
        (Round102.install (deriveFour secret) salt emptyTable))
      (fun r => if r.2.1 = r.2.2 then (1:ℚ) else 0)
    staged (fun _ => 0) = 1 ∧
      staged (fun i => if i = 0 then (fun _ => 1) else 0) = 1/(2:ℚ)^256
```

## `fresh_roots_law`

Location: [AspisRR169FreshRoots.lean:15](../lean/refine/AspisRR169FreshRoots.lean#L15).

```lean
theorem fresh_roots_law (left right : State) (different : right ≠ left)
    (score : State × State → ℚ) :
    lazyMean (publishParents left right) emptyTable (fun r => score r.2) =
      mean (fun rootLeft : State => mean (fun rootRight : State => score (rootLeft,rootRight)))
```

## `fresh_roots_boundary_blindness`

Location: [AspisRR169FreshRoots.lean:26](../lean/refine/AspisRR169FreshRoots.lean#L26).

```lean
theorem fresh_roots_boundary_blindness {O : Type}
    (left right : State) (different : right ≠ left)
    (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ) :
    let danger := fun input => Round56.SuppliedLabel input left ∨ Round56.SuppliedLabel input right
    lazyMean (publishParents left right) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p r.2)) (Round167.cacheWrites r.1 emptyTable)
        (score r.2)) =
      mean (fun rootLeft : State => mean (fun rootRight : State =>
        lazyMean (Round167.stopBefore danger (p (rootLeft,rootRight))) emptyTable
          (score (rootLeft,rootRight))))
```

## `honest_parent_alias_mass`

Location: [AspisRR169FreshRoots.lean:53](../lean/refine/AspisRR169FreshRoots.lean#L53).

```lean
theorem honest_parent_alias_mass :
    mean (fun left : State => mean (fun right : State =>
      if right = left then (1:ℚ) else 0)) = 1/(2:ℚ)^256
```

## `no_common_publication_law`

Location: [AspisRR169FreshRoots.lean:64](../lean/refine/AspisRR169FreshRoots.lean#L64).

```lean
theorem no_common_publication_law :
    ¬ ∃ law : (State × State → ℚ) → ℚ,
      ∀ left right score,
        lazyMean (publishParents left right) emptyTable (fun r => score r.2) = law score
```

## `derive_length`

Location: [AspisRR169Honest.lean:34](../lean/refine/AspisRR169Honest.lean#L34).

```lean
theorem derive_length (secret : PairTape) (i : Fin 2) : (derive secret i).length = 138
```

## `leaf_length`

Location: [AspisRR169Honest.lean:37](../lean/refine/AspisRR169Honest.lean#L37).

```lean
theorem leaf_length (salt : PairTape) (i : Fin 2) : (leaf salt i).length = 514
```

## `derive_injective`

Location: [AspisRR169Honest.lean:40](../lean/refine/AspisRR169Honest.lean#L40).

```lean
theorem derive_injective (secret : PairTape) : Function.Injective (derive secret)
```

## `leaf_injective`

Location: [AspisRR169Honest.lean:46](../lean/refine/AspisRR169Honest.lean#L46).

```lean
theorem leaf_injective (salt : PairTape) (good : Function.Injective salt) :
    Function.Injective (leaf salt)
```

## `derive_leaf_separate`

Location: [AspisRR169Honest.lean:54](../lean/refine/AspisRR169Honest.lean#L54).

```lean
theorem derive_leaf_separate (secret salt : PairTape) (i j : Fin 2) :
    derive secret i ≠ leaf salt j
```

## `honest_presampling`

Location: [AspisRR169Honest.lean:65](../lean/refine/AspisRR169Honest.lean#L65).

```lean
theorem honest_presampling (secret : PairTape) (score : State × State → ℚ) :
    lazyMean (honest secret) emptyTable (fun r => score r.2) =
      mean (fun salt : PairTape => if Function.Injective salt then
        mean (fun labels : PairTape => lazyMean (honest secret)
          (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
          (fun r => score r.2))
      else lazyMean (honest secret) (Round102.install (derive secret) salt emptyTable)
        (fun r => score r.2))
```

## `parents_fresh`

Location: [AspisRR169Honest.lean:86](../lean/refine/AspisRR169Honest.lean#L86).

```lean
theorem parents_fresh (left right : State) (t : Table Bytes State)
    (freshLeft : t (Fixed.nodeAddress left 0) = none)
    (freshRight : t (Fixed.nodeAddress right 0) = none) (score : State × State → ℚ) :
    lazyMean (publishParents left right) t (fun r => score r.2) =
      lazyMean (publishParents left right) emptyTable (fun r => score r.2)
```

## `honest_staged_publication`

Location: [AspisRR169Honest.lean:100](../lean/refine/AspisRR169Honest.lean#L100).

```lean
theorem honest_staged_publication (secret salt labels : PairTape)
    (good : Function.Injective salt) (score : State × State → ℚ) :
    lazyMean (honest secret)
      (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
      (fun r => score r.2) =
    lazyMean (publishParents (labels 0) (labels 1)) emptyTable (fun r => score r.2)
```

## `secret_salted_publication_counterexample`

Location: [AspisRR169Honest.lean:131](../lean/refine/AspisRR169Honest.lean#L131).

```lean
theorem secret_salted_publication_counterexample (secret salt : PairTape)
    (good : Function.Injective salt) :
    let staged := fun labels : PairTape =>
      lazyMean (honest secret)
        (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
        (fun r => if r.2.1 = r.2.2 then (1:ℚ) else 0)
    staged (fun _ => 0) = 1 ∧
    staged (fun i => if i = 0 then (fun _ => 1) else 0) = 1/(2:ℚ)^256
```

## `publication_test`

Location: [AspisRR169Publication.lean:23](../lean/refine/AspisRR169Publication.lean#L23).

```lean
theorem publication_test (left right : State) :
    lazyMean (publishParents left right) emptyTable equalRoots =
      lazyMean (Round167.parentTest left right) emptyTable
        (fun r => if r.2 then (1:ℚ) else 0)
```

## `publication_alias`

Location: [AspisRR169Publication.lean:32](../lean/refine/AspisRR169Publication.lean#L32).

```lean
theorem publication_alias (label : State) :
    lazyMean (publishParents label label) emptyTable equalRoots = 1
```

## `publication_distinct`

Location: [AspisRR169Publication.lean:39](../lean/refine/AspisRR169Publication.lean#L39).

```lean
theorem publication_distinct (left right : State) (different : right ≠ left) :
    lazyMean (publishParents left right) emptyTable equalRoots =
      1 / (Fintype.card State : ℚ)
```

## `publication_write_shape`

Location: [AspisRR169Publication.lean:46](../lean/refine/AspisRR169Publication.lean#L46).

```lean
theorem publication_write_shape (left right : State) (H : Bytes → State)
    (entry : Bytes × State) (mem : entry ∈ (eval H (publishParents left right)).1) :
    Round56.SuppliedLabel entry.1 left ∨ Round56.SuppliedLabel entry.1 right
```

## `empty_suffix_safe`

Location: [AspisRR169Publication.lean:56](../lean/refine/AspisRR169Publication.lean#L56).

```lean
theorem empty_suffix_safe (danger : Bytes → Prop) (roots : State × State) :
    Round167.stopBefore danger (.done roots : Program Bytes State (State × State)) =
      .done (some roots)
```

## `publication_blindness_counterexample`

Location: [AspisRR169Publication.lean:63](../lean/refine/AspisRR169Publication.lean#L63).

```lean
theorem publication_blindness_counterexample :
    lazyMean (publishParents 0 0) emptyTable equalRoots = 1 ∧
    lazyMean (publishParents (fun _ => 1) 0) emptyTable equalRoots =
      1/(2:ℚ)^256 ∧
    lazyMean (publishParents 0 0) emptyTable equalRoots ≠
      lazyMean (publishParents (fun _ => 1) 0) emptyTable equalRoots
```
