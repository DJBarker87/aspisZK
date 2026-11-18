# Round131 exact declarations

Namespace: `AspisRR.Round131`. All are model definitions/theorems.
No emitted-code refinement or complete-game mass theorem is claimed.

### HiddenLabelQuery — AspisRR131HiddenQueryCounting.lean:20

```lean
def HiddenLabelQuery (reads : List (VisitTrace.Origin × Bytes))
    (honest shown : Nat → List State) : Prop :=
  ∃ k origin input label, reads[k]? = some (origin,input) ∧
    Round80.NonHonest origin ∧ label ∈ honest k ∧ label ∉ shown k ∧
    Round56.SuppliedLabel input label

/-- One fixed finite input, independent of the hidden draw. No size bound on
arbitrary non-honest query inputs is present in the requested event. -/
def exhaustiveInput : Bytes := (Finset.univ.toList : List State).flatMap bytes
```

### exhaustiveInput — AspisRR131HiddenQueryCounting.lean:28

```lean
def exhaustiveInput : Bytes := (Finset.univ.toList : List State).flatMap bytes
```

### exhaustive_contains — AspisRR131HiddenQueryCounting.lean:31

```lean
theorem exhaustive_contains (label : State) :
    Round56.SuppliedLabel exhaustiveInput label
```

### first_read_hits — AspisRR131HiddenQueryCounting.lean:48

```lean
theorem first_read_hits (label : State) :
    HiddenLabelQuery [(.adversary,exhaustiveInput)]
      (fun _ => [label]) (fun _ => [])
```

### first_read_mass — AspisRR131HiddenQueryCounting.lean:56

```lean
theorem first_read_mass :
    mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,exhaustiveInput)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0) = 1
```

### requested_bound_false — AspisRR131HiddenQueryCounting.lean:65

```lean
theorem requested_bound_false :
    ¬ (mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,exhaustiveInput)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0)
      ≤ ((1+0:ℚ)*1)/(2:ℚ)^256)
```

### two_window_contains — AspisRR131HiddenQueryCounting.lean:74

```lean
theorem two_window_contains (a b : State) :
    Round56.SuppliedLabel (bytes a ++ bytes b) a ∧
    Round56.SuppliedLabel (bytes a ++ bytes b) b
```

### two_window_lower — AspisRR131HiddenQueryCounting.lean:85

```lean
theorem two_window_lower (a b : State) (different : a ≠ b) :
    2/(2:ℚ)^256 ≤ mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0)
```

### two_window_bound_false — AspisRR131HiddenQueryCounting.lean:118

```lean
theorem two_window_bound_false (a b : State) (different : a ≠ b) :
    ¬ (mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0)
      ≤ ((1+0:ℚ)*1)/(2:ℚ)^256)
```

### stopped_prefix_transport — AspisRR131HiddenQueryCounting.lean:131

```lean
theorem stopped_prefix_transport (f : Bytes → State → ℚ) :
    mean (fun label : State =>
      lazyMean (.done exhaustiveInput : Program Bytes State Bytes) emptyTable
        (fun r => f r.2 label)) =
    mean (fun _ : State => mean (fun label : State =>
      lazyMean (.done exhaustiveInput : Program Bytes State Bytes) emptyTable
        (fun r => f r.2 label)))
```
