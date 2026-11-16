# Round 4 full statements

All results below are mathematical/shared-table model lemmas, not emitted-client refinements.

## AspisRRReadScope

docs/research/future-version/lean/refine/AspisRRReadScope.lean:13

```lean
def PoleSetBound {K : Type} (poles : Witness → History → Finset K) : Prop :=
  ∀ x w h, AspisR1.LiteralProtocol.relation x w → (poles w h).card ≤ 856
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:24

```lean
def S6 (S : Simulator) (own : Public → History → CallRecord → List Bytes) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ∈ own x h ow.1 ∨ h.table av.1 = none
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:30

```lean
def extra (h : History) (r : CallRecord) : List Bytes :=
  ((r.log ++ r.programmed).map Prod.fst).filter (fun a => decide (h.table a = none))
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:33

```lean
theorem scope_cover (S : Simulator) (own : Public → History → CallRecord → List Bytes)
    (hs : S6 S own) (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ∈ own x h ow.1 ++ extra h ow.1 := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:47

```lean
theorem scoped_L1 (S : Simulator) (own : Public → History → CallRecord → List Bytes)
    (hs : S6 S own) (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (own x h ow.1 ++ extra h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s) := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:58

```lean
theorem bytes_injective : Function.Injective bytes := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:63

```lean
def badStates (reads : List Bytes) : Finset State :=
  Finset.univ.filter (fun s => BadState reads (bytes s))
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:67

```lean
theorem filtered_card_le {A B : Type} [Fintype A] [DecidableEq B]
    (encode : A → B) (target : Finset B) (p : A → Prop) [DecidablePred p]
    (hit : ∀ a, p a → encode a ∈ target) (inj : Function.Injective encode) :
    (Finset.univ.filter p).card ≤ target.card := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:77

```lean
theorem badStates_card (reads : List Bytes) :
    (badStates reads).card ≤ reads.length := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:85

```lean
theorem uniform_alias_charge (reads : List Bytes) :
    mean (fun s : State => if BadState reads (bytes s) then (1 : ℚ) else 0) ≤
      (reads.length : ℚ) / (256 : ℚ)^32 := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:99

```lean
theorem lazy_state_charge (reads : List Bytes) (a : Bytes)
    (t : AspisV8PairedCommitment.Table Bytes State) (ha : t a = none) :
    lazyMean (.ask a (fun s : State => .done s)) t
      (fun r => if BadState reads (bytes r.2) then (1 : ℚ) else 0) ≤
        (reads.length : ℚ) / (256 : ℚ)^32 := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:109

```lean
theorem budget_alias_charge (reads : List Bytes) (Q_H Q_P a c : Nat)
    (budget : reads.length ≤ Q_H + Q_P * a * c) :
    mean (fun s : State => if BadState reads (bytes s) then (1 : ℚ) else 0) ≤
      ((Q_H + Q_P * a * c : Nat) : ℚ) / (256 : ℚ)^32 := by
```

docs/research/future-version/lean/refine/AspisRRReadScope.lean:119

```lean
theorem next_pair_off_charge (tr : List (Bytes × State)) (H : Bytes → State)
    (s : State)
    (good : ¬ BadState ((tr ++ calls H s).map Prod.fst) (bytes (step H s).2)) :
    Fresh (tr.map Prod.fst) (bytes (step H s).2) ∧
      bytes (step H s).2 ≠ bytes s := by
```

## AspisRRRejectedReachability

docs/research/future-version/lean/refine/AspisRRRejectedReachability.lean:17

```lean
theorem predictable_cached (pub : Bytes) (t : Table Bytes State)
    (H : Bytes → State) (v : State) :
    eval (complete (put t pub v) H) (publicDigest pub) = ([(pub,v)],v) := by
```

docs/research/future-version/lean/refine/AspisRRRejectedReachability.lean:24

```lean
theorem resampling_observable (pub : Bytes) (t : Table Bytes State)
    (H : Bytes → State) (v w : State) (hne : v ≠ w) :
    (eval (complete (put t pub v) H) (publicDigest pub)).2 ≠
      (eval (complete (put t pub w) H) (publicDigest pub)).2 := by
```

docs/research/future-version/lean/refine/AspisRRRejectedReachability.lean:33

```lean
theorem retained_log (pub : Bytes) (h : History) (H : Bytes → State) :
    (eval H (Operational.track (publicDigest pub) h)).2.2.log =
      h.log ++ [(pub,H pub)] := by
```

## AspisRRScopePrefetch

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:20

```lean
theorem prefetch_trace (H : Bytes → State) (pub : Bytes) (root : State) :
    let u := H (publicInit pub root)
    let v := H (rowZero u)
    let w := H (squeeze (bytes v))
    eval H (prefetch pub root) =
      ([(publicInit pub root,u), (rowZero u,v), (squeeze (bytes v),w)],w) := rfl

/-- The fresh branch of S6 permits EVERY address on the first empty-table
call, including the selected target's transcript. No own-transcript address
is used to justify these reads. -/
theorem empty_scope (log programmed : List (Bytes × State)) :
    ∀ av ∈ log ++ programmed,
      av.1 ∈ ([] : List Bytes) ∨ (fun _ : Bytes => (none : Option State)) av.1 = none := by
```

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:30

```lean
theorem empty_scope (log programmed : List (Bytes × State)) :
    ∀ av ∈ log ++ programmed,
      av.1 ∈ ([] : List Bytes) ∨ (fun _ : Bytes => (none : Option State)) av.1 = none := by
```

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:39

```lean
theorem target_not_fresh (H : Bytes → State) (pub : Bytes) (root : State) :
    ¬ Fresh ((eval H (prefetch pub root)).1.map Prod.fst)
      (bytes (H (rowZero (H (publicInit pub root))))) := by
```

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:55

```lean
theorem example_distinct_addresses (pub : Bytes) (root : State) :
    publicInit pub root ≠ rowZero s0 ∧
    publicInit pub root ≠ squeeze (bytes s1) ∧
    rowZero s0 ≠ squeeze (bytes s1) := by
```

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:66

```lean
theorem example_distinct_outputs : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 := by
```

docs/research/future-version/lean/refine/AspisRRScopePrefetch.lean:73

```lean
theorem collision_free_prefetch (pub : Bytes) (root : State) :
    eval (collisionFreeExample pub root) (prefetch pub root) =
      ([(publicInit pub root,s0), (rowZero s0,s1), (squeeze (bytes s1),s2)],s2) := by
```
