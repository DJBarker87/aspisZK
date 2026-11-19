# Round 175 theorem statements

All statements below are model statements. No source refinement or numerical terminal target is claimed.

## salts_injective

[AspisRR175CacheFinding.lean:32](../lean/refine/AspisRR175CacheFinding.lean#L32)

```lean
theorem salts_injective : Function.Injective saltVector
```

## target_salt

[AspisRR175CacheFinding.lean:42](../lean/refine/AspisRR175CacheFinding.lean#L42)

```lean
theorem target_salt : saltVector (Round174.hiddenCoord 0) = 0
```

## labels_injective

[AspisRR175CacheFinding.lean:48](../lean/refine/AspisRR175CacheFinding.lean#L48)

```lean
theorem labels_injective (tag : Fin 256) : Function.Injective (labels tag)
```

## labels_different

[AspisRR175CacheFinding.lean:60](../lean/refine/AspisRR175CacheFinding.lean#L60)

```lean
theorem labels_different : labels 1 0 ≠ labels 2 0
```

## target_address

[AspisRR175CacheFinding.lean:65](../lean/refine/AspisRR175CacheFinding.lean#L65)

```lean
theorem target_address : Round174.hiddenAddress saltVector 0 = query
```

## no_label_window

[AspisRR175CacheFinding.lean:74](../lean/refine/AspisRR175CacheFinding.lean#L74)

```lean
theorem no_label_window (tag : Fin 256) (j : Fin Round174.B) :
    ¬ Round56.SuppliedLabel query (labels tag j)
```

## no_seed_match

[AspisRR175CacheFinding.lean:87](../lean/refine/AspisRR175CacheFinding.lean#L87)

```lean
theorem no_seed_match : ¬ Round167.secretInput seeds Round168.seedCandidate query
```

## query_safe

[AspisRR175CacheFinding.lean:99](../lean/refine/AspisRR175CacheFinding.lean#L99)

```lean
theorem query_safe (tag : Fin 256) :
    ¬ Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate query
```

## retained_target

[AspisRR175CacheFinding.lean:107](../lean/refine/AspisRR175CacheFinding.lean#L107)

```lean
theorem retained_target (sample : Fin Round174.B → State) (H : Bytes → State) :
    let K
```

## retained_safe_read

[AspisRR175CacheFinding.lean:149](../lean/refine/AspisRR175CacheFinding.lean#L149)

```lean
theorem retained_safe_read (tag : Fin 256) (H : Bytes → State) :
    eval (complete (retained tag H) H)
      (Round167.stopBefore
        (Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate) suffix) =
      ([(query,labels tag 0)],some (labels tag 0))
```

## reference_transport_counterexample

[AspisRR175CacheFinding.lean:161](../lean/refine/AspisRR175CacheFinding.lean#L161)

```lean
theorem reference_transport_counterexample (H : Bytes → State) :
    Function.Injective saltVector ∧ Function.Injective (labels 1) ∧
    Function.Injective (labels 2) ∧
    (∀ tag : Fin 256,
      ¬ Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate query) ∧
    ¬ ∃ reference : View Bytes State (Option State),
      (∀ tag : Fin 256,
        eval (complete (retained tag H) H)
          (Round167.stopBefore
            (Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate) suffix) =
          reference)
```

## staged_parent_zero

[AspisRR175Reference.lean:19](../lean/refine/AspisRR175Reference.lean#L19)

```lean
theorem staged_parent_zero (tag : Fin 256) (left right : State) :
    complete (Round174.stagedTable coins saltVector (labels tag)) (fun _ => 0)
      (Fixed.nodeAddress left right) = 0
```

## staged_root_zero

[AspisRR175Reference.lean:40](../lean/refine/AspisRR175Reference.lean#L40)

```lean
theorem staged_root_zero (tag : Fin 256) (a : Fin 2) :
    let K
```

## public_replies_equal

[AspisRR175Reference.lean:49](../lean/refine/AspisRR175Reference.lean#L49)

```lean
theorem public_replies_equal (tag : Fin 256) :
    let K
```

## guard_must_cover_target

[AspisRR175Reference.lean:68](../lean/refine/AspisRR175Reference.lean#L68)

```lean
theorem guard_must_cover_target (danger : Bytes → Prop) (H : Bytes → State)
    (agree : ∀ input, ¬ danger input → retained 1 H input = retained 2 H input) :
    danger query
```

## safe_oracle_agreement_iff

[AspisRR175Reference.lean:83](../lean/refine/AspisRR175Reference.lean#L83)

```lean
theorem safe_oracle_agreement_iff (danger : I → Prop) (H K : I → A) :
    (∀ input, ¬ danger input → H input = K input) ↔
    (∀ p : Program I A A,
      eval H (Round167.stopBefore danger p) = eval K (Round167.stopBefore danger p))
```

## safe_tables_coverage

[AspisRR175Reference.lean:97](../lean/refine/AspisRR175Reference.lean#L97)

```lean
theorem safe_tables_coverage (danger : I → Prop)
    (D : I → I → (A ≃ A) → Prop) (identity : ∀ input, D input input (Equiv.refl A))
    (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input) :
    Round132.StoppedCoverage D (Round167.stopBefore danger p)
      (Round167.stopBefore danger p) t u
```

## guarded_cache_coverage

[AspisRR175Reference.lean:128](../lean/refine/AspisRR175Reference.lean#L128)

```lean
theorem guarded_cache_coverage (danger : I → Prop)
    (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O) :
    Round132.StoppedCoverage (fun i j e => i = j ∧ e = Equiv.refl A)
      (Round167.stopBefore danger p) (Round167.stopBefore danger p)
      (Round167.cacheWrites entries base) base
```

## tree_reference_coverage

[AspisRR175Reference.lean:140](../lean/refine/AspisRR175Reference.lean#L140)

```lean
theorem tree_reference_coverage {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) :
    let danger
```

## public_reference_transport_counterexample

[AspisRR175Audit.lean:17](../lean/refine/AspisRR175Audit.lean#L17)

```lean
theorem public_reference_transport_counterexample :
    ¬ ∃ reference : (Reply × Reply) → View Bytes State (Option State),
      ∀ tag : Fin 256,
        let H : Bytes → State
```
