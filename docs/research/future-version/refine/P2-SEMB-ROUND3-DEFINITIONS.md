# Round 3 predicate and interpretation audit

These definitions expose the bodies used in helper hypotheses and conclusions. They are definitions, not library contracts. Final table and active producers discharge their own invariants; no new contract is introduced.

## semBKeyLookup

AspisSemBCopyKeyPrefix.lean:8

```lean
noncomputable def semBKeyLookup {α β : Type} (key : α → β) (b : β) : Option α := by
  classical
  exact if h : ∃ a, key a=b then some (Classical.choose h) else none
```

## semBKeyPrefix

AspisSemBCopyKeyPrefix.lean:38

```lean
noncomputable def semBKeyPrefix {N : Nat} {β : Type} (key : Fin N → β) (processed : Nat) (b : β) : U8 :=
  match semBKeyLookup key b with
  | none => core.num.U8.MAX
  | some a => if a.val<processed then semBIndexByte a.val else core.num.U8.MAX
```

## SemBGroupPrefix

AspisSemBGroupTable.lean:52

```lean
def SemBGroupPrefix (a : SemBGroupTable) (processed : Nat) : Prop :=
  ∀ g l, semBGroupCell a g l=semBKeyPrefix semBGroupKey processed (g,l)
```

## SemBPatternPrefix

AspisSemBPatternBuild.lean:49

```lean
def SemBPatternPrefix (a : SemBPatternTable) (processed : Nat) : Prop :=
  ∀ g p l, semBPatternCell a g p l=semBKeyPrefix semBPatternKey processed (g,p,l)
```

## SemBTagRegistryAt

AspisSemBCopyTagPredicate.lean:8

```lean
def SemBTagRegistryAt (i : Fin 272) : Prop :=
  (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBTagHigh i).val ∧
    (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBNativeLink (semBTagLink i)).tag.val ∧
    (semBTagHigh i).val=(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row.val/16 ∧
    semBTagCoordinate i=semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
    semBTagOffset ⟨(semBTagCoordinate i).val,by have := (semBTagCoordinate i).isLt; omega⟩ ≤ i.val ∧
    i.val<semBTagOffset ⟨(semBTagCoordinate i).val+1,by have := (semBTagCoordinate i).isLt; omega⟩
```

## semBCopyRow

AspisSemBCopyResidual.lean:10

```lean
def semBCopyRow (row : CopyRowExtension) : R0P.CopyRowExtension QM31Exact :=
  ⟨fun j => absQM31 (arrayAt row.producer_values j),fun j => absQM31 (arrayAt row.producer_weights j),
    fun j => absQM31 (arrayAt row.consumer_values j),fun j => absQM31 (arrayAt row.consumer_weights j)⟩
```
