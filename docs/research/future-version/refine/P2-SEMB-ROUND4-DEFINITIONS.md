# Round 4 interpretation definitions

These are local source-helper interpretations and arithmetic/counting definitions. None is a contract or a hypothesis carrying the evaluator conclusion. CanonQM31, absQM31, absSelectors and native/model registry definitions are reused from the accepted prior rounds and P0-ABS.

## semBSide

docs/research/future-version/lean/refine/AspisSemBEndpointAddress.lean:8

```lean
def semBSide (side : Bool) : Usize := if side then 2#usize else 0#usize
```

## semBEndpointHigh

docs/research/future-version/lean/refine/AspisSemBEndpointAddress.lean:10

```lean
def semBEndpointHigh (i : Fin 136) (side : Bool) : Fin 64 :=
  ⟨(semBNativeEndpoint i side).row.val/16,by
    have h := semB_copy_link_bounds i
    cases side <;> simp only [semBNativeEndpoint,Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

/-- All endpoint addresses are width-generic, with no wrapping or masked shift. -/
```

## semBTagGroup

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:18

```lean
def semBTagGroup (i : Fin 136) (side : Bool) : Usize :=
  if side then Usize.wrapping_add 2#usize (UScalar.cast .Usize (semBNativeLink i).consumer.slot)
  else UScalar.cast .Usize (semBNativeLink i).producer.slot
```

## semBTagLocal

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:22

```lean
def semBTagLocal (i : Fin 136) (side : Bool) : Usize :=
  UScalar.cast .Usize (semBNativeEndpoint i side).row &&& 15#usize
```

## semBTagCoord

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:25

```lean
def semBTagCoord (i : Fin 136) (side : Bool) : Usize :=
  Usize.ofNat (semBEndpointGroup i side).val (by have := (semBEndpointGroup i side).isLt; scalar_tac)

/-- The exact table reads used by the offset counter, using casts rather than
From at the same bounded registry endpoints. -/
```

## semBTagCountTerm

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:8

```lean
def semBTagCountTerm (c k : Nat) : Nat :=
  if h : k<136 then (if c=(semBEndpointGroup ⟨k,h⟩ false).val then 1 else 0)+
    (if c=(semBEndpointGroup ⟨k,h⟩ true).val then 1 else 0) else 0
```

## semBTagCount

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:12

```lean
def semBTagCount (n c : Nat) : Nat := ((List.range n).map (semBTagCountTerm c)).sum
```

## semBTagDotValue

docs/research/future-version/lean/refine/AspisSemBTagDot.lean:11

```lean
noncomputable def semBTagDotValue (s : Selectors) (c : Fin 30) : QM31Exact :=
  let a := semBTagOffset ⟨c.val,by omega⟩
  let b := semBTagOffset ⟨c.val+1,by omega⟩
  ⟨⟨(semBTagRawSuffix s 0 a b : M31Exact),(semBTagRawSuffix s 1 a b : M31Exact)⟩,
   ⟨(semBTagRawSuffix s 2 a b : M31Exact),(semBTagRawSuffix s 3 a b : M31Exact)⟩⟩

/-- Complete emitted tag dot, including the actual computed offsets, chunking,
raw no-wrap arithmetic, reduction, and tower assembly. -/
```

## semBTagRawTerm

docs/research/future-version/lean/refine/AspisSemBTagRawLoop.lean:8

```lean
def semBTagRawTerm (selectors : Selectors) (limb : Fin 4) (k : Nat) : Nat :=
  if h : k<272 then
    let i : Fin (272#usize).val := ⟨k,by scalar_tac⟩
    let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 i)
    let value := arrayAt selectors.high ⟨high.val,by
      have h := (semB_tag_word_bounds ⟨k,h⟩).1
      rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac⟩
    (semBQMWord value limb).val*(arrayAt COPY_TAG_TERMS.2 i).val
  else 0
```

## semBTagRawSuffix

docs/research/future-version/lean/refine/AspisSemBTagRawLoop.lean:18

```lean
def semBTagRawSuffix (selectors : Selectors) (limb : Fin 4) (start stop : Nat) : Nat :=
  ((List.range' start (stop-start)).map (semBTagRawTerm selectors limb)).sum

/-- Complete emitted inner raw loop on its actual at-most-four-term domain.
Every limb is the ordinary natural-number dot, with an explicit U64 bound. -/
```

## semBQMWord

docs/research/future-version/lean/refine/AspisSemBTagRawStep.lean:8

```lean
def semBQMWord (x : aspis_core.field.QM31) : Fin 4 → aspis_core.field.M31 :=
  ![x.c0.a,x.c0.b,x.c1.a,x.c1.b]
```

## semBScratchAbs

docs/research/future-version/lean/refine/AspisSemBTensorArrays.lean:12

```lean
def semBScratchAbs (s : Slice aspis_core.field.QM31) (n : Nat) : QM31Exact :=
  absQM31 (s.val.getD n aspis_core.field.QM31.ZERO)
```

## semBTensorEndpointTerm

docs/research/future-version/lean/refine/AspisSemBTensorLoop.lean:10

```lean
def semBTensorEndpointTerm (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (i : Fin 136) (side : Bool) (j : Nat) : QM31Exact :=
  (if j=30+(semBEndpointGroup i side).val then
    absQM31 (arrayAt selectors.high (semBEndpointHigh i side))*R0P.copyLinkWeight (semBModelLink i) index variant else 0)+
  (if j=60+(semBEndpointPattern i side).val then
    absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) else 0)
```

## semBTensorTerm

docs/research/future-version/lean/refine/AspisSemBTensorLoop.lean:17

```lean
def semBTensorTerm (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (j k : Nat) : QM31Exact :=
  if h : k<136 then semBTensorEndpointTerm selectors index variant ⟨k,h⟩ false j+
    semBTensorEndpointTerm selectors index variant ⟨k,h⟩ true j else 0
```

## semBTensorSuffix

docs/research/future-version/lean/refine/AspisSemBTensorLoop.lean:22

```lean
def semBTensorSuffix (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (start j : Nat) : QM31Exact :=
  ((List.range' start (136-start)).map (semBTensorTerm selectors index variant j)).sum

/-- The actual 136-link loop, retaining arbitrary initial scratch contents.
No tensor output or source-success premise is assumed. -/
```
