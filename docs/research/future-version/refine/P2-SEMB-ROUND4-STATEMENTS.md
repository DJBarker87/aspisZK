# P2-SEM-B Round 4 checked statements

Each declaration below is copied from its checked source. The full elaborated `#check` output and axiom output are retained in the selected successful compile entry in COMPILES. Canonicality is the arithmetic input domain named in the lane brief; finite helper bounds are explicit; proved complete producers discharge their own caller premises. Unused general helpers do not establish caller closure. No native execution equation or model output is a hypothesis of the complete endpoint, scratch-build and offset/tag-dot producers.

## SemBFact_accumulate_endpoint

docs/research/future-version/lean/refine/AspisSemBEndpoint.lean:12

```lean
theorem SemBFact_accumulate_endpoint (s : Slice aspis_core.field.QM31)
    (i : Fin 136) (side : Bool) (tag : U32) (weight : aspis_core.field.M31)
    (selectors : Selectors) (hs : 103≤s.val.length)
    (cs : ∀ j : Fin s.val.length, CanonQM31 s.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) (bw : weight.val≤1) :
    ∃ out, accumulate_endpoint_selector_tensor_basis s (semBSide side)
      (semBNativeEndpoint i side) tag weight selectors=.ok out ∧
      ∃ hl : out.val.length=s.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin s.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 s.val[j.val]+
            (if j.val=30+(semBEndpointGroup i side).val then
              absQM31 (arrayAt selectors.high (semBEndpointHigh i side))*(weight.val : QM31Exact) else 0)+
            (if j.val=60+(semBEndpointPattern i side).val then
              absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) else 0)
```

## semB_endpoint_address

docs/research/future-version/lean/refine/AspisSemBEndpointAddress.lean:16

```lean
theorem semB_endpoint_address (i : Fin 136) (side : Bool) :
    let e := semBNativeEndpoint i side
    let group := Usize.wrapping_add (semBSide side) (core.convert.num.FromUsizeU8.from e.slot)
    let row := core.convert.num.FromUsizeU16.from e.row
    group.val=(semBGroupKey (semBEndpointGroup i side)).1.val ∧
    (row &&& 15#usize).val=(semBGroupKey (semBEndpointGroup i side)).2.val ∧
    (Usize.wrapping_shr row 4#u32).val=(semBEndpointHigh i side).val ∧
    (core.convert.num.FromUsizeU8.from e.pattern).val=(semBPatternKey (semBEndpointPattern i side)).2.1.val ∧
    (semBGroupKey (semBEndpointGroup i side)).1=(semBPatternKey (semBEndpointPattern i side)).1 ∧
    (semBGroupKey (semBEndpointGroup i side)).2=(semBPatternKey (semBEndpointPattern i side)).2.2
```

## semB_result_success

docs/research/future-version/lean/refine/AspisSemBResultSuccess.lean:10

```lean
theorem semB_result_success {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m=.ok v ∧ p v
```

## semB_scratch_add_two

docs/research/future-version/lean/refine/AspisSemBScratchAdd.lean:9

```lean
theorem semB_scratch_add_two (s : Slice aspis_core.field.QM31) (wi pi : Usize)
    (w h : aspis_core.field.QM31) (bw : wi.val<s.val.length) (bp : pi.val<s.val.length)
    (hne : wi.val≠pi.val) (cs : ∀ j : Fin s.val.length, CanonQM31 s.val[j.val])
    (cw : CanonQM31 w) (ch : CanonQM31 h) :
    ∃ out, (do
      let old ← Slice.index_usize s wi
      let v ← aspis_core.field.QM31.add old w
      let s1 ← Slice.update s wi v
      let old1 ← Slice.index_usize s1 pi
      let v1 ← aspis_core.field.QM31.add old1 h
      Slice.update s1 pi v1)=.ok out ∧
      ∃ hl : out.val.length=s.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin s.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 s.val[j.val]+(if j.val=wi.val then absQM31 w else 0)+
            (if j.val=pi.val then absQM31 h else 0)
```

## semB_array_from_fn

docs/research/future-version/lean/refine/AspisSemBSourceArray.lean:9

```lean
theorem semB_array_from_fn {N : Usize} {C : Type}
    (f : core.ops.function.FnMut C Usize aspis_core.field.QM31) (c : C)
    (model : Nat → QM31Exact)
    (hc : ∀ i : Usize, i.val<N.val → ∃ v, f.call_mut c i=.ok (v,c) ∧
      CanonQM31 v ∧ absQM31 v=model i.val) :
    ∃ out : Array aspis_core.field.QM31 N, core.array.from_fn N f c=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧ ∀ j, absQM31 (arrayAt out j)=model j.val
```

## semB_cast_u8_usize

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:8

```lean
theorem semB_cast_u8_usize (x : U8) : UScalar.cast .Usize x=core.convert.num.FromUsizeU8.from x
```

## semB_cast_u16_usize

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:13

```lean
theorem semB_cast_u16_usize (x : U16) : UScalar.cast .Usize x=core.convert.num.FromUsizeU16.from x
```

## semB_tag_coordinate_reads

docs/research/future-version/lean/refine/AspisSemBTagCoordinates.lean:30

```lean
theorem semB_tag_coordinate_reads :
    ∃ groups, COPY_GROUP_LOCAL_COORDINATES=.ok groups ∧
      ∀ (i : Fin 136) (side : Bool),
      let g := (semBGroupKey (semBEndpointGroup i side)).1
      Array.index_usize groups (semBTagGroup i side)=.ok (arrayAt groups g) ∧
      Array.index_usize (arrayAt groups g) (semBTagLocal i side)=.ok (semBIndexByte (semBEndpointGroup i side).val) ∧
      UScalar.cast .Usize (semBIndexByte (semBEndpointGroup i side).val)=semBTagCoord i side
```

## semB_tag_count_step

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:14

```lean
theorem semB_tag_count_step (n c : Nat) :
    semBTagCount (n+1) c=semBTagCount n c+semBTagCountTerm c n
```

## semB_tag_count_bound

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:19

```lean
theorem semB_tag_count_bound (n c : Nat) : semBTagCount n c≤2*n
```

## semB_tag_count_increment

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:28

```lean
theorem semB_tag_count_increment (counts : Array U16 30#usize) (index : Usize)
    (hi : index.val<30) (hc : (arrayAt counts ⟨index.val,by scalar_tac⟩).val≤272) :
    let value := U16.wrapping_add (arrayAt counts ⟨index.val,by scalar_tac⟩) 1#u16
    ∃ out, Array.update counts index value=.ok out ∧
      ∀ j, (arrayAt out j).val=(arrayAt counts j).val+if j.val=index.val then 1 else 0
```

## semB_tag_count_loop

docs/research/future-version/lean/refine/AspisSemBTagCount.lean:47

```lean
theorem semB_tag_count_loop (counts : Array U16 30#usize) (index : Usize)
    (hc : ∀ j, (arrayAt counts j).val=semBTagCount index.val j.val) :
    ∃ out, build_copy_tag_coordinate_offsets_loop0 counts index=.ok out ∧
      ∀ j, (arrayAt out j).val=semBTagCount (max 136 index.val) j.val
```

## semB_tag_count_chunk0

docs/research/future-version/lean/refine/AspisSemBTagCountChunk0.lean:7

```lean
theorem semB_tag_count_chunk0 (j : Fin 5) :
    semBTagCount 136 (j.val+0)=semBTagOffset ⟨j.val+0+1,by omega⟩-
      semBTagOffset ⟨j.val+0,by omega⟩
```

## semB_tag_count_chunk1

docs/research/future-version/lean/refine/AspisSemBTagCountChunk1.lean:7

```lean
theorem semB_tag_count_chunk1 (j : Fin 5) :
    semBTagCount 136 (j.val+5)=semBTagOffset ⟨j.val+5+1,by omega⟩-
      semBTagOffset ⟨j.val+5,by omega⟩
```

## semB_tag_count_chunk2

docs/research/future-version/lean/refine/AspisSemBTagCountChunk2.lean:7

```lean
theorem semB_tag_count_chunk2 (j : Fin 5) :
    semBTagCount 136 (j.val+10)=semBTagOffset ⟨j.val+10+1,by omega⟩-
      semBTagOffset ⟨j.val+10,by omega⟩
```

## semB_tag_count_chunk3

docs/research/future-version/lean/refine/AspisSemBTagCountChunk3.lean:7

```lean
theorem semB_tag_count_chunk3 (j : Fin 5) :
    semBTagCount 136 (j.val+15)=semBTagOffset ⟨j.val+15+1,by omega⟩-
      semBTagOffset ⟨j.val+15,by omega⟩
```

## semB_tag_count_chunk4

docs/research/future-version/lean/refine/AspisSemBTagCountChunk4.lean:7

```lean
theorem semB_tag_count_chunk4 (j : Fin 5) :
    semBTagCount 136 (j.val+20)=semBTagOffset ⟨j.val+20+1,by omega⟩-
      semBTagOffset ⟨j.val+20,by omega⟩
```

## semB_tag_count_chunk5

docs/research/future-version/lean/refine/AspisSemBTagCountChunk5.lean:7

```lean
theorem semB_tag_count_chunk5 (j : Fin 5) :
    semBTagCount 136 (j.val+25)=semBTagOffset ⟨j.val+25+1,by omega⟩-
      semBTagOffset ⟨j.val+25,by omega⟩
```

## semB_tag_count_totals

docs/research/future-version/lean/refine/AspisSemBTagCountData.lean:11

```lean
theorem semB_tag_count_totals (j : Fin 30) :
    semBTagCount 136 j.val=semBTagOffset ⟨j.val+1,by omega⟩-semBTagOffset ⟨j.val,by omega⟩
```

## semB_tag_offset_upper

docs/research/future-version/lean/refine/AspisSemBTagCountData.lean:37

```lean
theorem semB_tag_offset_upper (j : Fin 31) : semBTagOffset j≤272
```

## SemBFact_copy_tag_dot

docs/research/future-version/lean/refine/AspisSemBTagDot.lean:19

```lean
theorem SemBFact_copy_tag_dot (coordinate : Usize) (s : Selectors) (hc : coordinate.val<30)
    (cs : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, copy_tag_coordinate_dot coordinate s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=semBTagDotValue s ⟨coordinate.val,hc⟩
```

## semB_tag_suffix_split

docs/research/future-version/lean/refine/AspisSemBTagDotLoop.lean:9

```lean
theorem semB_tag_suffix_split (s : Selectors) (j : Fin 4) (a b c : Nat)
    (hab : a≤b) (hbc : b≤c) :
    semBTagRawSuffix s j a c=semBTagRawSuffix s j a b+semBTagRawSuffix s j b c
```

## semB_tag_dot_loop

docs/research/future-version/lean/refine/AspisSemBTagDotLoop.lean:19

```lean
theorem semB_tag_dot_loop (selectors : Selectors)
    (output : Array aspis_core.field.M31 4#usize) (index stop : Usize)
    (hi : index.val≤stop.val) (he : stop.val≤272)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (co : ∀ j, CanonM31 (arrayAt output j)) :
    ∃ out, copy_tag_coordinate_dot_loop0 selectors output index stop=.ok out ∧
      (∀ j, CanonM31 (arrayAt out j)) ∧
      ∀ j, absM31 (arrayAt out j)=absM31 (arrayAt output j)+
        (semBTagRawSuffix selectors j index.val stop.val : M31Exact)
```

## semB_tag_offsets_loop

docs/research/future-version/lean/refine/AspisSemBTagOffsets.lean:9

```lean
theorem semB_tag_offsets_loop (counts : Array U16 30#usize) (offsets : Array U16 31#usize)
    (coordinate : Usize) (hc : coordinate.val≤30)
    (hcounts : ∀ j, (arrayAt counts j).val=semBTagOffset ⟨j.val+1,by have := j.isLt; scalar_tac⟩-
      semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩)
    (hoff : ∀ j : Fin (31#usize).val, j.val≤coordinate.val →
      (arrayAt offsets j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩) :
    ∃ out, build_copy_tag_coordinate_offsets_loop1 counts offsets coordinate=.ok out ∧
      ∀ j : Fin (31#usize).val, (arrayAt out j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩
```

## SemBFact_copy_tag_offsets

docs/research/future-version/lean/refine/AspisSemBTagOffsets.lean:73

```lean
theorem SemBFact_copy_tag_offsets :
    ∃ out, COPY_TAG_COORDINATE_OFFSETS=.ok out ∧
      ∀ j : Fin 31, (arrayAt out j).val=semBTagOffset j
```

## semB_tag_raw_no_wrap

docs/research/future-version/lean/refine/AspisSemBTagRawBounds.lean:10

```lean
theorem semB_tag_raw_no_wrap (raw : U64) (x tag : aspis_core.field.M31) (n : Nat)
    (hn : n<4) (hr : raw.val≤n*2147483646^2) (cx : CanonM31 x) (ct : CanonM31 tag) :
    let product := U64.wrapping_mul (core.convert.num.FromU64U32.from x) (core.convert.num.FromU64U32.from tag)
    let out := U64.wrapping_add raw product
    product.val=x.val*tag.val ∧ out.val=raw.val+x.val*tag.val ∧
      out.val≤(n+1)*2147483646^2
```

## semB_tag_raw_loop

docs/research/future-version/lean/refine/AspisSemBTagRawLoop.lean:23

```lean
theorem semB_tag_raw_loop (selectors : Selectors) (index stop : Usize)
    (raw : Array U64 4#usize) (n : Nat) (hi : index.val≤stop.val) (he : stop.val≤272)
    (hn : n+(stop.val-index.val)≤4)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (hr : ∀ j, (arrayAt raw j).val≤n*2147483646^2) :
    ∃ out, copy_tag_coordinate_dot_loop0_loop0 selectors index stop raw=.ok (selectors,stop,out) ∧
      (∀ j, (arrayAt out j).val=(arrayAt raw j).val+
        semBTagRawSuffix selectors j index.val stop.val) ∧
      (∀ j, (arrayAt out j).val≤(n+(stop.val-index.val))*2147483646^2)
```

## semB_qm_word_canon

docs/research/future-version/lean/refine/AspisSemBTagRawStep.lean:11

```lean
theorem semB_qm_word_canon (x : aspis_core.field.QM31) (cx : CanonQM31 x) (j : Fin 4) :
    CanonM31 (semBQMWord x j)
```

## semB_tag_raw_step

docs/research/future-version/lean/refine/AspisSemBTagRawStep.lean:16

```lean
theorem semB_tag_raw_step (selectors : Selectors) (stop index : Usize)
    (raw : Array U64 4#usize) (n : Nat) (hn : n<4)
    (hi : index.val<stop.val) (he : stop.val≤272)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (hr : ∀ j, (arrayAt raw j).val≤n*2147483646^2) :
    let k : Fin (272#usize).val := ⟨index.val,by scalar_tac⟩
    let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 k)
    let value := arrayAt selectors.high ⟨high.val,by
      have h := (semB_tag_word_bounds ⟨index.val,by omega⟩).1
      rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac⟩
    let tag := arrayAt COPY_TAG_TERMS.2 k
    ∃ out, copy_tag_coordinate_dot_loop0_loop0.body selectors stop index raw=
      .ok (.cont (Usize.wrapping_add index 1#usize,out)) ∧
      (∀ j, (arrayAt out j).val=(arrayAt raw j).val+(semBQMWord value j).val*tag.val) ∧
      (∀ j, (arrayAt out j).val≤(n+1)*2147483646^2)
```

## semB_tag_reduce_loop

docs/research/future-version/lean/refine/AspisSemBTagReduce.lean:11

```lean
theorem semB_tag_reduce_loop (output : Array aspis_core.field.M31 4#usize)
    (raw : Array U64 4#usize) (limb : Usize)
    (co : ∀ j, CanonM31 (arrayAt output j)) :
    ∃ out, copy_tag_coordinate_dot_loop0_loop1 output raw limb=.ok out ∧
      (∀ j, CanonM31 (arrayAt out j)) ∧
      ∀ j, absM31 (arrayAt out j)=absM31 (arrayAt output j)+
        if limb.val≤j.val then ((arrayAt raw j).val : M31Exact) else 0
```

## semB_scratch_abs

docs/research/future-version/lean/refine/AspisSemBTensorArrays.lean:15

```lean
theorem semB_scratch_abs (s : Slice aspis_core.field.QM31) (n : Nat) (h : n<s.val.length) :
    semBScratchAbs s n=absQM31 s.val[n]
```

## semB_tensor_tags

docs/research/future-version/lean/refine/AspisSemBTensorArrays.lean:20

```lean
theorem semB_tensor_tags (s : Selectors) (scratch : Slice aspis_core.field.QM31)
    (start count : Usize) (hb : start.val+count.val≤30)
    (cs : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,scratch,start,s)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if h : j.val<count.val then
        semBTagDotValue s ⟨start.val+j.val,by omega⟩ else 0
```

## semB_tensor_weights

docs/research/future-version/lean/refine/AspisSemBTensorArrays.lean:50

```lean
theorem semB_tensor_weights (scratch : Slice aspis_core.field.QM31)
    (start count : Usize) (hb : start.val+count.val≤30) (hs : 103≤scratch.val.length)
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val]) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,scratch,start)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if j.val<count.val then semBScratchAbs scratch (30+start.val+j.val) else 0
```

## semB_tensor_lows

docs/research/future-version/lean/refine/AspisSemBTensorArrays.lean:88

```lean
theorem semB_tensor_lows (s : Selectors) (start count : Usize) (hb : start.val+count.val≤30)
    (cs : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,s,start)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if h : j.val<count.val then
        absQM31 (arrayAt s.low (semBGroupKey ⟨start.val+j.val,by omega⟩).2) else 0
```

## SemBFact_copy_tensor_build

docs/research/future-version/lean/refine/AspisSemBTensorBuild.lean:9

```lean
theorem SemBFact_copy_tensor_build (selectors : Selectors) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1)
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) :
    ∃ out, (do
      let v ← alloc.vec.from_elem aspis_core.field.QM31.Insts.CoreCloneClone
        aspis_core.field.QM31.ZERO COPY_SELECTOR_TENSOR_SCRATCH
      evaluate_with_selectors_loop selectors index variant v 0#usize)=.ok out ∧
      ∃ hl : out.val.length=103,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin 103,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          semBTensorSuffix selectors index.val (semBCopyVariant variant) 0 j.val
```

## SemBFact_copy_tensor_loop

docs/research/future-version/lean/refine/AspisSemBTensorLoop.lean:28

```lean
theorem SemBFact_copy_tensor_loop (selectors : Selectors) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1) (v : alloc.vec.Vec aspis_core.field.QM31)
    (linkIndex : Usize) (hs : 103≤v.val.length)
    (cv : ∀ j : Fin v.val.length, CanonQM31 v.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) :
    ∃ out, evaluate_with_selectors_loop selectors index variant v linkIndex=.ok out ∧
      ∃ hl : out.val.length=v.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin v.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 v.val[j.val]+semBTensorSuffix selectors index.val (semBCopyVariant variant) linkIndex.val j.val
```
