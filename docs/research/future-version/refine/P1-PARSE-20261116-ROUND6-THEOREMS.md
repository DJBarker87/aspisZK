# Round 6 theorem statements

Every binder and premise is reproduced below. Source links are relative to this record directory. Definitions used in these statements are in the linked source, not additional contracts. These are not a full parser refinement or a composed security result.

## copyRange_result

[AspisParserSemanticWrites.lean:16](../lean/refine/AspisParserSemanticWrites.lean#L16)

Local mutable-write helper: exact list replacement for bounded copy or expansion. Does not assert an outer-loop or parser result.

```lean
theorem copyRange_result (encoded out : Slice U8) (src stop dst dend : Usize)
    (hs : src.val ≤ stop.val) (he : stop.val ≤ encoded.val.length)
    (hd : dst.val ≤ dend.val) (ho : dend.val ≤ out.val.length)
    (hn : stop.val-src.val = dend.val-dst.val) :
    ∃ v, copyRange encoded out src stop dst dend = .ok v ∧
      v.val = out.val.setSlice! dst.val (byteSlice encoded src.val (stop.val-src.val)).val
```

## expandRange_result

[AspisParserSemanticWrites.lean:53](../lean/refine/AspisParserSemanticWrites.lean#L53)

Local mutable-write helper: exact list replacement for bounded copy or expansion. Does not assert an outer-loop or parser result.

```lean
theorem expandRange_result (encoded out : Slice U8) (src stop dst dend : Usize)
    (blocks : Nat) (he : stop.val = src.val+16*blocks)
    (ho : dend.val = dst.val+32*blocks)
    (hb : stop.val ≤ encoded.val.length) (hd : dend.val ≤ out.val.length) :
    ∃ v, expandRange encoded out src stop dst dend = .ok (.Ok (),v) ∧
      modelBytes v = (modelBytes out).setSlice! dst.val
        (AspisR1.OraclePortCompactDraft.expand blocks
          (modelBytes (byteSlice encoded src.val (16*blocks))))
```

## expand_semantic_body_factor

[AspisParserSemanticStep.lean:40](../lean/refine/AspisParserSemanticStep.lean#L40)

Local source-helper equality with the pinned outer-loop body, including failure branches. Does not assert successful framing or field validation.

```lean
theorem expand_semantic_body_factor (encoded out : Slice U8)
    (iter : core.ops.range.Range U8) (src dst : Usize) :
    compact.expand_semantic_loop.body encoded iter out src dst =
      (do let (o,iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
          match o with
          | none =>
            if src != Slice.len encoded then .ok (.done (.Err compact.CodecError.Length,out))
            else if dst != Slice.len out then .ok (.done (.Err compact.CodecError.Length,out))
            else .ok (.done (.Ok (),out))
          | some row => semanticStep encoded out row iter1 src dst)
```

## wire_shape_0

[AspisParserRowShapes.lean:8](../lean/refine/AspisParserRowShapes.lean#L8)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_0 : r1_wire.row_shape 0#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_1

[AspisParserRowShapes.lean:18](../lean/refine/AspisParserRowShapes.lean#L18)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_1 : r1_wire.row_shape 1#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_2

[AspisParserRowShapes.lean:28](../lean/refine/AspisParserRowShapes.lean#L28)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_2 : r1_wire.row_shape 2#u8 = .ok (some (1#u8,32#usize))
```

## wire_shape_3

[AspisParserRowShapes.lean:38](../lean/refine/AspisParserRowShapes.lean#L38)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_3 : r1_wire.row_shape 3#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_4

[AspisParserRowShapes.lean:48](../lean/refine/AspisParserRowShapes.lean#L48)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_4 : r1_wire.row_shape 4#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_5

[AspisParserRowShapes.lean:58](../lean/refine/AspisParserRowShapes.lean#L58)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_5 : r1_wire.row_shape 5#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_6

[AspisParserRowShapes.lean:68](../lean/refine/AspisParserRowShapes.lean#L68)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_6 : r1_wire.row_shape 6#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_7

[AspisParserRowShapes.lean:78](../lean/refine/AspisParserRowShapes.lean#L78)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_7 : r1_wire.row_shape 7#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_8

[AspisParserRowShapes.lean:88](../lean/refine/AspisParserRowShapes.lean#L88)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_8 : r1_wire.row_shape 8#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_9

[AspisParserRowShapes.lean:98](../lean/refine/AspisParserRowShapes.lean#L98)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_9 : r1_wire.row_shape 9#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_10

[AspisParserRowShapes.lean:108](../lean/refine/AspisParserRowShapes.lean#L108)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_10 : r1_wire.row_shape 10#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_11

[AspisParserRowShapes.lean:118](../lean/refine/AspisParserRowShapes.lean#L118)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_11 : r1_wire.row_shape 11#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_12

[AspisParserRowShapes.lean:128](../lean/refine/AspisParserRowShapes.lean#L128)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_12 : r1_wire.row_shape 12#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_13

[AspisParserRowShapes.lean:138](../lean/refine/AspisParserRowShapes.lean#L138)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_13 : r1_wire.row_shape 13#u8 = .ok (some (0#u8,0#usize))
```

## wire_shape_14

[AspisParserRowShapes.lean:148](../lean/refine/AspisParserRowShapes.lean#L148)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_14 : r1_wire.row_shape 14#u8 = .ok (some (3#u8,32#usize))
```

## wire_shape_15

[AspisParserRowShapes.lean:158](../lean/refine/AspisParserRowShapes.lean#L158)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_15 : r1_wire.row_shape 15#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_16

[AspisParserRowShapes.lean:168](../lean/refine/AspisParserRowShapes.lean#L168)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_16 : r1_wire.row_shape 16#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_17

[AspisParserRowShapes.lean:178](../lean/refine/AspisParserRowShapes.lean#L178)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_17 : r1_wire.row_shape 17#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_18

[AspisParserRowShapes.lean:188](../lean/refine/AspisParserRowShapes.lean#L188)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_18 : r1_wire.row_shape 18#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_19

[AspisParserRowShapes.lean:198](../lean/refine/AspisParserRowShapes.lean#L198)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_19 : r1_wire.row_shape 19#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_20

[AspisParserRowShapes.lean:208](../lean/refine/AspisParserRowShapes.lean#L208)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_20 : r1_wire.row_shape 20#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_21

[AspisParserRowShapes.lean:218](../lean/refine/AspisParserRowShapes.lean#L218)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_21 : r1_wire.row_shape 21#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_22

[AspisParserRowShapes.lean:228](../lean/refine/AspisParserRowShapes.lean#L228)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_22 : r1_wire.row_shape 22#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_23

[AspisParserRowShapes.lean:238](../lean/refine/AspisParserRowShapes.lean#L238)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_23 : r1_wire.row_shape 23#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_24

[AspisParserRowShapes.lean:248](../lean/refine/AspisParserRowShapes.lean#L248)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_24 : r1_wire.row_shape 24#u8 = .ok (some (2#u8,896#usize))
```

## wire_shape_25

[AspisParserRowShapes.lean:258](../lean/refine/AspisParserRowShapes.lean#L258)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_25 : r1_wire.row_shape 25#u8 = .ok (some (4#u8,3712#usize))
```

## wire_shape_26

[AspisParserRowShapes.lean:268](../lean/refine/AspisParserRowShapes.lean#L268)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem wire_shape_26 : r1_wire.row_shape 26#u8 = .ok (some (5#u8,928#usize))
```

## row_shape_model

[AspisParserRowShapes.lean:280](../lean/refine/AspisParserRowShapes.lean#L280)

Local source-to-model shape refinement (or its literal instance): emitted tag and logical size. Does not validate any record bytes.

```lean
theorem row_shape_model (row : U8) (hrow : row.val < 27) :
    ∃ tag size, r1_wire.row_shape row = .ok (some (tag,size)) ∧
      tag.val = (rowShape row.val).1 ∧ size.val = (rowShape row.val).2
```

## expand_semantic_root

[AspisParserSemanticRoot.lean:11](../lean/refine/AspisParserSemanticRoot.lean#L11)

Local source-helper refinement of root-copy initialization and offsets. Does not assert success of the remaining loop.

```lean
theorem expand_semantic_root (encoded out : Slice U8)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831) :
    ∃ out1,
      compact.expand_semantic encoded out =
        compact.expand_semantic_loop
          {start := 0#u8, «end» := compact.SEMANTIC_ROWS}
          encoded out1 32#usize 32#usize ∧
      out1.val = encoded.val.take 32 ++ out.val.drop 32
```

## semanticStep_compact

[AspisParserSemanticRow.lean:10](../lean/refine/AspisParserSemanticRow.lean#L10)

Generic local source-helper row result under the displayed evaluated shape and bounds. Its shape premise is discharged by semanticStep_row_invariant; it is not a new trust hypothesis.

```lean
theorem semanticStep_compact (encoded out : Slice U8) (row tag : U8)
    (iter : core.ops.range.Range U8) (src dst size : Usize) (blocks : Nat)
    (hshape : r1_wire.row_shape row = .ok (some (tag,size)))
    (hrow : 14 ≤ row.val) (hsize : size.val = 32*blocks)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+16*blocks ≤ 7015) (hd : dst.val+5+32*blocks ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+16*blocks ∧ dst2.val = dst.val+5+32*blocks ∧
      v.val.length = out.val.length ∧
      modelBytes v = ((modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5))).setSlice! (dst.val+5)
          (expand blocks (modelBytes (byteSlice encoded (src.val+5) (16*blocks))))
```

## semanticStep_plain

[AspisParserSemanticRow.lean:61](../lean/refine/AspisParserSemanticRow.lean#L61)

Generic local source-helper row result under the displayed evaluated shape and bounds. Its shape premise is discharged by semanticStep_row_invariant; it is not a new trust hypothesis.

```lean
theorem semanticStep_plain (encoded out : Slice U8) (row tag : U8)
    (iter : core.ops.range.Range U8) (src dst size : Usize)
    (hshape : r1_wire.row_shape row = .ok (some (tag,size)))
    (hrow : row.val < 14)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+size.val ≤ 7015) (hd : dst.val+5+size.val ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+size.val ∧ dst2.val = dst.val+5+size.val ∧
      v.val.length = out.val.length ∧
      v.val = (out.val.setSlice! dst.val (byteSlice encoded src.val 5).val).setSlice!
        (dst.val+5) (byteSlice encoded (src.val+5) size.val).val
```

## take_setSlice_prefix

[AspisParserSemanticInvariant.lean:20](../lean/refine/AspisParserSemanticInvariant.lean#L20)

Local row source-to-model byte-write invariant (take_setSlice_prefix is a generic list lemma). Does not refine Prefix.parse or canonicality.

```lean
theorem take_setSlice_prefix {α : Type} (b p : List α) (i n : Nat)
    (hn : n ≤ i) (hi : i ≤ b.length) :
    (b.setSlice! i p).take n = b.take n
```

## semanticStep_row_invariant

[AspisParserSemanticInvariant.lean:32](../lean/refine/AspisParserSemanticInvariant.lean#L32)

Local row source-to-model byte-write invariant (take_setSlice_prefix is a generic list lemma). Does not refine Prefix.parse or canonicality.

```lean
theorem semanticStep_row_invariant (encoded out : Slice U8) (row : U8)
    (iter : core.ops.range.Range U8) (src dst : Usize)
    (hrow : row.val < 27)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+rowStored row.val ≤ 7015)
    (hd : dst.val+5+(rowShape row.val).2 ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+rowStored row.val ∧
      dst2.val = dst.val+5+(rowShape row.val).2 ∧
      v.val.length = out.val.length ∧
      modelBytes v = ((modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5))).setSlice! (dst.val+5)
          (expandedRowPayload encoded row.val src.val) ∧
      (modelBytes v).take dst.val = (modelBytes out).take dst.val
```

## semantic_offsets_step

[AspisParserSemanticLoop.lean:17](../lean/refine/AspisParserSemanticLoop.lean#L17)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem semantic_offsets_step (row : Nat) (hr : row < 27) :
    semanticSrc (row+1) = semanticSrc row+5+rowStored row ∧
    semanticDst (row+1) = semanticDst row+5+(rowShape row).2 ∧
    semanticSrc (row+1) ≤ 7015 ∧ semanticDst (row+1) ≤ 13831 ∧
    32 ≤ semanticDst row
```

## range_u8_some

[AspisParserSemanticLoop.lean:24](../lean/refine/AspisParserSemanticLoop.lean#L24)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem range_u8_some (r : core.ops.range.Range U8) (h : r.start.val < r.end.val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepU8 r =
      .ok (some r.start,r') ∧ r'.start.val = r.start.val+1 ∧ r'.end = r.end
```

## range_u8_none

[AspisParserSemanticLoop.lean:34](../lean/refine/AspisParserSemanticLoop.lean#L34)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem range_u8_none (r : core.ops.range.Range U8) (h : r.end.val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 r = .ok (none,r)
```

## expand_semantic_loop_result

[AspisParserSemanticLoop.lean:46](../lean/refine/AspisParserSemanticLoop.lean#L46)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem expand_semantic_loop_result (iter : core.ops.range.Range U8)
    (encoded out : Slice U8) (src dst : Usize)
    (hend : iter.end = 27#u8) (hr : iter.start.val ≤ 27)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val = semanticSrc iter.start.val)
    (hd : dst.val = semanticDst iter.start.val) :
    ∃ v, compact.expand_semantic_loop iter encoded out src dst = .ok (.Ok (),v) ∧
      v.val.length = 13831 ∧
      (modelBytes v).take 32 = (modelBytes out).take 32
```

## expand_semantic_result

[AspisParserSemanticLoop.lean:88](../lean/refine/AspisParserSemanticLoop.lean#L88)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem expand_semantic_result (encoded out : Slice U8)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831) :
    ∃ v, compact.expand_semantic encoded out = .ok (.Ok (),v) ∧
      v.val.length = 13831 ∧
      (modelBytes v).take 32 = (modelBytes encoded).take 32
```

## expand_semantic_success_iff

[AspisParserSemanticLoop.lean:103](../lean/refine/AspisParserSemanticLoop.lean#L103)

Outer-loop local source refinement, plus finite layout/iterator lemmas: total expansion and root preservation on the length domain, exact success domain for arbitrary slices. Does not establish Prefix.parse or semanticRows equality.

```lean
theorem expand_semantic_success_iff (encoded out : Slice U8) :
    (∃ v, compact.expand_semantic encoded out = .ok (.Ok (),v)) ↔
      encoded.val.length = 7015 ∧ out.val.length = 13831
```

## verify_unobserved_parse_first

[AspisParserDigestOrder.lean:44](../lean/refine/AspisParserDigestOrder.lean#L44)

Local source-helper bind-order / rejection / acceptance necessity fact. Does not claim transcript value refinement or full packed parsing.

```lean
theorem verify_unobserved_parse_first {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) :
    r1_semantic.verify_unobserved digest pub bytes hash =
      Aeneas.Std.bind (r1_wire.Prefix.parse bytes) (afterPrefix digest pub hash)
```

## verify_unobserved_parse_error

[AspisParserDigestOrder.lean:53](../lean/refine/AspisParserDigestOrder.lean#L53)

Local source-helper bind-order / rejection / acceptance necessity fact. Does not claim transcript value refinement or full packed parsing.

```lean
theorem verify_unobserved_parse_error {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) (e : r1_wire.Error)
    (h : r1_wire.Prefix.parse bytes = .ok (.Err e)) :
    r1_semantic.verify_unobserved digest pub bytes hash = .ok (.Err e)
```

## verify_unobserved_success_has_prefix

[AspisParserDigestOrder.lean:66](../lean/refine/AspisParserDigestOrder.lean#L66)

Local source-helper bind-order / rejection / acceptance necessity fact. Does not claim transcript value refinement or full packed parsing.

```lean
theorem verify_unobserved_success_has_prefix {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) (verified : r1_semantic.Verified H)
    (h : r1_semantic.verify_unobserved digest pub bytes hash = .ok (.Ok verified)) :
    ∃ p, r1_wire.Prefix.parse bytes = .ok (.Ok p)
```
