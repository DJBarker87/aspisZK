# P1-CODEC Round 3 theorem statements

All declarations below are in `AspisRefine`. `aspis_core` resolves in `AspisX1`; Aeneas scalars/arrays/slices and the unchanged model aliases resolve from each file’s explicit imports. These are local source/model codec results, not whole-verifier, transcript, probability, or release-security theorems. Every parameter is universally quantified. Constructor well-formedness proof terms in the signatures are not extra assumptions.

Hypotheses are explicit in the statements: exact lengths are the caller restrictions authorized by the brief; canonical source operands are the authorized writer/round-trip precondition; successful-read equalities are antecedents of canonicality results; helper list lengths/range bounds are structural or arithmetic premises discharged by their callers. The scalar-add helper assumes the ordinary sum equals a representable result and is instantiated on the eight literal loop increments. No contract hypothesis or PlatformWord64 assumption is used. Model Fin P arguments retain the model’s existing canonical subtype restriction.

## AspisCodecClaims.lean

**`codec_array32_take` — `lean/refine/AspisCodecClaims.lean:11`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_array32_take (a : Array U8 32#usize) : a.val.take 32 = a.val
```

**`claims_bytes_returns` — `lean/refine/AspisCodecClaims.lean:17`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem claims_bytes_returns (x y : aspis_core.field.wide_exact.WideExact) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y =
      Result.ok (codecClaimsBytes x y)
```

**`codecEncoderBytes_model` — `lean/refine/AspisCodecClaims.lean:30`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codecEncoderBytes_model (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    codecModelBytes (Array.to_slice (codecEncoderBytes x)) = AspisR1.FoldedLeafCodec.encodeWide (absE x)
```

**`claims_bytes_refines` — `lean/refine/AspisCodecClaims.lean:39`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem claims_bytes_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisR33.claimsPayload (absE x) (absE y)
```

## AspisCodecComplete.lean

**`m31_from_le_bytes_list_refines` — `lean/refine/AspisCodecComplete.lean:9`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_from_le_bytes_list_refines (a : Array U8 4#usize) :
    (do let v ← aspis_core.field.M31.from_le_bytes a
        Result.ok (v.map absM31)) =
      Result.ok ((decodeM31Bytes (codecModelBytes (Array.to_slice a))).map
        (fun x => (x.val : M31Exact)))
```

**`cm31_from_le_bytes_accepts_iff` — `lean/refine/AspisCodecComplete.lean:20`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_accepts_iff (bytes : Slice U8) (h : bytes.val.length = 8) :
    (∃ x, aspis_core.field.CM31.from_le_bytes bytes = Result.ok (some x) ∧ CanonCM31 x) ↔
      ∃ a b, decodeM31Bytes ((codecModelBytes bytes).take 4) = some a ∧
        decodeM31Bytes (((codecModelBytes bytes).drop 4).take 4) = some b
```

**`wide_to_le_bytes_protocol_refines` — `lean/refine/AspisCodecComplete.lean:33`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_to_le_bytes_protocol_refines (x : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisRows40.Protocol.wideBytes (codecWideLimbs x)
```

**`claims_bytes_protocol_refines` — `lean/refine/AspisCodecComplete.lean:40`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem claims_bytes_protocol_refines (x y : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) =
        AspisRows40.Protocol.claimsPayload (codecWideLimbs x) (codecWideLimbs y)
```

## AspisCodecDecodePair.lean

**`codec_model_pair64` — `lean/refine/AspisCodecDecodePair.lean:33`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_model_pair64 (pl : List RetainedFieldByteCodec.Byte) (h : pl.length = 64) :
    (SelectedFieldSequenceCodec.decodeWide 2 pl).map (fun xs => (xs 0,xs 1)) =
      (do let a ← FoldedLeafCodec.decodeWide (pl.take 32)
          let b ← FoldedLeafCodec.decodeWide ((pl.drop 32).take 32)
          some (a,b))
```

**`decodePairS_refines_reads` — `lean/refine/AspisCodecDecodePair.lean:46`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem decodePairS_refines_reads (bytes : Slice U8) (h : bytes.val.length = 64) :
    ∃ result : Option (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact),
      codecReadPair bytes = Result.ok (match result with
        | none => .Err aspis_r1_cost_probe.verifier.Error.Parse
        | some p => .Ok p) ∧
      result.map (fun p => (absE p.1,absE p.2)) =
        AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage (codecModelBytes bytes)
          (by simp [codecModelBytes,h]))) ∧
      (∀ p, result = some p → CanonE p.1 ∧ CanonE p.2)
```

**`claims_bytes_decodePairS` — `lean/refine/AspisCodecDecodePair.lean:98`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem claims_bytes_decodePairS (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage
        (codecModelBytes (Array.to_slice bytes))
        (by have
```

## AspisCodecDomains.lean

**`codec_range_take` — `lean/refine/AspisCodecDomains.lean:14`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
private theorem codec_range_take (bytes : Slice U8) (n : Nat)
    (r : core.ops.range.Range Usize) (hn : n ≤ bytes.val.length)
    (he : r.end.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index r (codecTake n bytes) =
      core.slice.index.SliceIndexRangeUsizeSlice.index r bytes
```

**`cm31_from_le_bytes_prefix` — `lean/refine/AspisCodecDomains.lean:32`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_prefix (bytes : Slice U8)
    (h : 8 ≤ bytes.val.length) :
    aspis_core.field.CM31.from_le_bytes bytes =
      aspis_core.field.CM31.from_le_bytes (codecTake 8 bytes)
```

**`qm31_from_le_bytes_prefix` — `lean/refine/AspisCodecDomains.lean:44`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_prefix (bytes : Slice U8)
    (h : 16 ≤ bytes.val.length) :
    aspis_core.field.QM31.from_le_bytes bytes =
      aspis_core.field.QM31.from_le_bytes (codecTake 16 bytes)
```

**`cm31_from_le_bytes_below_four` — `lean/refine/AspisCodecDomains.lean:56`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_below_four (bytes : Slice U8)
    (h : bytes.val.length < 4) :
    aspis_core.field.CM31.from_le_bytes bytes = Result.fail .panic
```

**`qm31_from_le_bytes_below_eight` — `lean/refine/AspisCodecDomains.lean:64`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_below_eight (bytes : Slice U8)
    (h : bytes.val.length < 8) :
    aspis_core.field.QM31.from_le_bytes bytes = Result.fail .panic
```

**`cm31_from_le_bytes_short` — `lean/refine/AspisCodecDomains.lean:82`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_short (bytes : Slice U8)
    (h : bytes.val.length < 8) :
    aspis_core.field.CM31.from_le_bytes bytes =
      (do let first ← codecHeadM31 bytes
          match first with
          | none => Result.ok none
          | some _ => Result.fail .panic)
```

**`qm31_from_le_bytes_short` — `lean/refine/AspisCodecDomains.lean:100`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_short (bytes : Slice U8)
    (h : bytes.val.length < 16) :
    aspis_core.field.QM31.from_le_bytes bytes =
      (do let s ← core.slice.index.SliceIndexRangeUsizeSlice.index
            { start := 0#usize, «end» := 8#usize } bytes
          let first ← aspis_core.field.CM31.from_le_bytes s
          match first with
          | none => Result.ok none
          | some _ => Result.fail .panic)
```

**`wide_from_le_bytes_wrong_length` — `lean/refine/AspisCodecDomains.lean:116`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_wrong_length (bytes : Slice U8)
    (h : bytes.val.length ≠ 32) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok none
```

## AspisCodecEncode.lean

**`codec_usize_add_eq` — `lean/refine/AspisCodecEncode.lean:7`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c
```

**`wide_encoder_returns` — `lean/refine/AspisCodecEncode.lean:25`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_encoder_returns (x : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok (codecEncoderBytes x)
```

**`codec_u32_bytes_length` — `lean/refine/AspisCodecEncode.lean:80`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_bytes_length (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4
```

**`codec_u32_take` — `lean/refine/AspisCodecEncode.lean:84`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_take (w : U32) (n : Nat) (h : 4 ≤ n) :
    (core.num.U32.to_le_bytes w).val.take n = (core.num.U32.to_le_bytes w).val
```

**`codecEncoderBytes_val` — `lean/refine/AspisCodecEncode.lean:89`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codecEncoderBytes_val (x : aspis_core.field.wide_exact.WideExact) :
    (codecEncoderBytes x).val =
      (core.num.U32.to_le_bytes x.c0.c0.a).val ++
      (core.num.U32.to_le_bytes x.c0.c0.b).val ++
      (core.num.U32.to_le_bytes x.c0.c1.a).val ++
      (core.num.U32.to_le_bytes x.c0.c1.b).val ++
      (core.num.U32.to_le_bytes x.c1.c0.a).val ++
      (core.num.U32.to_le_bytes x.c1.c0.b).val ++
      (core.num.U32.to_le_bytes x.c1.c1.a).val ++
      (core.num.U32.to_le_bytes x.c1.c1.b).val
```

## AspisCodecEncodeStep.lean

**`wide_encoder_step` — `lean/refine/AspisCodecEncodeStep.lean:12`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_encoder_step (limbs : Array U32 8#usize) (bytes : Array U8 32#usize)
    (index : Usize) (h : index.val < 8) :
    aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body limbs bytes index =
      Result.ok (.cont (codecPutWord bytes index.val
        (limbs.val[index.val]'(by have := limbs.property; scalar_tac)),
        Usize.wrapping_add index 1#usize))
```

## AspisCodecIndex.lean

**`wide_encoder_index_no_wrap` — `lean/refine/AspisCodecIndex.lean:10`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_encoder_index_no_wrap (index : Usize) (h : index.val < 8) :
    (Usize.wrapping_mul 4#usize index).val = 4 * index.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize index) 4#usize).val =
      4 * index.val + 4 ∧
    (Usize.wrapping_add index 1#usize).val = index.val + 1
```

## AspisCodecPair.lean

**`codec_list_eight` — `lean/refine/AspisCodecPair.lean:16`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_list_eight {α : Type} (l : List α) (h : l.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, l = [b0,b1,b2,b3,b4,b5,b6,b7]
```

**`cm31_from_le_bytes_words` — `lean/refine/AspisCodecPair.lean:27`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_words (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7) =
      (do let a ← aspis_core.field.M31.from_le_bytes (codecArray4 b0 b1 b2 b3)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.M31.from_le_bytes (codecArray4 b4 b5 b6 b7)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { a := a, b := b }))
```

**`cm31_from_le_bytes_eight` — `lean/refine/AspisCodecPair.lean:44`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_eight (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    ∃ result : Option aspis_core.field.CM31,
      aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7) = Result.ok result ∧
      result.map absCM31 =
        (do let a ← decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3))
            let b ← decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7))
            some (⟨(a.val : M31Exact), (b.val : M31Exact)⟩ : CM31Exact)) ∧
      (∀ x, result = some x → CanonCM31 x)
```

**`codecWordBytes_array4` — `lean/refine/AspisCodecPair.lean:83`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codecWordBytes_array4 (b0 b1 b2 b3 : U8) :
    codecWordBytes (codecArray4 b0 b1 b2 b3) = ![codecByte b0,codecByte b1,codecByte b2,codecByte b3]
```

**`codec_fixed_four` — `lean/refine/AspisCodecPair.lean:88`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_fixed_four (b0 b1 b2 b3 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 4 [b0,b1,b2,b3] = some ![b0,b1,b2,b3]
```

**`cm31_from_le_bytes_exact` — `lean/refine/AspisCodecPair.lean:97`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem cm31_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 8) :
    ∃ result : Option aspis_core.field.CM31,
      aspis_core.field.CM31.from_le_bytes bytes = Result.ok result ∧
      result.map absCM31 =
        (do let a ← decodeM31Bytes ((codecModelBytes bytes).take 4)
            let b ← decodeM31Bytes (((codecModelBytes bytes).drop 4).take 4)
            some (⟨(a.val : M31Exact), (b.val : M31Exact)⟩ : CM31Exact)) ∧
      (∀ x, result = some x → CanonCM31 x)
```

## AspisCodecQM31.lean

**`codec_qm31_model_words` — `lean/refine/AspisCodecQM31.lean:11`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_qm31_model_words (bytes : QM31Bytes) :
    decodeQM31LE bytes =
      (do let a ← decodeM31LE (qm31LimbBytes bytes 0)
          let b ← decodeM31LE (qm31LimbBytes bytes 1)
          let c ← decodeM31LE (qm31LimbBytes bytes 2)
          let d ← decodeM31LE (qm31LimbBytes bytes 3)
          some ![a,b,c,d])
```

**`codec_m31_residue` — `lean/refine/AspisCodecQM31.lean:36`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_m31_residue (a : M31Value) : m31ResidueEquiv a = (a.val : M31Exact)
```

**`codec_fixed_sixteen` — `lean/refine/AspisCodecQM31.lean:44`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_fixed_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 16 [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] = some ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]
```

**`codec_qm31_word0` — `lean/refine/AspisCodecQM31.lean:52`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_qm31_word0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 0 = ![b0,b1,b2,b3]
```

**`codec_qm31_word1` — `lean/refine/AspisCodecQM31.lean:57`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_qm31_word1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 1 = ![b4,b5,b6,b7]
```

**`codec_qm31_word2` — `lean/refine/AspisCodecQM31.lean:62`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_qm31_word2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 2 = ![b8,b9,b10,b11]
```

**`codec_qm31_word3` — `lean/refine/AspisCodecQM31.lean:67`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_qm31_word3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 3 = ![b12,b13,b14,b15]
```

**`qm31_from_le_bytes_halves` — `lean/refine/AspisCodecQM31.lean:72`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_halves (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      (do let a ← aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.CM31.from_le_bytes (codecSlice8 b8 b9 b10 b11 b12 b13 b14 b15)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { c0 := a, c1 := b }))
```

**`codec_model_qm31_sixteen` — `lean/refine/AspisCodecQM31.lean:86`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_model_qm31_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv =
      (do let a ← decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3))
          let b ← decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7))
          let c ← decodeM31LE (codecWordBytes (codecArray4 b8 b9 b10 b11))
          let d ← decodeM31LE (codecWordBytes (codecArray4 b12 b13 b14 b15))
          some (⟨⟨(a.val : M31Exact),(b.val : M31Exact)⟩,
            ⟨(c.val : M31Exact),(d.val : M31Exact)⟩⟩ : QM31Exact))
```

**`qm31_from_le_bytes_sixteen` — `lean/refine/AspisCodecQM31.lean:115`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    ∃ result : Option aspis_core.field.QM31,
      aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) = Result.ok result ∧
      result.map absQM31 =
        (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv ∧
      (∀ x, result = some x → CanonQM31 x)
```

**`codec_list_sixteen` — `lean/refine/AspisCodecQM31.lean:152`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_list_sixteen {α : Type} (l : List α) (h : l.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, l = [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]
```

**`qm31_from_le_bytes_exact` — `lean/refine/AspisCodecQM31.lean:163`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 16) :
    ∃ result : Option aspis_core.field.QM31,
      aspis_core.field.QM31.from_le_bytes bytes = Result.ok result ∧
      result.map absQM31 = (decodeQM31Bytes (codecModelBytes bytes)).map qm31ExactLimbEquiv ∧
      (∀ x, result = some x → CanonQM31 x)
```

**`qm31_from_le_bytes_accepts_iff` — `lean/refine/AspisCodecQM31.lean:176`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem qm31_from_le_bytes_accepts_iff (bytes : Slice U8) (h : bytes.val.length = 16) :
    (∃ x, aspis_core.field.QM31.from_le_bytes bytes = Result.ok (some x) ∧ CanonQM31 x) ↔
      ∃ limbs, decodeQM31Bytes (codecModelBytes bytes) = some limbs
```

## AspisCodecRoundtrip.lean

**`wide_from_limbs_canonical` — `lean/refine/AspisCodecRoundtrip.lean:6`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_limbs_canonical (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
        x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b]) = Result.ok (some x)
```

**`wide_codec_roundtrip` — `lean/refine/AspisCodecRoundtrip.lean:19`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_codec_roundtrip (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (Array.to_slice (codecEncoderBytes x)) =
      Result.ok (some x)
```

**`wide_to_le_bytes_refines` — `lean/refine/AspisCodecRoundtrip.lean:80`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_to_le_bytes_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisR1.FoldedLeafCodec.encodeWide (absE x)
```

## AspisCodecWide.lean

**`wide_from_le_bytes_halves` — `lean/refine/AspisCodecWide.lean:14`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_halves (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
      (do let a ← aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.QM31.from_le_bytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { c0 := a, c1 := b }))
```

**`codec_fixed_thirtytwo` — `lean/refine/AspisCodecWide.lean:39`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_fixed_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 32 [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = some ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31]
```

**`codec_wide_low` — `lean/refine/AspisCodecWide.lean:47`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_wide_low (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    lowBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]
```

**`codec_wide_high` — `lean/refine/AspisCodecWide.lean:52`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_wide_high (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    highBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = ![b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31]
```

**`codec_model_wide_thirtytwo` — `lean/refine/AspisCodecWide.lean:58`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_model_wide_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) =
      (do let a ← (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv
          let b ← (decodeQM31Bytes (codecModelBytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31))).map qm31ExactLimbEquiv
          some (⟨a,b⟩ : AspisWideTower.WideExact))
```

**`wide_from_le_bytes_thirtytwo` — `lean/refine/AspisCodecWide.lean:72`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) ∧
      (∀ x, result = some x → CanonE x)
```

**`codec_list_thirtytwo` — `lean/refine/AspisCodecWide.lean:97`.** Model/representation theorem. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_list_thirtytwo {α : Type} (l : List α) (h : l.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, l = [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31]
```

**`wide_from_le_bytes_exact` — `lean/refine/AspisCodecWide.lean:108`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 32) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) ∧
      (∀ x, result = some x → CanonE x)
```

**`wide_from_le_bytes_refines` — `lean/refine/AspisCodecWide.lean:121`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_refines (bytes : Slice U8) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) ∧
      (∀ x, result = some x → CanonE x)
```

**`wide_from_le_bytes_accepts_iff` — `lean/refine/AspisCodecWide.lean:131`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_accepts_iff (bytes : Slice U8) :
    (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok (some x) ∧ CanonE x) ↔
      ∃ x, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) = some x
```

## AspisCodecWideBytes.lean

**`codec_array4_model_bytes` — `lean/refine/AspisCodecWideBytes.lean:8`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_array4_model_bytes (a : Array U8 4#usize) :
    a.val.map codecByte = List.ofFn (codecWordBytes a)
```

**`codec_u32_wideBytes` — `lean/refine/AspisCodecWideBytes.lean:17`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_wideBytes (w : U32) :
    (core.num.U32.to_le_bytes w).val.map codecByte = AspisRows40.Protocol.u32le w.val
```

**`codecModelBytes_as_map` — `lean/refine/AspisCodecWideBytes.lean:34`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codecModelBytes_as_map (bytes : Slice U8) :
    codecModelBytes bytes = bytes.val.map codecByte := rfl

/-- Exact equality to wideBytes, for arbitrary source representatives. -/
theorem wide_to_le_bytes_wideBytes (x : aspis_core.field.wide_exact.WideExact) :
    codecModelBytes (Array.to_slice (codecEncoderBytes x)) =
      AspisRows40.Protocol.wideBytes (codecWideLimbs x)
```

**`wide_to_le_bytes_wideBytes` — `lean/refine/AspisCodecWideBytes.lean:38`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_to_le_bytes_wideBytes (x : aspis_core.field.wide_exact.WideExact) :
    codecModelBytes (Array.to_slice (codecEncoderBytes x)) =
      AspisRows40.Protocol.wideBytes (codecWideLimbs x)
```

## AspisCodecWideWords.lean

**`wide_from_limbs_words` — `lean/refine/AspisCodecWideWords.lean:10`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_limbs_words (w0 w1 w2 w3 w4 w5 w6 w7 : U32) :
    aspis_core.field.wide_exact.WideExact.from_limbs (Array.make 8#usize [w0,w1,w2,w3,w4,w5,w6,w7]) =
      if w0 ≥ aspis_core.field.P then Result.ok none else
      if w1 ≥ aspis_core.field.P then Result.ok none else
      if w2 ≥ aspis_core.field.P then Result.ok none else
      if w3 ≥ aspis_core.field.P then Result.ok none else
      if w4 ≥ aspis_core.field.P then Result.ok none else
      if w5 ≥ aspis_core.field.P then Result.ok none else
      if w6 ≥ aspis_core.field.P then Result.ok none else
      if w7 ≥ aspis_core.field.P then Result.ok none else
      Result.ok (some (codecWideWords w0 w1 w2 w3 w4 w5 w6 w7))
```

**`wide_from_le_bytes_words` — `lean/refine/AspisCodecWideWords.lean:26`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem wide_from_le_bytes_words (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
      aspis_core.field.wide_exact.WideExact.from_limbs (Array.make 8#usize [
        core.num.U32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b4,b5,b6,b7]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b8,b9,b10,b11]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b12,b13,b14,b15]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b16,b17,b18,b19]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b20,b21,b22,b23]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b24,b25,b26,b27]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b28,b29,b30,b31])])
```

## AspisCodecWord.lean

**`fromLEBytes_cons_nat` — `lean/refine/AspisCodecWord.lean:14`.** Generic arithmetic/library helper. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
private theorem fromLEBytes_cons_nat (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat
```

**`codec_u32_from_le_bytes` — `lean/refine/AspisCodecWord.lean:27`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = (decodeWordLE (codecWordBytes a)).val
```

**`m31_from_le_bytes_refines` — `lean/refine/AspisCodecWord.lean:45`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_from_le_bytes_refines (a : Array U8 4#usize) :
    (do let v ← aspis_core.field.M31.from_le_bytes a
        Result.ok (v.map absM31)) =
    Result.ok ((decodeM31LE (codecWordBytes a)).map
      (fun x => (x.val : AspisV8R15.ExactTowerBase.M31Exact)))
```

**`m31_from_le_bytes_canonical` — `lean/refine/AspisCodecWord.lean:61`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_from_le_bytes_canonical (a : Array U8 4#usize)
    (x : aspis_core.field.M31)
    (h : aspis_core.field.M31.from_le_bytes a = Result.ok (some x)) :
    CanonM31 x
```

**`m31_from_le_bytes_exact` — `lean/refine/AspisCodecWord.lean:78`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_from_le_bytes_exact (a : Array U8 4#usize) :
    ∃ result : Option aspis_core.field.M31,
      aspis_core.field.M31.from_le_bytes a = Result.ok result ∧
      result.map absM31 = (decodeM31LE (codecWordBytes a)).map
        (fun x => (x.val : AspisV8R15.ExactTowerBase.M31Exact)) ∧
      (∀ x, result = some x → CanonM31 x)
```

**`m31_from_le_bytes_accepts_iff` — `lean/refine/AspisCodecWord.lean:97`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_from_le_bytes_accepts_iff (a : Array U8 4#usize) :
    (∃ x, aspis_core.field.M31.from_le_bytes a = Result.ok (some x) ∧ CanonM31 x) ↔
      ∃ v, decodeM31LE (codecWordBytes a) = some v
```

**`codec_u32_roundtrip` — `lean/refine/AspisCodecWord.lean:107`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x
```

**`m31_codec_roundtrip` — `lean/refine/AspisCodecWord.lean:123`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_codec_roundtrip (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (do let bytes ← aspis_core.field.M31.to_le_bytes x
        aspis_core.field.M31.from_le_bytes bytes) = Result.ok (some x)
```

**`codec_u32_to_le_bytes` — `lean/refine/AspisCodecWord.lean:144`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem codec_u32_to_le_bytes (x : U32) :
    codecWordBytes (core.num.U32.to_le_bytes x) = encodeWordLE (codecRawWord x)
```

**`m31_to_le_bytes_refines` — `lean/refine/AspisCodecWord.lean:155`.** Local emitted-source helper/refinement. Establishes exactly the equality, canonicality, domain case, or acceptance equivalence in the complete statement below; it does not establish its callers’ invariants or whole execution. Hypotheses are exactly the explicit proposition parameters shown below, justified by the common paragraph above.

```lean
theorem m31_to_le_bytes_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ bytes : Array U8 4#usize,
      aspis_core.field.M31.to_le_bytes x = Result.ok bytes ∧
      codecWordBytes bytes = encodeM31LE ⟨x.val, hx⟩
```
