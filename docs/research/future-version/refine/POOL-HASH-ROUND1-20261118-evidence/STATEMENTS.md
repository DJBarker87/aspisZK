# Round 1 theorem statements

These are local source-helper theorems and exact emitted success/range results.
They are not model Poseidon equivalence or cryptographic security statements.
The namespace is `AspisRefine.PoolHash1`, with the `Wide` suffix for the
scalar-expression files. Each block uses its source file's imports, opens,
aliases and definitions. All explicit binders are reproduced.

`Canon x` means `x.val < 2147483647`; `State` is `Array U32 16#usize`;
`Range` is `core.ops.range.Range Usize`. `CanonicalWords11` is the unchanged
round-11 elementwise bound. A total-correctness triple implies an actual
successful result equation by `spec_result`, not merely partial correctness.
`RoundInv n (iter,state)` means `iter.end = n`, `iter.start.val ≤ n.val`,
and canonical state. The loop measure is `n.val - iter.start.val`.

For the generic scalar checker, `Expr.word i` denotes a canonical U32 widened
to U64, `lit` a literal U64, and the four arithmetic constructors denote the
actual U64 wrapping operations. `evalN` uses natural addition, subtraction,
multiplication and multiplication by a power of two; `evalU` uses the U64
operations. `lo` and `hi` propagate intervals from `[0,2147483646]`.
`Safe` recursively requires each add/product/shift upper bound below `2^62`,
each subtraction's rhs upper bound at most its lhs lower bound, and each
shift count below 64. Every use in a concrete certificate has a closed proof
of `Safe` and of its final upper bound below `2^62`.

## initial_constants

[AspisPoolHashConstants1.lean](../../lean/refine/AspisPoolHashConstants1.lean:10)

```lean
theorem initial_constants :
    ∀ c ∈ aspis_statement.poseidon2.EXTERNAL_INITIAL.val, CanonicalWords11 c
```

## final_constants

[AspisPoolHashConstants1.lean](../../lean/refine/AspisPoolHashConstants1.lean:15)

```lean
theorem final_constants :
    ∀ c ∈ aspis_statement.poseidon2.EXTERNAL_FINAL.val, CanonicalWords11 c
```

## internal_constants

[AspisPoolHashConstants1.lean](../../lean/refine/AspisPoolHashConstants1.lean:20)

```lean
theorem internal_constants : CanonicalWords11 aspis_statement.poseidon2.INTERNAL
```

## shifts_bound

[AspisPoolHashConstants1.lean](../../lean/refine/AspisPoolHashConstants1.lean:24)

```lean
theorem shifts_bound :
    ∀ s ∈ aspis_statement.poseidon2.INTERNAL_SHIFTS.val, s.val ≤ 16
```

## external_linear_spec

[AspisPoolHashExternalLinear1.lean](../../lean/refine/AspisPoolHashExternalLinear1.lean:12)

```lean
@[step] theorem external_linear_spec (state : Array U32 16#usize)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.external_linear_lazy state ⦃ CanonicalWords11 ⦄
```

## external_sboxes

[AspisPoolHashExternalRound1.lean](../../lean/refine/AspisPoolHashExternalRound1.lean:17)

```lean
@[step] theorem external_sboxes (constants : State) (iter : Range) (state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state)
    (he : iter.end = 16#usize) (hs : iter.start.val ≤ 16) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 iter state constants
      ⦃ CanonicalWords11 ⦄
```

## external_round

[AspisPoolHashExternalRound1.lean](../../lean/refine/AspisPoolHashExternalRound1.lean:47)

```lean
theorem external_round (constants state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state) :
    (do
      let s ← aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        { start
```

## spec_result

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:15)

```lean
theorem spec_result {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ out, m = .ok out ∧ p out
```

## add_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:22)

```lean
@[step] theorem add_spec (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.add x y ⦃ Canon ⦄
```

## reduce_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:33)

```lean
@[step] theorem reduce_spec (x : U64) :
    aspis_core.field.M31.reduce_u62 x ⦃ Canon ⦄
```

## mul_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:44)

```lean
@[step] theorem mul_spec (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.mul x y ⦃ Canon ⦄
```

## pow5_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:59)

```lean
@[step] theorem pow5_spec (x : U32) (hx : Canon x) :
    aspis_statement.poseidon2.pow5 x ⦃ Canon ⦄
```

## index_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:68)

```lean
@[step] theorem index_spec {N : Usize} (xs : Array U32 N) (i : Usize)
    (hx : CanonicalWords11 xs) (hi : i.val < N.val) :
    Array.index_usize xs i ⦃ Canon ⦄
```

## update_spec

[AspisPoolHashField1.lean](../../lean/refine/AspisPoolHashField1.lean:78)

```lean
@[step] theorem update_spec {N : Usize} (xs : Array U32 N) (i : Usize) (x : U32)
    (hx : CanonicalWords11 xs) (hi : i.val < N.val) (hc : Canon x) :
    Array.update xs i x ⦃ CanonicalWords11 ⦄
```

## widen_byte_spec

[AspisPoolHashInternalLinear1.lean](../../lean/refine/AspisPoolHashInternalLinear1.lean:12)

```lean
@[step] theorem widen_byte_spec (x : U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ y => y.val = x.val ⦄
```

## internal_linear_spec

[AspisPoolHashInternalLinear1.lean](../../lean/refine/AspisPoolHashInternalLinear1.lean:16)

```lean
@[step] theorem internal_linear_spec (state : Array U32 16#usize)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.internal_linear_lazy state ⦃ CanonicalWords11 ⦄
```

## internal_round

[AspisPoolHashInternalRound1.lean](../../lean/refine/AspisPoolHashInternalRound1.lean:11)

```lean
theorem internal_round (c : U32) (state : Array U32 16#usize)
    (cc : Canon c) (hc : CanonicalWords11 state) :
    (do
      let x ← Array.index_usize state 0#usize
      let y ← aspis_core.field.M31.add x c
      let z ← aspis_statement.poseidon2.pow5 y
      let s ← Array.update state 0#usize z
      aspis_statement.poseidon2.internal_linear_lazy s) ⦃ CanonicalWords11 ⦄
```

## mat4_spec

[AspisPoolHashMat4_1.lean](../../lean/refine/AspisPoolHashMat4_1.lean:10)

```lean
@[step] theorem mat4_spec (a b c d : U32)
    (ha : Canon a) (hb : Canon b) (hc : Canon c) (hd : Canon d) :
    aspis_statement.poseidon2.mat4_lazy_values a b c d ⦃ CanonicalWords11 ⦄
```

## permutation_spec

[AspisPoolHashPermutation1.lean](../../lean/refine/AspisPoolHashPermutation1.lean:11)

```lean
theorem permutation_spec (state : State) (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced state ⦃ CanonicalWords11 ⦄
```

## permutation_success

[AspisPoolHashPermutation1.lean](../../lean/refine/AspisPoolHashPermutation1.lean:18)

```lean
theorem permutation_success : PermutationSuccessGoal11
```

## zero_state_canonical

[AspisPoolHashPermutation1.lean](../../lean/refine/AspisPoolHashPermutation1.lean:24)

```lean
theorem zero_state_canonical : CanonicalWords11 ZeroState1
```

## zero_state_success

[AspisPoolHashPermutation1.lean](../../lean/refine/AspisPoolHashPermutation1.lean:31)

```lean
theorem zero_state_success :
    ∃ out : State,
      aspis_statement.poseidon2.permute_optimized_untraced ZeroState1 = .ok out ∧
      CanonicalWords11 out
```

## final_sboxes

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:12)

```lean
@[step] theorem final_sboxes (constants : State) (iter : Range) (state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state)
    (he : iter.end = 16#usize) (hs : iter.start.val ≤ 16) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 iter state constants
      ⦃ CanonicalWords11 ⦄
```

## initial_constant_spec

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:42)

```lean
@[step] theorem initial_constant_spec (i : Usize) (hi : i.val < 4) :
    Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL i ⦃ CanonicalWords11 ⦄
```

## final_constant_spec

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:49)

```lean
@[step] theorem final_constant_spec (i : Usize) (hi : i.val < 4) :
    Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL i ⦃ CanonicalWords11 ⦄
```

## initial_phase

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:56)

```lean
@[step] theorem initial_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 4#usize)
    (hs : iter.start.val ≤ 4) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0 iter state
      ⦃ CanonicalWords11 ⦄
```

## internal_phase

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:86)

```lean
@[step] theorem internal_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 14#usize)
    (hs : iter.start.val ≤ 14) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop1 iter state
      ⦃ CanonicalWords11 ⦄
```

## final_phase

[AspisPoolHashPhases1.lean](../../lean/refine/AspisPoolHashPhases1.lean:116)

```lean
@[step] theorem final_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 4#usize)
    (hs : iter.start.val ≤ 4) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 iter state
      ⦃ CanonicalWords11 ⦄
```

## add_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:14)

```lean
theorem add_success (x y : U32) (hx : Canon x) (hy : Canon y) :
    ∃ out, aspis_core.field.M31.add x y = .ok out ∧ Canon out
```

## mul_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:18)

```lean
theorem mul_success (x y : U32) (hx : Canon x) (hy : Canon y) :
    ∃ out, aspis_core.field.M31.mul x y = .ok out ∧ Canon out
```

## reduce_u62_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:24)

```lean
theorem reduce_u62_success (x : U64) (_hx : x.val < 2^62) :
    ∃ out, aspis_core.field.M31.reduce_u62 x = .ok out ∧ Canon out
```

## pow5_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:28)

```lean
theorem pow5_success (x : U32) (hx : Canon x) :
    ∃ out, aspis_statement.poseidon2.pow5 x = .ok out ∧ Canon out
```

## external_round_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:32)

```lean
theorem external_round_success (constants state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state) :
    ∃ out, (do
      let s ← aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        { start
```

## internal_round_success

[AspisPoolHashSuccess1.lean](../../lean/refine/AspisPoolHashSuccess1.lean:41)

```lean
theorem internal_round_success (c : U32) (state : State)
    (cc : Canon c) (hc : CanonicalWords11 state) :
    ∃ out, (do
      let x ← Array.index_usize state 0#usize
      let y ← aspis_core.field.M31.add x c
      let z ← aspis_statement.poseidon2.pow5 y
      let s ← Array.update state 0#usize z
      aspis_statement.poseidon2.internal_linear_lazy s) = .ok out ∧
      CanonicalWords11 out
```

## interval

[AspisPoolHashWide1.lean](../../lean/refine/AspisPoolHashWide1.lean:75)

```lean
theorem interval (e : Expr) (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    lo e ≤ evalN xs e ∧ evalN xs e ≤ hi e
```

## sub_value

[AspisPoolHashWide1.lean](../../lean/refine/AspisPoolHashWide1.lean:85)

```lean
theorem sub_value (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val-y.val
```

## shl_value

[AspisPoolHashWide1.lean](../../lean/refine/AspisPoolHashWide1.lean:97)

```lean
theorem shl_value (x : U64) (s : U32) (hs : s.val < 64)
    (hb : x.val*2^s.val < 2^62) :
    (U64.wrapping_shl x s).val = x.val*2^s.val
```

## correct

[AspisPoolHashWide1.lean](../../lean/refine/AspisPoolHashWide1.lean:107)

```lean
theorem correct (e : Expr) (hs : Safe e) (xs : Nat → U32)
    (hc : ∀ i, Canon (xs i)) : (evalU xs e).val = evalN xs e
```

## bounded

[AspisPoolHashWide1.lean](../../lean/refine/AspisPoolHashWide1.lean:143)

```lean
theorem bounded (e : Expr) (hs : Safe e) (hb : hi e < 2^62)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62
```

## external_certificates

[AspisPoolHashWideExternal1.lean](../../lean/refine/AspisPoolHashWideExternal1.lean:97)

```lean
theorem external_certificates :
    ∀ e ∈ externalSites, Safe e ∧ hi e < 2^62
```

## external_no_wrap

[AspisPoolHashWideExternal1.lean](../../lean/refine/AspisPoolHashWideExternal1.lean:101)

```lean
theorem external_no_wrap (e : Expr) (he : e ∈ externalSites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62
```

## internal_certificates

[AspisPoolHashWideInternal1.lean](../../lean/refine/AspisPoolHashWideInternal1.lean:154)

```lean
theorem internal_certificates :
    ∀ e ∈ internalSites, Safe e ∧ hi e < 2^62
```

## internal_no_wrap

[AspisPoolHashWideInternal1.lean](../../lean/refine/AspisPoolHashWideInternal1.lean:207)

```lean
theorem internal_no_wrap (e : Expr) (he : e ∈ internalSites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62
```

## mat4_certificates

[AspisPoolHashWideMat41.lean](../../lean/refine/AspisPoolHashWideMat41.lean:73)

```lean
theorem mat4_certificates :
    ∀ e ∈ mat4Sites, Safe e ∧ hi e < 2^62
```

## mat4_no_wrap

[AspisPoolHashWideMat41.lean](../../lean/refine/AspisPoolHashWideMat41.lean:77)

```lean
theorem mat4_no_wrap (e : Expr) (he : e ∈ mat4Sites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62
```

