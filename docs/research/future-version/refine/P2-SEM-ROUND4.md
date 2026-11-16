# P2-SEM round 4

Continuation from 40b67a55dce. Read /Users/dominic/ZK/AGENTS.md in full.
Environment check passed all four pinned emission hashes. No Rust, emitted
Lean, model, library, toolchain or wallet key changed. Decoded public statement
remains the future endpoint input; public parsing stays with R-BIND.

## Internal linear bounds

AspisSemanticPoseidonBounds.lean proves literal shift-table agreement with
R0P.poseidonInternalShifts, exact u64 partial-sum addition, and exact diagonal
shift/add with raw output below 2^62. These are local arithmetic/source-table
results, not yet execution refinement of internal_linear_lazy or the oracle.
Canonical-limb bound, accumulated-sum bound, sum count and shift bound are
explicit arithmetic domains. The table theorem has the exact in-bounds index
domain; callers still owe these bounds. No width or external contract premise.
All theorem statements and source lines:

AspisSemanticPoseidonBounds.lean:9

```lean
theorem state_internal_shifts (i : Usize) (hi : i.val < 15) :
    ∃ s, Array.index_usize internal_linear_lazy.SHIFTS i = .ok s ∧
      s.val = R0P.poseidonInternalShifts ⟨i.val,hi⟩ ∧ s.val ≤ 16
```

AspisSemanticPoseidonBounds.lean:18

```lean
theorem state_internal_sum_bound (s : U64) (x : U32) (n : Nat)
    (hn : n < 16) (hs : s.val ≤ n * 2147483646) (hx : x.val < 2147483647) :
    (U64.wrapping_add s (core.convert.num.FromU64U32.from x)).val = s.val + x.val ∧
    s.val + x.val ≤ (n+1) * 2147483646
```

AspisSemanticPoseidonBounds.lean:29

```lean
theorem state_internal_diagonal_bound (s : U64) (x : U32) (shift : U32)
    (hs : s.val ≤ 16 * 2147483646) (hx : x.val < 2147483647)
    (hk : shift.val ≤ 16) :
    (U64.wrapping_shl (core.convert.num.FromU64U32.from x) shift).val =
      x.val * 2^shift.val ∧
    (U64.wrapping_add s (U64.wrapping_shl
      (core.convert.num.FromU64U32.from x) shift)).val = s.val + x.val * 2^shift.val ∧
    s.val + x.val * 2^shift.val < 2^62
```

Validation: P2-SEM-r4-poseidonbounds-4, exit 0, wall 4.64s,
peak RSS 4,173,372 KiB, swap 0; each audit exactly propext,
Classical.choice, Quot.sound. Every compile checked HOLD and used fv_slot,
8 GiB/no swap, one lane scope at a time. Full commands, source hashes,
source revisions and receipts (including failures) are in
P2-SEM-ROUND4-COMPILES.json. Reused round-3 dependencies and pinned object
sets by reference; no full replay. Attempts 1/2 failed on scalar-size
normalization and subtraction proof syntax. Attempt 3 was manually stopped
at 7,168,664 KiB (exit 143, 56.74s, swap 0) while the lane-zero proof grew;
the replacement separates symbolic subtraction from numeric bounds. No cap
increase or unchanged retry. Attempt 4 excludes that separate proof.

Status: target not yet established.

## Exact lane-zero arithmetic

AspisSemanticPoseidonZero.lean proves symbolic u64 no-wrap subtraction and
the exact add-P/subtract raw lane-zero calculation, bounded below 2^62.
These are local scalar helper results; the complete linear layer is still
pending. Generic subtraction assumes the subtrahend is at most the minuend.
The specialized theorem assumes only the named 15-limb accumulator and
canonical old-limb bounds. No width or external contract premise.

AspisSemanticPoseidonZero.lean:7

```lean
theorem state_u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val-y.val
```

AspisSemanticPoseidonZero.lean:19

```lean
theorem state_internal_zero_bound (s : U64) (x : U32)
    (hs : s.val ≤ 15 * 2147483646) (hx : x.val < 2147483647) :
    (U64.wrapping_add s (core.convert.num.FromU64U32.from aspis_core.field.P)).val =
      s.val + 2147483647 ∧
    (U64.wrapping_sub
      (U64.wrapping_add s (core.convert.num.FromU64U32.from aspis_core.field.P))
      (core.convert.num.FromU64U32.from x)).val = s.val + 2147483647 - x.val ∧
    s.val + 2147483647 - x.val < 2^62
```

P2-SEM-r4-poseidonzero-2: exit 0, wall 3.41s, peak RSS 4,163,068 KiB,
swap 0; both audits exactly propext, Classical.choice, Quot.sound. The first
attempt failed on explicit u64 size normalization. The separated symbolic
subtraction proof replaces the resource-growing combined attempt above.
Exact receipts/hashes/commands in ROUND4-COMPILES.json. No full replay.

Status: target not yet established.

## Complete ordered limb accumulation

AspisSemanticPoseidonSums.lean proves both complete nested accumulation loops
and exact natural values. The outer theorem produces the Ico suffix sum and
a 15-limb bound, from arbitrary in-bounds nonzero start and a bounded prefix
accumulator. This closes the accumulation loops, not the final linear layer.
Canonical source state and prefix bounds are the named arithmetic domain;
1<=i<=16 is the exact nonzero-lane loop domain. The inner loop's per-cell
budget is discharged inside the outer theorem. Generic array-write indexing
and small increment bounds are local helper domains, also discharged there.
No success or model equation is assumed. No width or external contract premise.
stateLimbs names the literal source order; stateNat is a total view used only
on bounded Ico indices. No existing model changes.

AspisSemanticPoseidonSums.lean:15

```lean
theorem state_limbs_canonical (x : aspis_core.field.QM31) (hx : CanonQM31 x)
    (j : Fin (4#usize).val) : (arrayAt (stateLimbs x) j).val < 2147483647
```

AspisSemanticPoseidonSums.lean:23

```lean
theorem state_array_update {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (x : α) (hi : i.val < n.val) :
    ∃ b, Array.update a i x = .ok b ∧
      ∀ j, arrayAt b j = if j.val = i.val then x else arrayAt a j
```

AspisSemanticPoseidonSums.lean:33

```lean
theorem state_small_increment (i : Usize) (hi : i.val < 16) :
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

AspisSemanticPoseidonSums.lean:45

```lean
theorem state_internal_limb_loop (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize)
    (ha : ∀ j, (arrayAt a j).val +
      (if i.val ≤ j.val then (arrayAt xs j).val else 0) ≤ 16*2147483646) :
    ∃ b, internal_linear_lazy_loop0_loop0 a xs i = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val +
        if i.val ≤ j.val then (arrayAt xs j).val else 0)
```

AspisSemanticPoseidonSums.lean:102

```lean
theorem state_internal_sum_loop (state : Array aspis_core.field.QM31 16#usize)
    (a : Array U64 4#usize) (i : Usize) (hi : 1 ≤ i.val) (hb : i.val ≤ 16)
    (hc : ∀ k, CanonQM31 (arrayAt state k))
    (ha : ∀ j, (arrayAt a j).val ≤ (i.val-1)*2147483646) :
    ∃ b, internal_linear_lazy_loop0 state a i = .ok b ∧
      (∀ j, (arrayAt b j).val ≤ 15*2147483646) ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val +
        ∑ k ∈ Finset.Ico i.val 16, stateNat state k j)
```

P2-SEM-r4-poseidonsums-3: exit 0, wall 9.00s, peak RSS 4,188,700 KiB,
swap 0; all five audits exactly propext, Classical.choice, Quot.sound.
Attempts 1/2 failed on index/let normalization, Usize-size unfolding, and
the interval-sum lemma name. No resource-limit changes. Receipts and source
hashes in ROUND4-COMPILES.json; predecessor objects reused by reference.

Status: target not yet established.

## Complete raw-vector closures

AspisSemanticPoseidonClosures.lean proves successful calls and complete
from_fn arrays for full sums, lane-zero subtraction and every nonzero diagonal
cell, including exact natural values and <2^62 reducer domains. This closes
these source helpers, not yet the final state update loop or model linear layer.
Hypotheses are in-bounds limb/lane indices and accumulated/canonical limb
bounds. The diagonal decrement no-wrap follows from lane>=1, and the shift
table proof discharges the count bound. No width or external contract.
The private result_of_spec only eliminates the library WP specification into
a successful-result witness; its WP premise is supplied by the real from_fn
library theorem, not an assumed behavior of the pinned helper.

AspisSemanticPoseidonClosures.lean:18

```lean
theorem state_internal_full_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (a,xs) i = .ok (r,(a,xs)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val + (arrayAt xs ⟨i.val,by scalar_tac⟩).val ∧ r.val < 2^62
```

AspisSemanticPoseidonClosures.lean:34

```lean
theorem state_internal_full_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + (arrayAt xs j).val) ∧
      (∀ j, (arrayAt b j).val < 2^62)
```

AspisSemanticPoseidonClosures.lean:58

```lean
theorem state_internal_zero_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (a,xs) i = .ok (r,(a,xs)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val + 2147483647 - (arrayAt xs ⟨i.val,by scalar_tac⟩).val ∧ r.val < 2^62
```

AspisSemanticPoseidonClosures.lean:73

```lean
theorem state_internal_zero_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + 2147483647 - (arrayAt xs j).val) ∧
      (∀ j, (arrayAt b j).val < 2^62)
```

AspisSemanticPoseidonClosures.lean:98

```lean
theorem state_internal_diagonal_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (lane i : Usize) (hl : 1 ≤ lane.val) (hb : lane.val < 16) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 16*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (a,xs,lane) i = .ok (r,(a,xs,lane)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val +
        (arrayAt xs ⟨i.val,by scalar_tac⟩).val *
          2^(R0P.poseidonInternalShifts ⟨lane.val-1,by omega⟩) ∧ r.val < 2^62
```

AspisSemanticPoseidonClosures.lean:127

```lean
theorem state_internal_diagonal_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (lane : Usize) (hl : 1 ≤ lane.val) (hb : lane.val < 16)
    (ha : ∀ j, (arrayAt a j).val ≤ 16*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize
        internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs,lane) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + (arrayAt xs j).val *
        2^(R0P.poseidonInternalShifts ⟨lane.val-1,by omega⟩)) ∧
      (∀ j, (arrayAt b j).val < 2^62)
```

P2-SEM-r4-poseidonclosures-6: exit 0, wall 5.64s, peak RSS 4,175,200 KiB,
swap 0; all six audits exactly propext, Classical.choice, Quot.sound.
Attempts 1-5 failed on source tuple-uncurry exposure, let aliases, callback
WP syntax and explicit output types. No resource-limit increase. Full
receipts in ROUND4-COMPILES.json; no full replay.

Status: target not yet established.

## Coordinate algebra to the existing model sum

AspisSemanticPoseidonCoordinates.lean reconstructs the exact tower from four
coordinates, proves its add/subtract/scale/sum laws, and identifies the
natural nonzero-lane sum with the unchanged model's ordered fold. These are
mathematical coordinate identities and a total source raw-reconstruction
refinement, with no hypotheses. The generic finite sum is arbitrary; no
source behavior is assumed. This does not yet compose the whole linear layer.

AspisSemanticPoseidonCoordinates.lean:18

```lean
theorem stateTower_limbs (x : aspis_core.field.QM31) :
    stateTower (fun j => ((arrayAt (stateLimbs x) j).val : M31Exact)) = absQM31 x
```

AspisSemanticPoseidonCoordinates.lean:22

```lean
theorem stateTower_add (f g : Fin (4#usize).val → M31Exact) :
    stateTower (fun j => f j+g j) = stateTower f+stateTower g
```

AspisSemanticPoseidonCoordinates.lean:25

```lean
theorem stateTower_sub (f g : Fin (4#usize).val → M31Exact) :
    stateTower (fun j => f j-g j) = stateTower f-stateTower g
```

AspisSemanticPoseidonCoordinates.lean:28

```lean
theorem stateTower_scale (f : Fin (4#usize).val → M31Exact) (n : Nat) :
    stateTower (fun j => f j*(n:M31Exact)) = stateTower f*(n:QM31Exact)
```

AspisSemanticPoseidonCoordinates.lean:32

```lean
theorem stateTower_sum {ι : Type} (s : Finset ι) (f : ι → Fin (4#usize).val → M31Exact) :
    stateTower (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, stateTower (f i)
```

AspisSemanticPoseidonCoordinates.lean:40

```lean
theorem state_raw_tower (a : Array U64 4#usize) :
    ∃ z, extension_from_raw_limbs a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = stateTower (fun j => ((arrayAt a j).val : M31Exact))
```

AspisSemanticPoseidonCoordinates.lean:46

```lean
theorem state_part_sum_model (a : Array aspis_core.field.QM31 16#usize) :
    stateTower (fun j => ((∑ k ∈ Finset.Ico 1 16, stateNat a k j : Nat) : M31Exact)) =
      (List.ofFn (fun i : Fin 15 => absQM31 (arrayAt a
        ⟨i.val+1,by have := i.isLt; scalar_tac⟩))).foldl (·+·) 0
```

P2-SEM-r4-poseidoncoordinates-2: exit 0, wall 5.72s, peak RSS 4,185,112 KiB,
swap 0; all seven audits exactly propext, Classical.choice, Quot.sound.
Attempt 1 hit the default heartbeat bound in AC simplification of symbolic
terms. Replacement removes commutative sorting and uses source order; no
limit was raised. Exact receipts in ROUND4-COMPILES.json; no full replay.

Status: target not yet established.

## Complete nonzero-lane update loop

AspisSemanticPoseidonDiagonal.lean proves the emitted complete diagonal
suffix loop and each step, canonical outputs, unchanged outside coordinates,
and exact tower full-sum plus model diagonal within the range. This closes
the output loop, not yet the assembled whole linear layer. Domains: 1<=start,
end<=16, canonical input state, full-sum limbs<=16*(P-1). Exhausted ranges
including start>end return unchanged. All range, decrement, shift/add and
reducer-domain bounds are discharged from these arithmetic/index domains
and earlier proved helpers. No external contract or width premise.
stateDiagonal names the existing full-sum/shift arithmetic; its zero branch
is a total-view identity and is never used for an active source update.

AspisSemanticPoseidonDiagonal.lean:19

```lean
theorem state_internal_diagonal_step (full : Array U64 4#usize)
    (state : Array aspis_core.field.QM31 16#usize) (s e : Usize)
    (hl : 1 ≤ s.val) (hs : s.val < e.val) (he : e.val ≤ 16)
    (hf : ∀ j, (arrayAt full j).val ≤ 16*2147483646)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ t b, t.val=s.val+1 ∧
      internal_linear_lazy_loop1.body full {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        stateDiagonal full (arrayAt state j) j else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonDiagonal.lean:57

```lean
theorem state_internal_diagonal_loop (full : Array U64 4#usize)
    (state : Array aspis_core.field.QM31 16#usize) (s e : Usize)
    (hl : 1 ≤ s.val) (he : e.val ≤ 16)
    (hf : ∀ j, (arrayAt full j).val ≤ 16*2147483646)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, internal_linear_lazy_loop1 {start:=s,«end»:=e} state full = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        stateDiagonal full (arrayAt state j) j else absQM31 (arrayAt state j))
```

P2-SEM-r4-poseidondiagonal-2: exit 0, wall 5.03s, peak RSS 4,187,020 KiB,
swap 0; both audits exactly propext, Classical.choice, Quot.sound. Attempt 1
failed on an ambiguous tactic lemma name and an unnecessary source-injectivity
lemma; replacement uses the already-proved abstraction equality directly.
The attempt-1 hash was corrected to the exact uploaded source before the next
launch (the local file had been edited during compilation). Subsequent receipt
collection hashes the uploaded host source. No proof claim used that failed
attempt. Full receipts in ROUND4-COMPILES.json. No full replay.

Status: target not yet established.

## Complete internal_linear_lazy source-to-model refinement

AspisSemanticPoseidonInternal.lean closes actual pinned internal_linear_lazy
against unchanged R0P.poseidonInternalLinear: actual successful execution,
canonical output, and every model lane equality. The only hypothesis is
canonical input state, the named field arithmetic domain. All inner/outer
loop bounds, intermediate canonicality, Usize progress/decrement, u64 sums,
shift-count and shifted-value bounds, zero subtraction safety, and <2^62 raw
reducer domains are proved inside the composed dependency closure. The
coordinate transport does not assume source success or a model equation.
No PlatformWord64, external axiom or external contract is used.
This closes the requested internal linear helper, not the complete state-only
Poseidon oracle, item 7, composition_parts, terminal_parts or EquationEndpoint.

AspisSemanticPoseidonInternal.lean:13

```lean
theorem state_internal_linear_refines (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, internal_linear_lazy state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInternalLinear (fun k => absQM31 (arrayAt state k)) j)
```

P2-SEM-r4-poseidoninternal-2: exit 0, wall 7.79s, peak RSS 4,184,264 KiB,
swap 0; audit exactly propext, Classical.choice, Quot.sound. Attempt 1 failed
on Nat-cast versus OfNat syntax, an initial-array let alias, and ambiguous
dite tactic names. No source-domain change or counterexample. Exact receipts,
command, source hash/revision in ROUND4-COMPILES.json. No full replay.

Status: target not yet established.

## Complete internal round

AspisSemanticPoseidonInternalRound.lean composes actual lane-zero addition,
sbox, array write and complete internal linear execution against the unchanged
R0P.poseidonInternalRound. Hypotheses: canonical state and canonical arbitrary
round constant, the named field domain. All intermediate canonicality and
source success are proved. No constant-table or model-result premise.
This closes one internal round, not interpolated pair selection or the oracle.

AspisSemanticPoseidonInternalRound.lean:12

```lean
theorem state_internal_round_refines (state : Array aspis_core.field.QM31 16#usize)
    (constant : aspis_core.field.QM31)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : CanonQM31 constant) :
    ∃ out, internal_round state constant = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInternalRound (fun k => absQM31 (arrayAt state k)) (absQM31 constant) j)
```

P2-SEM-r4-poseidoninternalround-3: exit 0, wall 3.57s, peak RSS 4,171,028 KiB,
swap 0; audit exactly propext, Classical.choice, Quot.sound. Attempts 1/2
failed on a Fin numeral instance, a source let alias and a redundant tactic;
no limit increase or domain change. Full receipts in ROUND4-COMPILES.json.

Status: target not yet established.

## External matrix raw cells

AspisSemanticPoseidonMat4.lean proves every multiplication and addition
prefix bound in the four emitted external matrix rows, the natural matrix
identity against unchanged R0P.poseidonMat4, and exact actual raw-cell
closure execution with <2^62 output. Prefix bounds and model identity have
no hypotheses. The closure only requires the model's four output/limb
indices; all u32 input matrices are covered, without canonicality.
Output>=4 with bounded limb panics; limb>=4 aborts arrayOutOfBounds before
output dispatch. These cases cover the entire emitted closure domain.
Callers owe bounded output/limb indices for successful model refinement.
This closes the raw-cell helper, not the full external linear layer/oracle.
No width or external contract premise. All u64 no-wrap bounds follow from
the unconditional u32 bound; no large field term is evaluated.

AspisSemanticPoseidonMat4.lean:16

```lean
theorem state_mat4_prefix_bounds (a b c d : U32) :
    (∀ x ∈ [2*a.val,3*a.val,2*b.val,3*b.val,2*c.val,3*c.val,2*d.val,3*d.val,
      2*a.val+3*b.val,2*a.val+3*b.val+c.val,2*a.val+3*b.val+c.val+d.val,
      a.val+2*b.val,a.val+2*b.val+3*c.val,a.val+2*b.val+3*c.val+d.val,
      a.val+b.val,a.val+b.val+2*c.val,a.val+b.val+2*c.val+3*d.val,
      3*a.val+b.val,3*a.val+b.val+c.val,3*a.val+b.val+c.val+2*d.val], x < 2^64) ∧
    (∀ j, stateMat4Nat a.val b.val c.val d.val j < 2^62)
```

AspisSemanticPoseidonMat4.lean:38

```lean
theorem state_mat4_model (a b c d : Nat) (o : Fin 4) :
    (stateMat4Nat a b c d o : M31Exact) =
      R0P.poseidonMat4 ![(a:M31Exact),(b:M31Exact),(c:M31Exact),(d:M31Exact)] o
```

AspisSemanticPoseidonMat4.lean:44

```lean
theorem state_external_mat4_closure (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (ho : output.val < 4) (hl : limb.val < 4) :
    ∃ raw, external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (input,output) limb = .ok (raw,(input,output)) ∧
      raw.val = stateMat4Nat
        (arrayAt (arrayAt input ⟨0,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨1,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨2,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨3,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        ⟨output.val,ho⟩ ∧ raw.val < 2^62
```

AspisSemanticPoseidonMat4.lean:102

```lean
theorem state_external_mat4_output_outside (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (ho : 4 ≤ output.val) (hl : limb.val < 4) :
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb = Result.fail .panic
```

AspisSemanticPoseidonMat4.lean:118

```lean
theorem state_external_mat4_limb_outside (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (hl : 4 ≤ limb.val) :
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb = Result.fail .arrayOutOfBounds
```

P2-SEM-r4-poseidonmat4-5: exit 0, wall 10.81s, peak RSS 4,176,156 KiB,
swap 0; all five audits exactly propext, Classical.choice, Quot.sound.
Attempts 1-4 failed on Fin-function evaluation, explicit raw result types,
u64 size normalization, phased array-read simplification and a modulo bound.
Replacement uses Nat.mod_le for the final output bound; no resource limit
increase or source-domain weakening. Receipts in ROUND4-COMPILES.json.

Status: target not yet established.

## Complete external matrix row

AspisSemanticPoseidonMat4Row.lean refines the actual entire
external_linear_lazy_row, including its emitted array_from_fn_copy loop,
against unchanged R0P.poseidonMat4 over the existing exact tower. Successful
refinement requires only output<4, exactly the model row index; every input
u32 matrix is covered. Output>=4 panics, with no input canonicality premise.
The complete copy loop accepts arbitrary starting output array/index, proves
exact overwritten raw natural cells, and returns exhausted arrays unchanged.
The private stateMatCell merely names the four raw matrix polynomials.
The tower commutation theorem is unconditional symbolic algebra. No external
contract, width premise or success/model-result assumption. This closes the
entire matrix-row helper, not the four-group external layer and its column sums.

AspisSemanticPoseidonMat4Row.lean:19

```lean
theorem state_external_mat4_loop (input : StateMatInput) (output : Usize)
    (ho : output.val < 4) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (input,output) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        stateMatCell input ⟨output.val,ho⟩ j else (arrayAt a j).val)
```

AspisSemanticPoseidonMat4Row.lean:60

```lean
theorem stateTower_mat4 (input : StateMatInput) (o : Fin 4) :
    stateTower (fun j => ((stateMatCell input o j : Nat) : M31Exact)) =
      R0P.poseidonMat4 (fun k => stateTower (fun j =>
        ((arrayAt (arrayAt input ⟨k.val,by have := k.isLt; scalar_tac⟩) j).val : M31Exact))) o
```

AspisSemanticPoseidonMat4Row.lean:75

```lean
theorem state_external_mat4_row_refines (input : StateMatInput) (output : Usize)
    (ho : output.val < 4) :
    ∃ q, external_linear_lazy_row input output = .ok q ∧ CanonQM31 q ∧
      absQM31 q = R0P.poseidonMat4 (fun k : Fin 4 => stateTower (fun j =>
        ((arrayAt (arrayAt input ⟨k.val,by have := k.isLt; scalar_tac⟩) j).val : M31Exact)))
        ⟨output.val,ho⟩
```

AspisSemanticPoseidonMat4Row.lean:94

```lean
theorem state_external_mat4_row_outside (input : StateMatInput) (output : Usize)
    (ho : 4 ≤ output.val) : external_linear_lazy_row input output = Result.fail .panic
```

P2-SEM-r4-poseidonmat4row-2: exit 0, wall 9.08s, peak RSS 4,191,908 KiB,
swap 0; all four audits exactly propext, Classical.choice, Quot.sound.
Attempt 1 failed on globally unfolding the loop continuation, a dependent
index substitution and a redundant tactic. Replacement exposes one named
body equality before the recursive call. No resource-limit increase.
Full receipts in ROUND4-COMPILES.json; no full replay.

Status: target not yet established.

## Four-group addressing and the external map boundary

AspisSemanticPoseidonGroups.lean proves exact group-base multiplication,
each bounded offset addition and the actual four-element extension-limb map.
These are prerequisites, not a proof of the four-group loop. The address
theorem requires only group<4 and offset<4, discharged by future group callers;
it is width-generic. The map theorem takes exactly the existing named trust
contract AspisContracts.CoreArraySliceOps.arrayMap. It does not assume the
conclusion of the requested matrix refinement. No new contract definition
or external axiom is introduced.

The reused contract is contracts/CoreArraySliceOps_arrayMap.lean:21, already
on this branch. Its full statement is:

```lean
def AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)
```

mapList sequences FnMut left-to-right and carries closure state. Justification:
CoreArraySliceOps (HM-D), core::array::{[T; N]}::map, in the verifier trust map
at research 3dbb6b35d88; trust-rows record confirms array map at eleven sites
including Poseidon. The external declaration is FunsExternal_Template.lean:60.
The compiled map theorem's additional axiom core.array.Array.map is this
pinned external, accepted only with the above explicit contract hypothesis.
Its behavior is not discharged from an opaque axiom.

Pinned Rust source inspected read-only: nightly-2026-09-17 rustc
1.100.0-nightly (923c95cdf), library/core/src/array/mod.rs:609-663, map delegates
to try_map/Drain; array/drain.rs:73-97 advances the front pointer then calls
the retained FnMut. The deployed v1.52 platform-tools Rust 1.89.0 source
array/mod.rs:536-578 delegates map to try_map and the drained iterator;
:839-889 fills the output in increasing initialized-index order. These
support the contract's ordered stateful map semantics. Source SHA256:
nightly array/mod.rs 682a3790d394c8ecc91344d89733c7725ea4804bb95b8ad36c8e06ba36a301e1;
nightly array/drain.rs 96afd0e8c9cbba4d20e0990ec35203be48417a30c6d7b909c82b5261514158b9;
v1.52 array/mod.rs b5239b8af6bb1eb99b589518161f7fcf017dc80c275620517d145974cf7029a1.
No toolchain source was modified.

The existing contract/AspisDig objects are reused by reference from p0/dig/objs,
with exact branch/host source hash matches (contract d54a9b79c05d86481e03831c7e404cbe22f9d4faac70b1f67ef81610e2e5926e;
AspisDig 1a8f94f563a791b2958646c341db7bcfc77700131b17d0bae8d6f464cc411aab).
For this module the path is sem, dig, abs, codec, env, pinned model/emission/library
sets: the contracts namespace must resolve to dig before abs. No object copied.

AspisSemanticPoseidonGroups.lean:13

```lean
theorem state_group_offsets (g : Usize) (hg : g.val < 4) :
    (Usize.wrapping_mul 4#usize g).val=4*g.val ∧
    (∀ o : Usize, o.val < 4 →
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) o).val=4*g.val+o.val)
```

AspisSemanticPoseidonGroups.lean:31

```lean
theorem state_extension_map4 (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a b c d : aspis_core.field.QM31) :
    core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324
      (Array.make 4#usize [a,b,c,d]) extension_limbs =
      .ok (Array.make 4#usize [stateLimbs a,stateLimbs b,stateLimbs c,stateLimbs d])
```

P2-SEM-r4-poseidongroups-4: exit 0, wall 1.65s, peak RSS 4,179,436 KiB,
swap 0. Address audit: accepted three logical axioms only. Map audit: those
three plus core.array.Array.map, mapped above. Attempt 1 exposed the opaque
external rather than an executable map definition; no unconditional map
claim is retained. Attempt 2 failed import namespace-prefix resolution;
attempt 3 failed array/list-value normalization. No resource-limit increase.
Full receipts in ROUND4-COMPILES.json.

Status: target not yet established.

## Final source/receipt audit and handoff

P2-SEM-ROUND4-FINAL-AUDIT.json records the exact final source hash, complete
statement and line of every one of the 38 top declarations in 11 modules,
its source-hash-matching successful compile, full command, source revision,
wall/RSS/swap receipt, cap and complete axiom output. The source-only head is
1977f3a8a46. The per-attempt source_revision field is the workspace HEAD
captured at receipt collection; targets were uncommitted new files during
focused compilation and are identified exactly by source_sha256. The final
source-only head and matching hashes identify their committed versions.
No final theorem contains sorry/admit, native_decide/ofReduceBool or a new
axiom. Accepted axiom sets are the three logical axioms, with only the
explicitly contracted state_extension_map4 additionally using pinned
core.array.Array.map (CoreArraySliceOps HM-D). No other external appears.

P2-SEM-ROUND4-DEPENDENCIES.json verifies all 33 local transitive source files
against the selected host source and existing object on the referenced path,
including the existing map contract/AspisDig. This is source-hash/cache
validation, not a new dependency rebuild or coherent release replay.
No object tree was copied. The final environment check again passed all four
pinned source hashes. Host sem footprint: 17,254,873 bytes, below 3 GB.
No wallet/account keys created, removed or changed. git diff --check passed.
No full frozen manifest or unrelated runtime/adversarial suite was run:
the complete oracle and dependent bridges are not yet green. The manually
stopped combined-zero attempt and its replacement are retained above.

Established: complete pinned internal_linear_lazy refinement to unchanged
R0P.poseidonInternalLinear, and internal_round to R0P.poseidonInternalRound,
with actual successful execution and canonical output. Bounds for ordered
sums, shifts, decrement/increment, zero subtraction and reducer domains are
discharged internally from canonical input. Complete external matrix raw-cell
and external_linear_lazy_row refinements to existing R0P.poseidonMat4 hold on
every u32 input matrix, with exact out-of-domain aborts. Group addressing is
width-generic. The four-element extension map is conditional only on the
existing named external-library contract, justified and audited above.

Retained caller obligations: canonical state/constant inputs for internal
field arithmetic; bounded output/index/range domains for generic helpers,
discharged by their whole-function compositions where stated. No model
permutation, source success, field equality, honest-run property, cryptographic
premise or platform-width axiom has been added as a hypothesis.

Remaining in prescribed order: complete external four-group/column-sum layer,
packed external layer and full rounds, constant interpolation and round-pair
joins, then the complete projected state-only oracle against the existing
Poseidon model. Item 7's factored/packed-selector-tensor/tensor-basis/windowed
kernels remain open. composition_parts and terminal_parts remain open. The
carried fields sem.claims, sem.extra, sem.before_z1, sem.roots, sem.alpha,
sem.z and EquationEndpoint remain open. The final join must accept the decoded
public statement; public parse stays with R-BIND. No genuine counterexample
was found. The external map boundary is an explicit named trust hypothesis,
not an unproved mathematical equality hidden in a structure.

Next concrete deliverable: compose the four matrix rows into the actual
external_linear_lazy_loop0 group update (the offsets, exact map under
CoreArraySliceOps.arrayMap, and whole row theorem are now available), then
prove the four column-sum closures and output loop against
R0P.poseidonExternalLinear. This precedes the packed/full-round oracle join.

Status: target not yet established.
