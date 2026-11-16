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
