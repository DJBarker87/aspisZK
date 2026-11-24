# BORROW-FIX round 68 — symbolic vector pushes

Status: target not yet established. This is a partial result within item 1. The checkpoint run and item-31 witness are not established. Item 31 remains suspended. Item 32 adopts row R; item 33 adopts `each_ref` and `map`. Neither is used by these local helpers.

## Established

The following are local source-helper theorems, not a checkpoint execution or source-to-model refinement. They use the existing Aeneas `Vec.push_spec`, which states the adopted standard-library push behavior. Each full statement follows; `pushList68` is the recursive list of actual `Vec.push` operations in its source file.

[AspisCheckpointPush68.lean](../lean/refine/AspisCheckpointPush68.lean:9):

```lean
theorem checkpoint_push68 {T : Type} (v : alloc.vec.Vec T) (x : T)
    (bound : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ fun out =>
      out.val = v.val ++ [x] ∧ out.val.length = v.val.length + 1 ⦄
```

[AspisCheckpointPushList68.lean](../lean/refine/AspisCheckpointPushList68.lean:14):

```lean
theorem checkpoint_push_list68 {T : Type} (xs : List T) (v : alloc.vec.Vec T)
    (bound : v.val.length + xs.length ≤ Usize.max) :
    pushList68 v xs ⦃ fun out => out.val = v.val ++ xs ⦄
```

[AspisCheckpointPushEight68.lean](../lean/refine/AspisCheckpointPushEight68.lean:8):

```lean
theorem checkpoint_push_eight68 {T : Type} (v : alloc.vec.Vec T)
    (a b c d e f g h : T) (bound : v.val.length + 8 ≤ Usize.max) :
    (do
      let v ← alloc.vec.Vec.push v a
      let v ← alloc.vec.Vec.push v b
      let v ← alloc.vec.Vec.push v c
      let v ← alloc.vec.Vec.push v d
      let v ← alloc.vec.Vec.push v e
      let v ← alloc.vec.Vec.push v f
      let v ← alloc.vec.Vec.push v g
      let v ← alloc.vec.Vec.push v h
      .ok v) ⦃ fun out => out.val = v.val ++ [a,b,c,d,e,f,g,h] ⦄
```

`checkpoint_push68` proves that a successful push appends the element and increases length by one. Its `bound` hypothesis ensures the modeled vector length can increase without exceeding `Usize.max`. `checkpoint_push_list68` proves by induction that pushing any list retains the vector prefix and appends the list in order; its bound covers the final length and therefore every intermediate push. `checkpoint_push_eight68` instantiates that induction for eight elements with the corresponding length bound. The elements and initial vector are arbitrary. These results do not show that the checkpoint decoder's interleaved lane reads and pushes succeed, or connect the resulting vector to the boxed conversion.

## Item 31 scope

No item-31 witness is established. The existing withdrawal tower is V1 and `joint_load64` retains a successful checkpoint-run hypothesis and its observation premises. This round establishes no common-account-table composition, no deposit-lane image link, and no new claim about lane, index, amounts, or later-stage observations.

## Stopping point

Stopped within item 1 after the generic and inductive push results. The next step is to connect the interleaved emitted lane decodes to the push sequence and round 66's boxed conversion, then construct a source-shaped successful checkpoint run. Item 2's composed withdrawal witness and item 3's row-R derivations and `history65` were not reached. The allocator-success observation remains necessary. No counterexample is claimed.

X21 pin `25693841f3e`; [ordered search path](BORROW-FIX-ROUND68-20261118-evidence/LEAN-PATH.txt) and [compile receipts](BORROW-FIX-ROUND68-20261118-evidence/COMPILES.json). The source revision is the merged base, with new source bytes identified by their hashes. All attempts ran separately with an eight-GiB cap and zero swap. The three final source-matching compiles exit 0; their printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Earlier attempts failed elaboration and each subsequent attempt changed its source. No unchanged compile was repeated. The existing round-66 and round-67 results were reused. No background job remains.

landing check exits 0.

Status: target not yet established.
