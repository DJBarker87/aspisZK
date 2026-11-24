# BORROW-FIX round 116

[checkpoint_common_sequences116](../lean/refine/AspisCheckpointCommonSequences116.lean#L8) is a pure local source-helper theorem. It identifies the two pointwise lane-sequence witnesses used by the round-94 and round-95 image helpers with `laneSequences82 lanes`, and hence with each other. It does not itself construct the image witnesses or establish a withdrawal class, transaction composition, or source-to-model refinement.

Its full statement is:

```lean
theorem checkpoint_common_sequences116
    (lanes : Array LaneState59 8#usize) (masterSeq checkpointSeq : Array U64 8#usize)
    (masterPointwise : ∀ i : Fin 8, masterSeq.val[i.val]'(by simp) =
      (lanes.val[i.val]'(by simp)).tree.next_leaf_index)
    (checkpointPointwise : ∀ i : Fin 8, checkpointSeq.val[i.val]'(by simp) =
      (lanes.val[i.val]'(by simp)).tree.next_leaf_index) :
    masterSeq = laneSequences82 lanes ∧ checkpointSeq = laneSequences82 lanes ∧
      masterSeq = checkpointSeq
```

`lanes` is the planned lane array; `masterSeq` and `checkpointSeq` select the image helpers' witnesses. The two pointwise hypotheses are exactly the respective conclusions of those helpers and are used to identify their arrays, not new runtime assumptions. Array and list extensionality and the eight finite indices establish the equalities. No external contract is used in this lemma. Items 32 and 33 are adopted; neither is used in this pure proof.

The [receipt](BORROW-FIX-ROUND116-20261118-evidence/COMPILES.json) records the focused X21 compile, with the source parent revision and the hash of the new source. The reused host runner printed its earlier stored revision, `02a128cd1978760001a769ada7fcbed534d8bc70`; the source parent recorded in the receipt is `1ec94d91967da882eee2e5cc517df68ad0e7692a`. The runner used the lane overlay and referenced X21 paths shown in the receipt. Lean reports only `propext`, `Classical.choice`, and `Quot.sound`. No unchanged compile was repeated.

The lane identity and routed lane equality (A2), the instantiated round-60 class (A3), transaction classes, sequence solvency, and the joint real-shaped satisfier remain open. In particular, equal lane identifiers alone do not establish that the withdrawal's lane state is the decoded checkpoint lane. Item 31 remains suspended until the composed witness over images written by a real checkpoint run compiles and its premises are audited together.

landing check exits 0.

Status: target not yet established.
