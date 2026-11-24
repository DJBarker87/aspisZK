# RR-KS round 33: node operand separation, partial

Proved: fixed-width node arrays and successful sibling slices have width 32, and all three operand arrangements used by the five digest sites are rejected by the decoder. Open: the five-branch operational loop trace, its attachment to every deployed-verifier node input, nodeC cut recovery, word alignment, failure-or-collision transport and the campaign figure. These local source-helper results advance the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The result uses the item-29 on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e, for source 3f7ef8d44b9, with devnet run 7b passed. The call-graph check c00a8de6d66 is lexical rather than a Lean proof. Measured public lengths are 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS33.array_width` (lean/refine/AspisRRKS33Operands.lean:12):

```lean
theorem array_width (a : Array U8 32#usize) :
    (Array.to_slice a).val.length = 32
```

This is a local source-helper fact, with no hypotheses beyond the typed array. It does not identify any execution site.

`AspisRR.RoundKS33.operand_cases` (lean/refine/AspisRRKS33Operands.lean:16):

```lean
theorem operand_cases (slot : Slice U8) («at» : Usize) (sibling : Slice U8)
    (a b : Array U8 32#usize)
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (T : Table Bytes State) :
    (Array.to_slice a).val.length = 32 ∧ sibling.val.length = 32 ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts (Array.to_slice a) (Array.to_slice b))) T = none ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts (Array.to_slice a) sibling)) T = none ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts sibling (Array.to_slice a))) T = none
```

The sole hypothesis is successful sibling-range extraction, an execution condition rather than a restriction on an adversary. The three decoder conclusions cover array/array, array/sibling and sibling/array operands; this does not show which operands the loop actually reads, or give the loop trace. No hypothesis restricts adversarial submissions or queries. This is a local source-helper theorem, not a source-to-model refinement or a campaign theorem.

The focused compile, source hash, search path, and axiom audits are in `RR-KS-ROUND33-RECEIPTS.json` and `RR-KS-ROUND33-LEAN-PATH.txt`; prior dependency objects were reused. The next step is bind-by-bind operational reification of the emitted five-branch loop body, including the short and error paths, followed by iteration and the deployed-verifier separation attachment. NodeC terminal recovery has not been attempted. landing check exits 0.

Status: target not yet established.
