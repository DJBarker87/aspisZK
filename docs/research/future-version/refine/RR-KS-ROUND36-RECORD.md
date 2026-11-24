# RR-KS round 36: five successful digest branches, partial

Proved: five local source-helper results covering the successful paired and sibling digest branches of one item-29 loop body. Each relates the emitted body value to a separate one-read reification of the corresponding digest input. Open: traces for intermediate failures, including failures after a digest, the loop induction and a proof that the reified calls exhaust its operational reads, and deployed-verifier NodeTagSeparated. NodeC cut recovery, word alignment, failure-or-collision transport and the campaign figure remain open. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

These statements use the item-29 pin of record: source 3f7ef8d44b9, on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. Public lengths measured for this emission are 1520 for transfer and 1524 for withdrawal. Earlier compiled dependencies were reused.

Every result assumes `runtime`, the existing RuntimeSha256Value.digest oracle contract. The other named hypotheses select an execution path and successful array/slice operations: `active`, `last` or `hasNext`, `even` or `odd`, `unpaired` or `paired`, `found`, and the relevant `readCur`, `readCurNext`, `readNext`, `readNext2`, `readNxt`, `writeIdx` equalities. They are branch conditions, not restrictions on adversarial submissions or queries. In particular, `writeIdx` and `readNext2` occur after the digest: these results do not establish what was read when those operations fail. The reification is not yet a complete instrumented operational semantics for the loop. Round 32 supplies sibling width and per-call decoder rejection; these results alone do not attach that rejection to all loop reads.

The emitted externals in the axiom audits are `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels, HM-A), and `solana_sha256_hasher.hashv` (RuntimeSha256Value). No other external or added axiom occurs.

`AspisRR.RoundKS36.body_last_even` (lean/refine/AspisRRKS36Last.lean:10):

```lean
theorem body_last_even (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize)
    (active : i < n) (last : ¬ Usize.wrapping_add i 1#usize < n)
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (even : index &&& 1#u32 = 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts (Array.to_slice a) sibling)))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, 0#u32)) ∧
    DigCode.trace H (nodeCall (Array.to_slice a) sibling) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ sibling.val.map byteOf]
```

`AspisRR.RoundKS36.body_last_odd` (lean/refine/AspisRRKS36Odd.lean:10):

```lean
theorem body_last_odd (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize)
    (active : i < n) (last : ¬ Usize.wrapping_add i 1#usize < n)
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (odd : index &&& 1#u32 ≠ 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts sibling (Array.to_slice a))))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, 0#u32)) ∧
    DigCode.trace H (nodeCall sibling (Array.to_slice a)) =
      [[0x12] ++ sibling.val.map byteOf ++ [0xFF] ++ (Array.to_slice a).val.map byteOf]
```

`AspisRR.RoundKS36.body_next_even` (lean/refine/AspisRRKS36NextEven.lean:10):

```lean
theorem body_next_even (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize) (next : U32)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (readNext : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok next)
    (unpaired : next ≠ (index ^^^ 1#u32))
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (even : index &&& 1#u32 = 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts (Array.to_slice a) sibling)))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, next)) ∧
    DigCode.trace H (nodeCall (Array.to_slice a) sibling) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ sibling.val.map byteOf]
```

`AspisRR.RoundKS36.body_next_odd` (lean/refine/AspisRRKS36NextOdd.lean:10):

```lean
theorem body_next_odd (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize) (next : U32)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (readNext : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok next)
    (unpaired : next ≠ (index ^^^ 1#u32))
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (odd : index &&& 1#u32 ≠ 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts sibling (Array.to_slice a))))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, next)) ∧
    DigCode.trace H (nodeCall sibling (Array.to_slice a)) =
      [[0x12] ++ sibling.val.map byteOf ++ [0xFF] ++ (Array.to_slice a).val.map byteOf]
```

`AspisRR.RoundKS36.body_pair` (lean/refine/AspisRRKS36Pair.lean:10):

```lean
theorem body_pair (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a b : Array U8 32#usize) (old : DigestBytes)
    (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize) (next2 : U32)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (paired : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok (index ^^^ 1#u32))
    (readCur : Array.index_usize cur i = .ok a)
    (readCurNext : Array.index_usize cur (Usize.wrapping_add i 1#usize) = .ok b)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (readNext2 : (if Usize.wrapping_add i 2#usize < n then
      Array.index_usize idx (Usize.wrapping_add i 2#usize) else .ok 0#u32) = .ok next2)
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts (Array.to_slice a) (Array.to_slice b))))),
        «at», Usize.wrapping_add w 1#usize, Usize.wrapping_add i 2#usize, next2)) ∧
    DigCode.trace H (nodeCall (Array.to_slice a) (Array.to_slice b)) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ (Array.to_slice b).val.map byteOf]
```

The focused compiles and axiom audits are in `RR-KS-ROUND36-RECEIPTS.json`; the ordered search path is in `RR-KS-ROUND36-LEAN-PATH.txt`. One earlier non-final-even attempt failed and was replaced after normalising its branch condition; it is not evidence for the committed result. landing check exits 0.

Next: reify the whole body with every failure path and prove agreement and trace separation; then compose it through the loop, derive deployed-verifier NodeTagSeparated, and construct the terminal nodeC recovery using round 23 and round 29. Transport C and the campaign figure have not been established.

Status: target not yet established.
