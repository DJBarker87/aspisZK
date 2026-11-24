# RR-KS round 35: missing sibling branch, partial

Proved: when the active loop item is the last item and its sibling lookup returns none, the emitted loop body returns the missing-sibling state. Open: the five digest-branch operational traces, loop induction, deployed-verifier NodeTagSeparated, nodeC cut recovery, word alignment, failure-or-collision transport and campaign figure. This local source-helper result advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The result uses item-29 on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e, for source 3f7ef8d44b9; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical rather than a Lean proof. Measured public lengths are 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS35.body_last_missing` (lean/refine/AspisRRKS35Short.lean:10):

```lean
theorem body_last_missing (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (active : i < n) (last : ¬ Usize.wrapping_add i 1#usize < n)
    (missing : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok none) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt «at» w i index =
      .ok (done (none, idx, nxt))
```

`runtime` is the existing RuntimeSha256Value oracle reading. `active`, `last` and `missing` select an execution branch; they impose no restriction on adversarial submissions or queries. The theorem establishes a body value, not an operational read trace or a whole-verifier refinement. Its external constants are `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (trust row SdkTypeModels, HM-A), and `solana_sha256_hasher.hashv` (RuntimeSha256Value).

The focused compile and axiom audit are in `RR-KS-ROUND35-RECEIPTS.json`, with the ordered search path in `RR-KS-ROUND35-LEAN-PATH.txt`; existing dependency objects were reused. The next step is to reify the active digest branches including intermediate failures, prove agreement with the emitted body, and compose the loop trace. The nodeC terminal recovery has not been attempted. landing check exits 0.

Status: target not yet established.
