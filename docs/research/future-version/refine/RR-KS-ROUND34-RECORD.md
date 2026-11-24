# RR-KS round 34: completed-loop branch, partial

Proved: the emitted merged-level loop body returns its finished state when its index is not below the count. Open: operational reification of the five digest branches and errors, iteration, attachment of NodeTagSeparated to every deployed-verifier node input, nodeC cut recovery, word alignment, failure-or-collision transport, and the campaign figure. This local source-helper result advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The result uses item-29 on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e, for source 3f7ef8d44b9; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical rather than a Lean proof. Measured public lengths are 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS34.body_done` (lean/refine/AspisRRKS34Done.lean:9):

```lean
theorem body_done (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (finished : ¬ i < n) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt «at» w i index =
      .ok (done (some (w, «at»), idx, nxt))
```

The hypothesis `finished` selects the loop completion branch; it does not restrict adversarial submissions or queries. The theorem is a local value-level source helper. It does not provide an operational query trace or prove a deployed-verifier separation theorem. The external constants in its axiom audit are `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (trust row SdkTypeModels, HM-A), and `solana_sha256_hasher.hashv` (RuntimeSha256Value). No external behavior contract is assumed.

The focused compile and axiom audit are in `RR-KS-ROUND34-RECEIPTS.json`, with its ordered search path in `RR-KS-ROUND34-LEAN-PATH.txt`; existing dependency objects were reused. The next step is to reify each bind of the five digest branches, including failure and short-input paths, and prove its interpreter agrees with the emitted body before composing the loop trace. NodeC terminal recovery has not been attempted. landing check exits 0.

Status: target not yet established.
