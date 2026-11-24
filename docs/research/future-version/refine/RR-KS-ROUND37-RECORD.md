# RR-KS round 37: paired branch after-digest failure, partial

Proved a local source-helper result for a paired loop-body branch that fails at the subsequent index read, and recorded the separate one-read reification for its digest input. Open: the operational trace of this failure and all remaining branches, loop induction, deployed-verifier NodeTagSeparated, nodeC cut recovery, word alignment, failure-or-collision transport, and the campaign figure. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The statement concerns the item-29 pin of record: source 3f7ef8d44b9, on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. The measured P is 1520 for transfer and 1524 for withdrawal. This is a local value equality paired with a separate reified trace, not a proof that the emitted execution produces that trace.

`AspisRR.RoundKS37.body_pair_next2_failure` (lean/refine/AspisRRKS37PairFail.lean:10):

```lean
theorem body_pair_next2_failure (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a b : Array U8 32#usize) (old : DigestBytes)
    (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (paired : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok (index ^^^ 1#u32))
    (readCur : Array.index_usize cur i = .ok a)
    (readCurNext : Array.index_usize cur (Usize.wrapping_add i 1#usize) = .ok b)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (readNext2 : (if Usize.wrapping_add i 2#usize < n then
      Array.index_usize idx (Usize.wrapping_add i 2#usize) else .ok 0#u32) = .fail .arrayOutOfBounds) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .fail .arrayOutOfBounds ∧
    DigCode.trace H (nodeCall (Array.to_slice a) (Array.to_slice b)) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ (Array.to_slice b).val.map byteOf]
```

The `runtime` hypothesis is the existing RuntimeSha256Value.digest contract. `active`, `hasNext`, `paired`, `readCur`, `readCurNext`, `readNxt`, and `readNext2` select the stated branch and operation outcomes; they are execution conditions, not restrictions on adversary submissions or queries. The theorem establishes that the body returns the indicated failure and that the separately reified digest call has the indicated single-read trace. It does not establish operational trace agreement, a loop invariant, or source-to-model refinement.

The axiom audit lists `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels, HM-A), and `solana_sha256_hasher.hashv` (RuntimeSha256Value), alongside the standard Lean axioms. The focused compile and audit are in `RR-KS-ROUND37-RECEIPTS.json`; the search path is in `RR-KS-ROUND37-LEAN-PATH.txt`. Earlier compiled dependencies were reused. landing check exits 0.

Stopped within item 1: a trace-preserving reification covering failure paths and a loop induction remain needed before NodeTagSeparated. Items 2 and 3 were not reached; transport C and the campaign figure remain open.

Status: target not yet established.
