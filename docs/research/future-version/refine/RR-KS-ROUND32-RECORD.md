# RR-KS round 32: sibling width and node-call helpers, partial

Proved: a successful emitted sibling range has width 32; the individual four-part digest call has a one-read reification with the same value under the runtime value contract; the resulting four-part input is rejected by the decoder when its left slice has width 32. Open: composition of these facts with all five loop-body branches and the loop's operational trace, NodeTagSeparated for the deployed verifier's node inputs, nodeC cut recovery, word alignment, failure-or-collision transport, and the campaign figure. These local source-helper results advance the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The results use the item-29 on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e, for source 3f7ef8d44b9, with devnet run 7b passed. The call-graph check c00a8de6d66 is lexical rather than a Lean proof. The measured public lengths are 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS32.sibling_width` (lean/refine/AspisRRKS32Width.lean:8):

```lean
theorem sibling_width (slot : Slice U8) (at : Usize) (sibling : Slice U8)
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := at, «end» := Usize.wrapping_add at 32#usize} = .ok (some sibling)) :
    sibling.val.length = 32
```

The hypothesis is the successful range operation at each sibling site. It is an execution condition, not a restriction on the adversary. The proof covers both supported platform widths and rules out wrapping on a successful range.

`AspisRR.RoundKS32.node_call` (lean/refine/AspisRRKS32Node.lean:15):

```lean
theorem node_call (H : Oracle) (left right : Slice U8) (old : DigestBytes)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into () (parts left right) old =
      (nodeCall left right).run (dig H) ∧
    DigCode.trace H (nodeCall left right) =
      [[0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf]
```

The runtime hypothesis is the existing RuntimeSha256Value value contract for the ordered flattened slices. `nodeCall` is a one-call reification, and the equality links its value to the emitted digest invocation. Value equality alone does not prove the emitted loop's operational trace; a bind-by-bind loop-body reification is still required. External axioms: `solana_sha256_hasher.hashv` (RuntimeSha256Value); `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels).

`AspisRR.RoundKS32.parts_separated` (lean/refine/AspisRRKS32Separation.lean:12):

```lean
theorem parts_separated (left right : Slice U8) (width : left.val.length = 32)
    (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (flatten (parts left right)) T = none
```

The width premise is a structural condition on the node input. Round 31 identifies the branch expressions; the composition showing that this condition holds at all five emitted call sites remains open. No proposition constrains the adversary's submissions or queries.

The focused compiles, ordered search path, and axiom audits are in `RR-KS-ROUND32-RECEIPTS.json` and `RR-KS-ROUND32-LEAN-PATH.txt`; prior dependency objects were reused. The next deliverable is a bind-by-bind reification of the five emitted branches, combining the checked sibling width with the array widths and dispatch constants, followed by terminal recovery. landing check exits 0.

Status: target not yet established.
