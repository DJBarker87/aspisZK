# RR-KS round 31: loop-body runtime values, partial

Proved: the item-29 loop body's value is equal to an explicit body with its five digest calls replaced by the runtime oracle value, and a four-slice flattening and runtime-value lemma. Open: the successful sibling slice width, the call-site trace and NodeTagSeparated attachment, nodeC cut recovery, failure-or-collision transport, and campaign figure. These local source-helper results advance the D4 campaign theorem obligation; they are not a soundness theorem. The real program and any bit figure are out of scope.

The statements concern the pin of record: source 3f7ef8d44b9, on-chain emission caeba5ecb92, X20 packaging 14bd4af052e; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524.

`AspisRR.RoundKS31.parts_flatten` (lean/refine/AspisRRKS31Parts.lean:15):

```lean
theorem parts_flatten (left right : Slice U8) :
    flatten (parts left right) = [0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf
```

`AspisRR.RoundKS31.runtime_parts` (lean/refine/AspisRRKS31Parts.lean:19):

```lean
theorem runtime_parts (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : Slice U8) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into () (parts left right) old =
      .ok (bytesOf (H ([0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf)))
```

`AspisRR.RoundKS31.body_runtime` (lean/refine/AspisRRKS31Body.lean:134):

```lean
theorem body_runtime (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
  (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
  (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
  (nxt : Array (Array U8 32#usize) 22#usize) (at w i : Usize) (index : U32) :
  aspis_r1_cost_probe.multiproof.merged_level_loop.body
    SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt at w i index =
    bodyOracle H cur n slot tag sep idx nxt at w i index
```

The definition `bodyOracle` spells out the five branches with the oracle value at the flattened actual slice array. `body_runtime` is a value equality and does not assert an operational query log. Its tag and separator are arbitrary parameters; round 30 supplies the constants at dispatch. The width of a successful sibling range has not been proved. The sole hypothesis is `RuntimeSha256Value.digest H`, the existing value contract for ordered flattened slices; no adversary restriction is introduced. The external axioms are `solana_sha256_hasher.hashv` (RuntimeSha256Value) and `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels).

The focused compiles and axiom audits are in `RR-KS-ROUND31-RECEIPTS.json`; dependency objects were reused, and the item-29 X20 package was first on the search path. The requested terminal recovery and subsequent transport were not reached. The next step is to prove the successful checked sibling range has width 32, then attach the resulting nodeC inputs and a justified trace to the emitted loop. landing check exits 0.

Status: target not yet established.
