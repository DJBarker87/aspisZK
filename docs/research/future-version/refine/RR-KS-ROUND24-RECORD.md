# RR-KS round 24: runtime digest helper

Proved a value-level helper for `SolanaDigest` on the item-29 nodeC layout under the existing runtime value contract. The on-chain merged-level call sites, the clean-check transport, failure-or-collision transport and campaign figure remain open. This local helper advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS24.parts_frame` (lean/refine/AspisRRKS24Digest.lean:16):

```lean
theorem parts_frame (left right : State) :
    flatten (parts (bytesOf left) (bytesOf right)) = nodeC 0xFF left right
```

`AspisRR.RoundKS24.solana_nodeC` (lean/refine/AspisRRKS24Digest.lean:24):

```lean
theorem solana_nodeC (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeC 0xFF left right)))
```

These local source-helper results describe a four-slice input and the unchanged X20 `SolanaDigest` value. The sole hypothesis is the named `RuntimeSha256Value.digest` contract for the composition of `solana_sha256_hasher.hashv` and `solana_hash.Hash.to_bytes`, with the ordered flattened slices as input. The external constants in the axioms audit are `solana_sha256_hasher.hashv` (RuntimeSha256Value), `solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels). This value contract does not itself prove an execution trace or attach the input to any merged-level call site. The theorem does not constrain adversarial submissions or queries.

The item-29 on-chain extraction caeba5ecb92 reports the changed merged-level declarations, and the four-part input matches its stated layout. It is not a pin of record. The focused X20 compile imports the earlier verifier object, not that extraction's object; therefore this round does not prove the changed call sites or `NodeTagSeparated` for them. Binding that extraction into the prescribed X20 environment and proving all branches is the next step. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope.

The focused compile and axioms are in RR-KS-ROUND24-RECEIPTS.json; its path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
