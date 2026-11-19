# Round 3 axioms audit

The source digests and successful attempts below select the final matching source versions. The compile ledger contains every printed theorem dependency list.

## `AspisPoolHashChainCertified3.lean`

Source SHA256: `b068cf712dca7125cfdd88d13d262d8b24304a98cffe3a851fa7410ab0a9c346`. Attempt: `PHASH3-chain-certified-02`.

```text
'AspisRefine.PoolHash3.checked_chain_cells3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.checked_chain_nat3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.checked_mixed_cell3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.checked_root_different3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.fixed_table_constructed3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.fixed_pair_empty_chain3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashTreeAppend3.lean`

Source SHA256: `83c5275521bdff4691c8d1f82895b7e29dd5f8c86d549b33a9942d16654afdce`. Attempt: `PHASH3-tree-append-01`.

```text
'AspisRefine.PoolHash3.unrestricted_tree_append_false3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashPrepare3.lean`

Source SHA256: `6dbbd410e1199f94557444dc069394e3db2552058640a2c8ea0cfcefd6089b4e`. Attempt: `PHASH3-prepare-append-01`.

```text
'AspisRefine.PoolHash3.prepare_append3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashLane3.lean`

Source SHA256: `44e234606592b749b3118ea1a342a435dbab2cc569461c0226c7b6f6d5fab60e`. Attempt: `PHASH3-lane-final-01`.

```text
'AspisRefine.PoolHash3.unrestricted_lane_encoding_false3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
```

## `AspisPoolHashEntry3.lean`

Source SHA256: `94e58acab96e4f1b48398a64a422a159d4313080366f3a66a85a2573362e47bd`. Attempt: `PHASH3-entry-02`.

```text
'AspisRefine.PoolHash3.first_frontier_shape3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.entry_lane_codec3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
```

## `AspisPoolHashMasterDecode3.lean`

Source SHA256: `fab98160451029e6f8167ae9b0ea1c3db456b3b80dbf3cdefa67ad1488dda833`. Attempt: `PHASH3-master-decode-03`.

```text
'AspisRefine.PoolHash3.master_parts3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.master_decode3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.master_codec3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
```

## `AspisPoolHashPageDecode3.lean`

Source SHA256: `3ea81516b46c42bb4b94a50654104f6b7dd6a072668cec852bdfa998563de76d`. Attempt: `PHASH3-page-decode-03`.

```text
'AspisRefine.PoolHash3.page_size3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.compare_self3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.u16_bytes_roundtrip3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.page_header3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.new_from_array,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.PoolHash3.page_read3' depends on axioms: [propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey]
'AspisRefine.PoolHash3.page_image_decodes3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.new_from_array,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
```

## `AspisPoolHashRequest14.lean`

Source SHA256: `d8e1bf67b13209a7ff8059c2ceb8de185ebd7fdb7829faad2f076ea40ea1c44a`. Attempt: `PHASH3-request-14-01`.

```text
'AspisRefine.PoolHash3.RequestCodecGoal14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.request_codec14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
```

## `AspisPoolHashAppendCoherent3.lean`

Source SHA256: `5544e61f885ed561f3392e371b5044a17a76a3a3fba81b11e101e6e2216e45ed`. Attempt: `PHASH3-append-coherent-03`.

```text
'AspisRefine.PoolHash3.TreeAppendCoherentGoal3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.validate_full3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.append_coherent3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashCoherentConsumers3.lean`

Source SHA256: `6af86f88fb729b750cbd25ecfca713bc348102f73cfc1baeaef55e3fc7f33636`. Attempt: `PHASH3-coherent-consumers-01`.

```text
'AspisRefine.PoolHash3.LaneEncodingCoherentGoal3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.PairEmptyChainGoal3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.lane_encoding_coherent3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.prepare_append_of_coherent_table3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashAppendShape3.lean`

Source SHA256: `c1e1875358bcc0dcaf0ce683398d0f648b15b50e22e8dbb7dc617b8bbe2bf02e`. Attempt: `PHASH3-append-shape-01`.

```text
'AspisRefine.PoolHash3.TreeAppendShapeGoal3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.append_shape3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashAppendDomain3.lean`

Source SHA256: `65a489f77410733e5ac63004357f585c7a8be10ac8ca14bf7396c81283a40dbf`. Attempt: `PHASH3-append-domain-01`.

```text
'AspisRefine.PoolHash3.validate_other_root3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.append_validation_cases3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AspisPoolHashClosed3.lean`

Source SHA256: `308b241abb829c8f3413d7b02f070fb8bf52f4b874503336ff66b4a14dac34d6`. Attempt: `PHASH3-closed-audit-01`.

```text
'AspisRefine.PoolHash3.append_shape3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.append_validation_cases3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash3.remaining_positive_targets3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.PoolHash3.corrected_append_targets3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.original_append_findings3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash3.adopted_hash_targets3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```
