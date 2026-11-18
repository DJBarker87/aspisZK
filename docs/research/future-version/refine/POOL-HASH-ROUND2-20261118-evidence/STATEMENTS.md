# Full statements and source references

These are source-helper and emitted-function success/range theorems, not a
source-to-model refinement or a security theorem. The hash and commitment
results carry the brief label **conditional on an unadopted proposition**;
see the round record for the subsequent owner-decision update.

The namespace is `AspisRefine.PoolHash2`, except the contract module's
`AspisContracts.CoreSliceIteratorModel` declarations. Shared abbreviations:

```lean
Digest12 := Array aspis_core.field.M31 8#usize
Frontier12 := Array Digest12 20#usize
EmptyRoots12 := Array Digest12 21#usize
State := Array U32 16#usize
CanonicalWords11 xs := ∀ x ∈ xs.val, x.val < 2147483647
CanonicalNodes12 nodes := ∀ node ∈ nodes.val, CanonicalWords11 node
Canon x := x.val < 2147483647
```

The sixteen unchanged target propositions and their classifications remain
in `AspisDepositClosedGoals12.lean`. They are reproduced below as statements,
not as claims of proof. Open definitions and invariant definitions in the
linked source files retain their exact source meaning.

## PermutationGoal12

```lean
abbrev PermutationGoal12 : Prop := PermutationSuccessGoal11
```

## HashFieldsGoal12

```lean
def HashFieldsGoal12 : Prop :=
  AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 →
  ∀ (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31),
    domain.val < 2147483647 → input.val.length < 2147483647 →
    (∀ x ∈ input.val, x.val < 2147483647) →
    ∃ out : Digest12, aspis_statement.poseidon2.hash_fields domain input = .ok out ∧
      CanonicalWords11 out
```

## NoteCommitmentGoal12

```lean
def NoteCommitmentGoal12 : Prop :=
  AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 →
  ∀ (owner salt : Digest12) (amount asset : U32),
    CanonicalWords11 owner → CanonicalWords11 salt →
    amount.val < 2147483647 → asset.val < 2147483647 →
    ∃ out : Digest12,
      aspis_statement.pool_v1.format.pool_v1_note_commitment owner amount asset salt = .ok out ∧
      CanonicalWords11 out
```

## TreeParentGoal12

```lean
def TreeParentGoal12 : Prop :=
  ∀ left right : Digest12, CanonicalWords11 left → CanonicalWords11 right →
    ∃ out : Digest12, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out ∧
      CanonicalWords11 out
```

## SingleOutputGoal12

```lean
def SingleOutputGoal12 : Prop :=
  ∀ commitment : Digest12, CanonicalWords11 commitment →
    ∃ leaf : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1,
      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok leaf) ∧
      ∃ digest : Digest12,
        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest leaf = .ok (.Ok digest) ∧
        CanonicalWords11 digest
```

## DepositLaneGoal12

```lean
def DepositLaneGoal12 : Prop :=
  ∀ commitment : Digest12, CanonicalWords11 commitment → ∃ lane : U8,
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok lane) ∧
    lane.val < 8
```

## TreeAppendGoal12

```lean
def TreeAppendGoal12 : Prop :=
  ∀ (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    n.val < 2^20 → CanonicalWords11 leaf → CanonicalNodes12 frontier →
    CanonicalNodes12 empty → FrontierShape12 n frontier empty →
    ∃ (next : Tree12) (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      next.next_leaf_index.val = n.val + 1 ∧ append.leaf_index = n ∧
      append.root_sequence = next.next_leaf_index ∧ append.root = next.root ∧
      CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
      FrontierShape12 next.next_leaf_index next.frontier empty ∧
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ())
```

## LaneEncodingGoal12

```lean
def LaneEncodingGoal12 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master : Array U8 32#usize) (laneId bump : U8)
    (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → n.val < 2^20 →
    CanonicalWords11 leaf → CanonicalNodes12 frontier → CanonicalNodes12 empty →
    FrontierShape12 n frontier empty →
    ∃ (next : Tree12) (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
      (bytes : Array U8 768#usize),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        { bump := bump, master := master, lane_id := laneId, tree := next } empty = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice bytes) empty = .ok (.Ok { bump := bump, master := master, lane_id := laneId, tree := next })
```

## PrepareAppendGoal12

```lean
def PrepareAppendGoal12 : Prop :=
  ∀ (master : Array U8 32#usize) (laneId bump : U8)
    (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → n.val < 2^20 →
    CanonicalWords11 leaf → CanonicalNodes12 frontier →
    ∃ (empty : EmptyRoots12), empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
    (FrontierShape12 n frontier empty →
      ∃ (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
        (bytes : Array U8 768#usize),
        pair_forest.prepare_deposit_append_v1 { bump := bump, master := master, lane_id := laneId, tree := ⟨n,oldRoot,frontier⟩ } laneId leaf =
          .ok (.Ok (append,bytes)) ∧
        append.leaf_index = n ∧ append.root_sequence.val = n.val + 1 ∧
        CanonicalWords11 append.root)
```

## EmptyRootsGoal12

```lean
def EmptyRootsGoal12 : Prop :=
  ∃ empty : EmptyRoots12, empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ CanonicalNodes12 empty
```

## DigestEncodingGoal12

```lean
def DigestEncodingGoal12 : Prop :=
  ∀ digest : Digest12, CanonicalWords11 digest →
    ∃ bytes : Array U8 32#usize,
      aspis_statement.atomic_statement.encode_digest_canonical digest = .ok bytes
```

## RootAppendBytesGoal12

```lean
def RootAppendBytesGoal12 : Prop :=
  ∀ root : Digest12, CanonicalWords11 root →
    ∃ bytes : Array U8 32#usize,
      aspis_statement.atomic_statement.encode_digest_canonical root = .ok bytes ∧
      ∃ filled : Array U8 2#usize, core.num.U16.to_le_bytes (3#u16) = filled
```

## MasterCodecGoal12

```lean
def MasterCodecGoal12 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8),
    (∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) → asset.val < 2147483647 →
    ∃ bytes : Array U8 384#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        (MasterValue12 pool mint token deployment registry authority binding asset bump) = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
        (Array.to_slice bytes) = .ok (.Ok (MasterValue12 pool mint token deployment registry authority binding asset bump))
```

## EntryLaneCodecGoal12

```lean
def EntryLaneCodecGoal12 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master : Array U8 32#usize) (laneId bump : U8) (firstLeaf : Digest12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → CanonicalWords11 firstLeaf →
    ∃ (empty : EmptyRoots12) (tree : Tree12)
      (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1) (bytes : Array U8 768#usize),
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨0#u64,Array.repeat 8#usize (0#u32),Array.make 20#usize (empty.val.take 20)⟩ firstLeaf empty =
        .ok (.Ok (tree,append)) ∧
      tree.next_leaf_index = 1#u64 ∧ CanonicalWords11 tree.root ∧
      CanonicalNodes12 tree.frontier ∧ FrontierShape12 tree.next_leaf_index tree.frontier empty ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        { bump := bump, master := master, lane_id := laneId, tree := tree } empty = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice bytes) empty = .ok (.Ok { bump := bump, master := master, lane_id := laneId, tree := tree }) ∧
      ∃ (header : Array U8 88#usize) (tail : Array U8 672#usize),
        Array.to_slice bytes = AspisRefine.BorrowFix10.LaneCounter10 header tail
```

## RequestCodecGoal12

```lean
def RequestCodecGoal12 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (owner salt : Digest12) (amount : U32),
    CanonicalWords11 owner → CanonicalWords11 salt → 0 < amount.val → amount.val < 2147483647 →
    ∃ bytes request, RequestBytes12 owner salt amount = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = owner ∧ request.salt = salt ∧ request.amount = amount
```

## RootLocationGoal12

```lean
def RootLocationGoal12 : Prop :=
  ∀ sequence : U64, ∃ location,
    aspis_statement.pool_v1.root_history.root_history_location sequence = .ok location ∧
    location.page_number.val = sequence.val / 256 ∧ location.slot.val = sequence.val % 256
```

## AspisPoolHashAbsorb2.lean

SHA256 `3ce77432607ef15042266ebd3d9488ff0687d32fd3fd9c03001d3948195db997`; receipt `PHASH2-absorb-01`.

[absorb_loop](../../lean/refine/AspisPoolHashAbsorb2.lean:19)

```lean
theorem absorb_loop (iter : WordEnum2) (state : State) (hi : AbsorbInv2 (iter,state)) :
    aspis_statement.poseidon2.hash_fields_loop0_loop0 iter state ⦃ CanonicalWords11 ⦄
```

[absorb_slice](../../lean/refine/AspisPoolHashAbsorb2.lean:43)

```lean
theorem absorb_slice (chunk : Slice aspis_core.field.M31) (state : State)
    (hl : chunk.val.length ≤ 8) (hc : ∀ x ∈ chunk.val, Canon x)
    (hs : CanonicalWords11 state) :
    (do
      let i ← core.slice.Slice.iter chunk
      let e ← core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31) i
      aspis_statement.poseidon2.hash_fields_loop0_loop0 e state) ⦃ CanonicalWords11 ⦄
```

## AspisPoolHashAudit2.lean

SHA256 `d39e6af3aaa673414e26395b69571f0c86c2112ba908349a44a4e5ef71981653`; receipt `PHASH2-audit-02`.

[closed_targets2](../../lean/refine/AspisPoolHashAudit2.lean:24)

```lean
theorem closed_targets2 : TreeParentGoal12 ∧ EmptyRootsGoal12 ∧ SingleOutputGoal12 ∧
    DepositLaneGoal12 ∧ DigestEncodingGoal12 ∧ RootLocationGoal12 ∧ RootAppendBytesGoal12
```

[conditional_on_unadopted_targets2](../../lean/refine/AspisPoolHashAudit2.lean:30)

```lean
theorem conditional_on_unadopted_targets2 : HashFieldsGoal12 ∧ NoteCommitmentGoal12
```

## AspisPoolHashDepositLane2.lean

SHA256 `d0a42fcbce3c0b7b9ec0f3c708493a25aa5d40f5aa14070d7ab1f387a64488fe`; receipt `PHASH2-deposit-lane-02`.

[deposit_lane_success](../../lean/refine/AspisPoolHashDepositLane2.lean:11)

```lean
theorem deposit_lane_success : DepositLaneGoal12
```

## AspisPoolHashDigestEncoding2.lean

SHA256 `c42891c9c3b03cf7dd0117b28847391f74841d8a1e37337c5cd9b8dbc877a3eb`; receipt `PHASH2-digest-encoding-01`.

[digest_encoding_success](../../lean/refine/AspisPoolHashDigestEncoding2.lean:10)

```lean
theorem digest_encoding_success : DigestEncodingGoal12
```

## AspisPoolHashEmptyRoots2.lean

SHA256 `4d4e6512471afdbfae8f73a5c5ee9ccf4482cf39ebb51c2cc03a7f97657aeb5b`; receipt `PHASH2-empty-roots-03`.

[nodeListCanon_mem](../../lean/refine/AspisPoolHashEmptyRoots2.lean:16)

```lean
theorem nodeListCanon_mem {nodes : List Digest12} (h : NodeListCanon nodes) :
    ∀ node ∈ nodes, CanonicalWords11 node
```

[empty_data_canonical](../../lean/refine/AspisPoolHashEmptyRoots2.lean:26)

```lean
theorem empty_data_canonical : CanonicalNodes12 empty_roots.POOL_V1_EMPTY_ROOTS
```

[node_index](../../lean/refine/AspisPoolHashEmptyRoots2.lean:38)

```lean
theorem node_index {N : Usize} (nodes : Array Digest12 N) (i : Usize)
    (hc : CanonicalNodes12 nodes) (hi : i.val < N.val) :
    Array.index_usize nodes i ⦃ CanonicalWords11 ⦄
```

[empty_roots_spec](../../lean/refine/AspisPoolHashEmptyRoots2.lean:47)

```lean
theorem empty_roots_spec : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS ⦃ CanonicalNodes12 ⦄
```

[empty_roots_success](../../lean/refine/AspisPoolHashEmptyRoots2.lean:63)

```lean
theorem empty_roots_success : EmptyRootsGoal12
```

## AspisPoolHashEmptyShapeFinding2.lean

SHA256 `8247cdc58f64d20760ff005cbec7aa8fa55094298a2d5b99061b96b2e927956d`; receipt `PHASH2-empty-shape-finding-02`.

[one_canonical2](../../lean/refine/AspisPoolHashEmptyShapeFinding2.lean:14)

```lean
theorem one_canonical2 : CanonicalWords11 oneDigest2
```

[zero_ne_one2](../../lean/refine/AspisPoolHashEmptyShapeFinding2.lean:20)

```lean
theorem zero_ne_one2 : zeroDigest ≠ oneDigest2
```

[canonical_table_does_not_imply_first_step2](../../lean/refine/AspisPoolHashEmptyShapeFinding2.lean:29)

```lean
theorem canonical_table_does_not_imply_first_step2 :
    ∃ (empty : EmptyRoots12) (parent : Digest12),
      CanonicalNodes12 empty ∧
      empty.val[0]? = some zeroDigest ∧
      aspis_statement.pool_v1.format.pool_v1_tree_parent zeroDigest zeroDigest = .ok parent ∧
      empty.val[1]? ≠ some parent
```

## AspisPoolHashFields2.lean

SHA256 `be2be47c73b945fc40fa333bc4ffa52598c0bf2512d427991df90bf251d94bc0`; receipt `PHASH2-fields-03`.

[canon_set](../../lean/refine/AspisPoolHashFields2.lean:12)

```lean
theorem canon_set {N : Usize} (xs : Array U32 N) (i : Usize) (x : U32)
    (hc : CanonicalWords11 xs) (hx : Canon x) : CanonicalWords11 (xs.set i x)
```

[hash_fields_spec](../../lean/refine/AspisPoolHashFields2.lean:20)

```lean
theorem hash_fields_spec (row : poolChunks8_2)
    (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31)
    (hd : Canon domain) (hl : input.val.length < 2147483647)
    (hc : ∀ x ∈ input.val, Canon x) :
    aspis_statement.poseidon2.hash_fields domain input ⦃ CanonicalWords11 ⦄
```

[hash_fields_success_weaker](../../lean/refine/AspisPoolHashFields2.lean:66)

```lean
theorem hash_fields_success_weaker (row : poolChunks8_2) :
    ∀ (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31),
      domain.val < 2147483647 → input.val.length < 2147483647 →
      (∀ x ∈ input.val, x.val < 2147483647) →
      ∃ out : Digest12, aspis_statement.poseidon2.hash_fields domain input = .ok out ∧
        CanonicalWords11 out
```

[hash_fields_success](../../lean/refine/AspisPoolHashFields2.lean:76)

```lean
theorem hash_fields_success : HashFieldsGoal12
```

## AspisPoolHashNote2.lean

SHA256 `b6b24135c8f7bca19b2d1f790f839d5c2ffd028c903aea56620b3c3c7233acbe`; receipt `PHASH2-note-03`.

[append_digest_spec](../../lean/refine/AspisPoolHashNote2.lean:12)

```lean
theorem append_digest_spec (output : alloc.vec.Vec aspis_core.field.M31)
    (digest : Digest12) (hl : output.val.length ≤ 10) :
    aspis_statement.spend.append_digest output digest
      ⦃ fun out => out.val = output.val ++ digest.val ⦄
```

[note_commitment_success_weaker](../../lean/refine/AspisPoolHashNote2.lean:30)

```lean
theorem note_commitment_success_weaker (row : poolChunks8_2) :
    ∀ (owner salt : Digest12) (amount asset : U32),
      CanonicalWords11 owner → CanonicalWords11 salt →
      amount.val < 2147483647 → asset.val < 2147483647 →
      ∃ out : Digest12,
        aspis_statement.pool_v1.format.pool_v1_note_commitment owner amount asset salt = .ok out ∧
        CanonicalWords11 out
```

[note_commitment_success](../../lean/refine/AspisPoolHashNote2.lean:60)

```lean
theorem note_commitment_success : NoteCommitmentGoal12
```

## AspisPoolHashRequestDecode2.lean

SHA256 `38971eed5a7093b2a640060faee6d2327921be6d7ced6a3007cc146a09e1a16e`; receipt `PHASH2-request-decode-04`.

[value_limit2](../../lean/refine/AspisPoolHashRequestDecode2.lean:12)

```lean
theorem value_limit2 : aspis_statement.spend.VALUE_LIMIT = .ok (1073741824#u32)
```

[checked_add_small2](../../lean/refine/AspisPoolHashRequestDecode2.lean:20)

```lean
theorem checked_add_small2 (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.checked_add a b = some c
```

[instruction_max2](../../lean/refine/AspisPoolHashRequestDecode2.lean:26)

```lean
theorem instruction_max2 : deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES = .ok (592#usize)
```

[payment_check2](../../lean/refine/AspisPoolHashRequestDecode2.lean:33)

```lean
theorem payment_check2 (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical digest = .ok true
```

[decode_encoded2](../../lean/refine/AspisPoolHashRequestDecode2.lean:41)

```lean
theorem decode_encoded2 (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.atomic_statement.decode_digest_canonical (digestEncoderBytes digest) = .ok (.Ok digest)
```

[shared_array_slice2](../../lean/refine/AspisPoolHashRequestDecode2.lean:45)

```lean
theorem shared_array_slice2 {N : Usize} (a : Array U8 N) :
    core.array.TryFromSharedArraySlice.try_from N (Array.to_slice a) = .ok (.Ok a)
```

[request_decode_cases2](../../lean/refine/AspisPoolHashRequestDecode2.lean:53)

```lean
theorem request_decode_cases2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt) :
    pair_forest.decode_pair_forest_deposit_instruction_v1
      (requestWire2 (digestEncoderBytes owner) (digestEncoderBytes salt) amount) =
      if amount = 0#u32 ∨ amount.val ≥ 1073741824 then
        .ok (.Err deposit_transport.DepositInstructionFormatErrorV1.InvalidAmount)
      else .ok (.Ok (requestValue2 owner salt amount))
```

## AspisPoolHashRequestFinding2.lean

SHA256 `b548232907209e9996a54cb6574a9686c1694e1e12be608e8b537b363d4960cc`; receipt `PHASH2-request-finding-02`.

[request_corrected_success2](../../lean/refine/AspisPoolHashRequestFinding2.lean:11)

```lean
theorem request_corrected_success2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt)
    (positive : 0 < amount.val) (small : amount.val < 1073741824) :
    ∃ bytes request, RequestBytes12 owner salt amount = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = owner ∧ request.salt = salt ∧ request.amount = amount
```

[request_exact_amount_domain2](../../lean/refine/AspisPoolHashRequestFinding2.lean:24)

```lean
theorem request_exact_amount_domain2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt) :
    (∃ request, pair_forest.decode_pair_forest_deposit_instruction_v1
        (requestWire2 (digestEncoderBytes owner) (digestEncoderBytes salt) amount) = .ok (.Ok request)) ↔
      0 < amount.val ∧ amount.val < 1073741824
```

[request_counterexample2](../../lean/refine/AspisPoolHashRequestFinding2.lean:41)

```lean
theorem request_counterexample2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ∃ bytes, RequestBytes12 zeroDigest zeroDigest (1073741824#u32) = .ok bytes ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes =
        .ok (.Err deposit_transport.DepositInstructionFormatErrorV1.InvalidAmount)
```

[request_goal_false2](../../lean/refine/AspisPoolHashRequestFinding2.lean:50)

```lean
theorem request_goal_false2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RequestCodecGoal12
```

## AspisPoolHashRequestWire2.lean

SHA256 `80a03bc7a561a426cef06399101836cce4a460aacb9b6c756c3a8d216282b78a`; receipt `PHASH2-request-wire-01`.

[request_wire_length2](../../lean/refine/AspisPoolHashRequestWire2.lean:16)

```lean
theorem request_wire_length2 (owner salt : Array U8 32#usize) (amount : U32) :
    (requestWire2 owner salt amount).val.length = 80
```

[request_bytes_returns2](../../lean/refine/AspisPoolHashRequestWire2.lean:19)

```lean
theorem request_bytes_returns2 (owner salt : Digest12) (amount : U32) :
    RequestBytes12 owner salt amount = .ok (requestWire2
      (AspisRefine.Pool.digestEncoderBytes owner) (AspisRefine.Pool.digestEncoderBytes salt) amount)
```

[request_wire_parts2](../../lean/refine/AspisPoolHashRequestWire2.lean:38)

```lean
theorem request_wire_parts2 (owner salt : Array U8 32#usize) (amount : U32) :
    rangeSlice2 (requestWire2 owner salt amount) 8#usize 40#usize = .ok (Array.to_slice owner) ∧
    rangeSlice2 (requestWire2 owner salt amount) 48#usize 80#usize = .ok (Array.to_slice salt) ∧
    rangeSlice2 (requestWire2 owner salt amount) 40#usize 44#usize =
      .ok (Array.to_slice (core.num.U32.to_le_bytes amount)) ∧
    rangeSlice2 (requestWire2 owner salt amount) 44#usize 48#usize =
      .ok (Array.to_slice (Array.repeat 4#usize (0#u8))) ∧
    rangeSlice2 (requestWire2 owner salt amount) 6#usize 8#usize =
      .ok (Array.to_slice (Array.repeat 2#usize (0#u8))) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (requestWire2 owner salt amount) {«end»
```

## AspisPoolHashRootAppendBytes2.lean

SHA256 `e5ed90ade9f77c9fb6c946c749fe3426e143d5414762f162d56d0d8cb2ee468e`; receipt `PHASH2-root-append-bytes-01`.

[root_append_bytes_success](../../lean/refine/AspisPoolHashRootAppendBytes2.lean:9)

```lean
theorem root_append_bytes_success : RootAppendBytesGoal12
```

## AspisPoolHashRootLocation2.lean

SHA256 `7a199b692fb435f187cb04242b0a532f57739c62c12570d969c84ecf6ff839da`; receipt `PHASH2-root-location-04`.

[root_capacity](../../lean/refine/AspisPoolHashRootLocation2.lean:10)

```lean
theorem root_capacity : POOL_V1_ROOT_HISTORY_CAPACITY = .ok (256#usize)
```

[root_location_success](../../lean/refine/AspisPoolHashRootLocation2.lean:20)

```lean
theorem root_location_success : RootLocationGoal12
```

## AspisPoolHashSingleOutput2.lean

SHA256 `2dce1e5e4d4153853b542a194b63e87525732254d2d3e27506a1fdce797f1fec`; receipt `PHASH2-single-output-11`.

[canonical_loop](../../lean/refine/AspisPoolHashSingleOutput2.lean:10)

```lean
theorem canonical_loop (digest : Digest12) (hc : CanonicalWords11 digest) (i : Usize)
    (hi : i.val ≤ 8) : digest_is_canonical_loop digest i ⦃ fun b => b = true ⦄
```

[canonical_check](../../lean/refine/AspisPoolHashSingleOutput2.lean:27)

```lean
theorem canonical_check (digest : Digest12) (hc : CanonicalWords11 digest) :
    digest_is_canonical digest = .ok true
```

[profile_canonical_check](../../lean/refine/AspisPoolHashSingleOutput2.lean:32)

```lean
theorem profile_canonical_check (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical digest = .ok true
```

[zero_canonical](../../lean/refine/AspisPoolHashSingleOutput2.lean:43)

```lean
theorem zero_canonical : CanonicalWords11 zeroDigest
```

[single_validate](../../lean/refine/AspisPoolHashSingleOutput2.lean:54)

```lean
theorem single_validate (commitment : Digest12) (hc : CanonicalWords11 commitment) :
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate
      (singleLeaf commitment) = .ok (.Ok ())
```

[single_output_success](../../lean/refine/AspisPoolHashSingleOutput2.lean:72)

```lean
theorem single_output_success : SingleOutputGoal12
```

## AspisPoolHashSponge2.lean

SHA256 `1155a6955a5c56c00405a1de46497779985857274ebc940f4840db65dda14bb4`; receipt `PHASH2-sponge-03`.

[sponge_loop](../../lean/refine/AspisPoolHashSponge2.lean:17)

```lean
theorem sponge_loop (view : FieldView2) (projection : FieldProjection2 view)
    (totality : FieldTotal8_2 view)
    (iter : core.slice.iter.Chunks aspis_core.field.M31) (state : State)
    (hi : SpongeInv2 view (iter,state)) :
    aspis_statement.poseidon2.hash_fields_loop0 iter state ⦃ CanonicalWords11 ⦄
```

## AspisPoolHashTreeLoops2.lean

SHA256 `4d8b54c20cbcf247c4cc84d527f78b3d3cc6a80f2d444cc5fa513ff76abf07ba`; receipt `PHASH2-tree-loops-02`.

[parent_step](../../lean/refine/AspisPoolHashTreeLoops2.lean:12)

```lean
theorem parent_step (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right ⦃ CanonicalWords11 ⦄
```

[nodes_update](../../lean/refine/AspisPoolHashTreeLoops2.lean:19)

```lean
theorem nodes_update {N : Usize} (nodes : Array Digest12 N) (i : Usize) (node : Digest12)
    (hc : CanonicalNodes12 nodes) (hi : i.val < N.val) (hn : CanonicalWords11 node) :
    Array.update nodes i node ⦃ CanonicalNodes12 ⦄
```

[carry_loop](../../lean/refine/AspisPoolHashTreeLoops2.lean:34)

```lean
theorem carry_loop (n : U64) (empty : EmptyRoots12) (frontier : Frontier12)
    (carry : Digest12) (level : Usize) (he : CanonicalNodes12 empty)
    (hf : CanonicalNodes12 frontier) (hc : CanonicalWords11 carry) (hl : level.val ≤ 20) :
    append_one_core_v1_loop n empty frontier carry level ⦃ CarryInv ⦄
```

[reconstruct_loop](../../lean/refine/AspisPoolHashTreeLoops2.lean:59)

```lean
theorem reconstruct_loop (iter : core.ops.range.Range Usize) (n : U64)
    (frontier : Frontier12) (empty : EmptyRoots12) (node : Digest12)
    (he : iter.end = 20#usize) (hi : iter.start.val ≤ 20)
    (hf : CanonicalNodes12 frontier) (hc : CanonicalNodes12 empty)
    (hn : CanonicalWords11 node) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop iter n frontier empty node
      ⦃ CanonicalWords11 ⦄
```

## AspisPoolHashTreeParent2.lean

SHA256 `6389d13946f7cb36a3d9dd6175ec08a88bb7e19df42f005d72fe421c3b80b418`; receipt `PHASH2-tree-parent-09`.

[canon_setSlice](../../lean/refine/AspisPoolHashTreeParent2.lean:10)

```lean
theorem canon_setSlice (xs ys : List U32) (i : Nat)
    (hx : ∀ x ∈ xs, Canon x) (hy : ∀ y ∈ ys, Canon y) :
    ∀ x ∈ xs.setSlice! i ys, Canon x
```

[small_sub](../../lean/refine/AspisPoolHashTreeParent2.lean:20)

```lean
theorem small_sub (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val
```

[permutation_step](../../lean/refine/AspisPoolHashTreeParent2.lean:28)

```lean
theorem permutation_step (s : State) (hc : CanonicalWords11 s) :
    aspis_statement.poseidon2.permute_optimized_untraced s ⦃ CanonicalWords11 ⦄
```

[compress_spec](../../lean/refine/AspisPoolHashTreeParent2.lean:32)

```lean
theorem compress_spec (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.poseidon2.merkle_node_compress_v3 left right ⦃ CanonicalWords11 ⦄
```

[tree_parent_success](../../lean/refine/AspisPoolHashTreeParent2.lean:63)

```lean
theorem tree_parent_success : TreeParentGoal12
```

## CoreSliceIteratorModel_poolChunks8_2.lean

SHA256 `386553bc91cb10ff97e71e3456f7643582076cdba2066c813cd73082d38d0232`; receipt `PHASH2-iterator-04`.

[_root_.AspisContracts.CoreSliceIteratorModel.full_implies_eight2](../../lean/refine/contracts/CoreSliceIteratorModel_poolChunks8_2.lean:40)

```lean
theorem _root_.AspisContracts.CoreSliceIteratorModel.full_implies_eight2 (h : poolChunksM31_12) : poolChunks8_2
```

## Auxiliary definitions

The exact `FieldProjection2`, `FieldTotal8_2`, and `poolChunks8_2` definitions:

```lean

def _root_.AspisContracts.CoreSliceIteratorModel.FieldProjection2 (view : FieldView2) : Prop :=
  (∀ bytes size iter, 0 < size.val →
    core.slice.Slice.chunks bytes size = .ok iter → view iter = (bytes.val,size.val)) ∧
  (∀ iter answer next, 0 < (view iter).2 →
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) →
    (view next).1 = (view iter).1.drop (view iter).2 ∧
    (view next).2 = (view iter).2 ∧
    match answer with
    | none => (view iter).1 = []
    | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

/-- Only RATE=8 and canonical field slices below the hash's length bound.
Next totality is restricted by the same view conditions; it is not asserted
on arbitrary positive-size iterators. -/
def _root_.AspisContracts.CoreSliceIteratorModel.FieldTotal8_2 (view : FieldView2) : Prop :=
  (∀ bytes : Slice aspis_core.field.M31,
    bytes.val ≠ [] → bytes.val.length < 2147483647 →
    (∀ x ∈ bytes.val, x.val < 2147483647) →
    ∃ iter, core.slice.Slice.chunks bytes (8#usize) = .ok iter) ∧
  (∀ iter, (view iter).2 = 8 → (view iter).1.length < 2147483647 →
    (∀ x ∈ (view iter).1, x.val < 2147483647) →
    ∃ answer next,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next))

/-- A weaker unadopted proposition sufficient for hash success. -/
def _root_.AspisContracts.CoreSliceIteratorModel.poolChunks8_2 : Prop := ∃ view, FieldProjection2 view ∧ FieldTotal8_2 view


```
