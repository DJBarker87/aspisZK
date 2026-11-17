# Round 18 declaration inventory

Full source statements and line locations follow. The final index selects only current-source, clean X20 compiles. The final audit also prints the elaborated statements and axioms.

Registry identity theorems and the request/result agreement targets are source refinement claims. The other declarations are local source/helper theorems used in their proofs. None is a payment probability theorem or a deployment-image identification. Each successful-native-call premise is the specified source execution domain, not an assumed codec identity. Bounds in arithmetic/frame/loop helpers are local guards established at the fixed bounded caller. Generic congruence premises are discharged at their uses.

### AspisRefine.Payment.Codecs.pool_afterstate_bytes

docs/research/future-version/lean/refine/AspisPaymentAfterstateInverse.lean:12

Source header/frame helper or the complete 688-byte afterstate inverse as displayed; does not by itself assert the outer result or payment theorem.

```lean
theorem pool_afterstate_bytes : POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize
```

### AspisRefine.Payment.Codecs.afterstate_wire_slice

docs/research/future-version/lean/refine/AspisPaymentAfterstateInverse.lean:16

Source header/frame helper or the complete 688-byte afterstate inverse as displayed; does not by itself assert the outer result or payment theorem.

```lean
theorem afterstate_wire_slice
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 48) :
    (afterstateWire a).val.slice lo hi = (afterstateHeader a).val.slice lo hi
```

### AspisRefine.Payment.Codecs.afterstate_wire_byte

docs/research/future-version/lean/refine/AspisPaymentAfterstateInverse.lean:23

Source header/frame helper or the complete 688-byte afterstate inverse as displayed; does not by itself assert the outer result or payment theorem.

```lean
theorem afterstate_wire_byte
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (k : Nat) (hk : k < 48) :
    (afterstateWire a).val[k]! = (afterstateHeader a).val[k]!
```

### AspisRefine.Payment.Codecs.afterstate_decode_wire

docs/research/future-version/lean/refine/AspisPaymentAfterstateInverse.lean:34

Source header/frame helper or the complete 688-byte afterstate inverse as displayed; does not by itself assert the outer result or payment theorem.

```lean
theorem afterstate_decode_wire
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    decode_pool_v1_pair_verified_afterstate_v1 (Array.to_slice (afterstateWire a)) =
      .ok (.Ok (poolPoolV1PairVerifiedAfterstateV1 a))
```

### AspisRefine.Payment.Codecs.tree_digest_agreement

docs/research/future-version/lean/refine/AspisPaymentAfterstateValidation.lean:10

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem tree_digest_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a
```

### AspisRefine.Payment.Codecs.pair_capacity_agreement

docs/research/future-version/lean/refine/AspisPaymentAfterstateValidation.lean:25

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem pair_capacity_agreement :
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
```

### AspisRefine.Payment.Codecs.pool_frontier_validation_complete

docs/research/future-version/lean/refine/AspisPaymentAfterstateValidation.lean:35

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem pool_frontier_validation_complete (a : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (frontierAt a j) = .ok true) (i : Usize) (hi : i.val ≤ 20) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.afterstate_validation_transport

docs/research/future-version/lean/refine/AspisPaymentAfterstateValidation.lean:68

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_validation_transport
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.afterstate_encode_validated

docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean:34

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_encode_validated (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.afterstate_encode_wire

docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean:49

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_encode_wire (a : PoolV1PairVerifiedAfterstateV1)
    (hv : validate_verified_afterstate a = .ok (.Ok ())) :
    encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok (afterstateWire a))
```

### AspisRefine.Payment.Codecs.mapOuter_bind

docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:14

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem mapOuter_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapOuter f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun x => mapOuter f (k x))
```

### AspisRefine.Payment.Codecs.bind_mapOuter

docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:18

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem bind_mapOuter {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    Aeneas.Std.bind (mapOuter f r) k = Aeneas.Std.bind r (fun x => k (f x))
```

### AspisRefine.Payment.Codecs.mapOuter_ok

docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:22

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem mapOuter_ok {α β : Type} (f : α → β) (x : α) :
    mapOuter f (.ok x) = .ok (f x)
```

### AspisRefine.Payment.Codecs.mapDecoded_outer

docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:30

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem mapDecoded_outer {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (r : Result (core.result.Result α ε)) : mapDecoded f g r = mapOuter (mapInner f g) r
```

### AspisRefine.Payment.Codecs.bind_same

docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:37

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem bind_same {α β : Type} (r : Result α) (k l : α → Result β)
    (h : ∀ x, k x = l x) : Aeneas.Std.bind r k = Aeneas.Std.bind r l
```

### AspisRefine.Payment.Codecs.transfer_discriminant_agreement

docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:11

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem transfer_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer
```

### AspisRefine.Payment.Codecs.withdrawal_discriminant_agreement

docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:15

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem withdrawal_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal
```

### AspisRefine.Payment.Codecs.payment_header_agreement

docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:22

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem payment_header_agreement (a : Array U8 216#usize) (magic : Array U8 4#usize)
    (kind : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic (poolPoolV1TransitionKind kind) =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic kind)
```

### AspisRefine.Payment.Codecs.common_read_agreement

docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:68

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem common_read_agreement (a : Array U8 216#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common a =
      mapDecoded poolCommon poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_common a)
```

### AspisRefine.Payment.Codecs.field_byte_read_agreement

docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:8

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem field_byte_read_agreement (a : Array U8 4#usize) :
    AspisX2.aspis_core.field.M31.from_le_bytes a = AspisX1.aspis_core.field.M31.from_le_bytes a
```

### AspisRefine.Payment.Codecs.itree_to_std

docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:21

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem itree_to_std {α β : Type} (r : Result α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind r k = Aeneas.Std.bind r k := rfl

#print axioms itree_to_std

/-- Normalization for ITree binds exposed by control-flow case splitting. -/
theorem itree_bind_ok {α β : Type} (x : α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind (.ok x : Result α) k = k x
```

### AspisRefine.Payment.Codecs.itree_bind_ok

docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:27

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem itree_bind_ok {α β : Type} (x : α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind (.ok x : Result α) k = k x
```

### AspisRefine.Payment.Codecs.mapOuter_itree_bind

docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:31

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem mapOuter_itree_bind {α β γ : Type} (f : β → γ) (r : Result α)
    (k : α → Result β) :
    mapOuter f (Aeneas.Data.Coinductive.ITree.bind r k) =
      Aeneas.Data.Coinductive.ITree.bind r (fun x => mapOuter f (k x))
```

### AspisRefine.Payment.Codecs.digest_read_agreement

docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:121

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem digest_read_agreement (a : Array U8 32#usize) :
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a =
      mapDecoded id (fun _ => AspisX2.aspis_statement.atomic_statement.AtomicStatementError.NonCanonicalDigest)
        (AspisX1.aspis_statement.atomic_statement.decode_digest_canonical a)
```

### AspisRefine.Payment.Codecs.verifier_digest_image

docs/research/future-version/lean/refine/AspisPaymentDigestImage.lean:9

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem verifier_digest_image (a : Array U32 8#usize) :
    AspisX1.aspis_statement.atomic_statement.encode_digest_canonical a =
      .ok (AspisRefine.Pool.digestEncoderBytes a)
```

### AspisRefine.Payment.Codecs.frontier_validation_next

docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean:12

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_validation_next (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (h : validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true ∧
    validate_verified_afterstate_loop a (Usize.wrapping_add i 1#usize) = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.frontier_validation_all

docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean:44

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_validation_all (a : Array (Array U32 8#usize) 20#usize)
    (h : validate_verified_afterstate_loop a 0#usize = .ok (.Ok ())) :
    ∀ i : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true
```

### AspisRefine.Payment.Codecs.afterstate_validation_digests

docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean:93

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_validation_digests (a : PoolV1PairVerifiedAfterstateV1)
    (h : validate_verified_afterstate a = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a.next_root = .ok true ∧
    ∀ i : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.next_frontier.val[i.val]'(by have := a.next_frontier.property; scalar_tac)) = .ok true
```

### AspisRefine.Payment.Codecs.frontier_block_read

docs/research/future-version/lean/refine/AspisPaymentFrontierDecodeStep.lean:13

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_block_read (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (frontierImage a bytes))
      {start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
       «end» := Usize.wrapping_add
         (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize} =
      .ok (Array.to_slice (digestEncoderBytes (frontierAt a ⟨i.val,hi⟩)))
```

### AspisRefine.Payment.Codecs.afterstate_exact32

docs/research/future-version/lean/refine/AspisPaymentFrontierDecodeStep.lean:39

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_exact32 (b : Array U8 32#usize) :
    exact 32#usize (Array.to_slice b) = .ok (.Ok b)
```

### AspisRefine.Payment.Codecs.frontier_decode_step

docs/research/future-version/lean/refine/AspisPaymentFrontierDecodeStep.lean:46

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_decode_step (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (state : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (hc : aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a ⟨i.val,hi⟩) = .ok true) :
    decode_afterstate_frontier_v1_loop.body (Array.to_slice (frontierImage a bytes)) state i =
      .ok (.cont (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hi⟩),Usize.wrapping_add i 1#usize))
```

### AspisRefine.Payment.Codecs.frontier_encode_image

docs/research/future-version/lean/refine/AspisPaymentFrontierImage.lean:36

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_encode_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    encode_pool_v1_pair_verified_afterstate_v1_loop (frontierIter a 0#usize) bytes =
      .ok (frontierImage a bytes)
```

### AspisRefine.Payment.Codecs.frontier_decode_suffix

docs/research/future-version/lean/refine/AspisPaymentFrontierInverse.lean:10

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_decode_suffix (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize)
    (hc : ∀ j : Fin 20, aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a j) = .ok true)
    (state : Array (Array U32 8#usize) 20#usize) (i : Usize) (hi : i.val ≤ 20)
    (hp : ∀ j : Fin 20, j.val < i.val → state[j.val]! = a[j.val]!) :
    decode_afterstate_frontier_v1_loop (Array.to_slice (frontierImage a bytes)) state i =
      .ok (.Ok a)
```

### AspisRefine.Payment.Codecs.frontier_decode_image

docs/research/future-version/lean/refine/AspisPaymentFrontierInverse.lean:60

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_decode_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize)
    (hc : ∀ j : Fin 20, aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a j) = .ok true) :
    decode_afterstate_frontier_v1 (Array.to_slice (frontierImage a bytes)) = .ok (.Ok a)
```

### AspisRefine.Payment.Codecs.frontier_body_agreement

docs/research/future-version/lean/refine/AspisPaymentFrontierNative.lean:8

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_body_agreement
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)))
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body iter bytes =
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body iter bytes
```

### AspisRefine.Payment.Codecs.frontier_loop_agreement

docs/research/future-version/lean/refine/AspisPaymentFrontierNative.lean:19

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_loop_agreement
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)))
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes =
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes
```

### AspisRefine.Payment.Codecs.verifier_frontier_image

docs/research/future-version/lean/refine/AspisPaymentFrontierNative.lean:32

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem verifier_frontier_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      (frontierIter a 0#usize) bytes = .ok (frontierImage a bytes)
```

### AspisRefine.Payment.Codecs.verifier_frontier_image_native

docs/research/future-version/lean/refine/AspisPaymentFrontierNative.lean:39

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem verifier_frontier_image_native (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes = .ok (frontierImage a bytes)
```

### AspisRefine.Payment.Codecs.frontier_put_get

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:9

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_put_get (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i k : Nat) (hk : k < 688) :
    (frontierPut bytes i node)[k]! =
      if k < 48+32*i then bytes[k]!
      else if k < 80+32*i then (digestEncoderBytes node).val[k-(48+32*i)]!
      else bytes[k]!
```

### AspisRefine.Payment.Codecs.frontier_put_before

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:25

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_put_before (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i k : Nat) (hk : k < 48+32*i) :
    (frontierPut bytes i node)[k]! = bytes[k]!
```

### AspisRefine.Payment.Codecs.frontier_put_node

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:32

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_put_node (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i j : Nat) (hi : i < 20) (hj : j < 32) :
    (frontierPut bytes i node)[48+32*i+j]! = (digestEncoderBytes node).val[j]!
```

### AspisRefine.Payment.Codecs.frontier_image_prefix

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:46

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_image_prefix (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (k : Nat) (hk : k < 48) :
    (frontierImage a bytes)[k]! = bytes[k]!
```

### AspisRefine.Payment.Codecs.frontier_image_node

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:73

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_image_node (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Fin 20) (j : Nat) (hj : j < 32) :
    (frontierImage a bytes)[48+32*i.val+j]! =
      (digestEncoderBytes (frontierAt a i)).val[j]!
```

### AspisRefine.Payment.Codecs.frontier_image_header_slice

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:351

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_image_header_slice (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 48) :
    (frontierImage a bytes).val.slice lo hi = bytes.val.slice lo hi
```

### AspisRefine.Payment.Codecs.frontier_image_block

docs/research/future-version/lean/refine/AspisPaymentFrontierReadback.lean:371

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_image_block (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Fin 20) :
    (frontierImage a bytes).val.slice (48+32*i.val) (80+32*i.val) =
      (digestEncoderBytes (frontierAt a i)).val
```

### AspisRefine.Payment.Codecs.frontier_indices

docs/research/future-version/lean/refine/AspisPaymentFrontierStep.lean:17

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_indices (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32*i.val ∧
    (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48+32*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 80+32*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

### AspisRefine.Payment.Codecs.frontier_encode_step

docs/research/future-version/lean/refine/AspisPaymentFrontierStep.lean:45

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem frontier_encode_step (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    encode_pool_v1_pair_verified_afterstate_v1_loop.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        frontierPut bytes i.val (a.val[i.val]'(by have := a.property; scalar_tac))))
```

### AspisRefine.Payment.Codecs.header_PrivateTransfer

docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:7

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem header_PrivateTransfer (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer)
```

### AspisRefine.Payment.Codecs.header_Withdrawal

docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:17

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem header_Withdrawal (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal)
```

### AspisRefine.Payment.Codecs.private_transfer_read_agreement

docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:27

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem private_transfer_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b =
      mapDecoded poolPoolV1PrivateTransferPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b)
```

### AspisRefine.Payment.Codecs.withdrawal_read_agreement

docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:91

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem withdrawal_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b =
      mapDecoded poolPoolV1WithdrawalPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b)
```

### AspisRefine.Payment.planned_registry_id

docs/research/future-version/lean/refine/AspisPaymentRegistryJoin.lean:12

Source refinement joining selected/program/decoded registry ids and, for the CPI theorem, the exact event accounts; does not identify deployed ELF bytes or prove payment soundness.

```lean
theorem planned_registry_id
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)
    (bytes : alloc.vec.Vec U8) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    ∃ id, solana_pubkey.Pubkey.to_bytes plan.selected_verifier = .ok id ∧
      solana_pubkey.Pubkey.to_bytes verifier_program.key = .ok id ∧
      registryEntryRead registry_accounts id
```

### AspisRefine.Payment.payment_call_registry_id

docs/research/future-version/lean/refine/AspisPaymentRegistryJoin.lean:94

Source refinement joining selected/program/decoded registry ids and, for the CPI theorem, the exact event accounts; does not identify deployed ELF bytes or prove payment soundness.

```lean
theorem payment_call_registry_id {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)
    (bytes : alloc.vec.Vec U8) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (hplan : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan))
    (hcall : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ r0 r1 vc id returnedProgram returnedData nextRuntime,
      Slice.index_usize registry_accounts 0#usize = .ok r0 ∧
      Slice.index_usize registry_accounts 1#usize = .ok r1 ∧
      Slice.index_usize verifier_checkpoint 0#usize = .ok vc ∧
      solana_pubkey.Pubkey.to_bytes plan.selected_verifier = .ok id ∧
      solana_pubkey.Pubkey.to_bytes verifier_program.key = .ok id ∧
      registryIdAt r1 id ∧
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier,
         accounts := paymentMetas proof master checkpoint lane r0 r1 vc,
         data := plan.request_bytes}
        (paymentInfos proof master checkpoint lane r0 r1 vc verifier_program) =
          .ok (.Ok (some (returnedProgram,returnedData)),nextRuntime)
```

### AspisRefine.Payment.registry_v2_entry_id

docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:33

Local source refinement of actual registry/checkpoint reads and V1/V2 checks; does not identify a deployed image or actual loader authority.

```lean
theorem registry_v2_entry_id (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.verifier_program = selection.verifier_program
```

### AspisRefine.Payment.registry_v2_immutable_field

docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:55

Local source refinement of actual registry/checkpoint reads and V1/V2 checks; does not identify a deployed image or actual loader authority.

```lean
theorem registry_v2_immutable_field (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.expected_upgrade_authority = Array.repeat 32#usize 0#u8
```

### AspisRefine.Payment.registry_v2_read

docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:264

Local source refinement of actual registry/checkpoint reads and V1/V2 checks; does not identify a deployed image or actual loader authority.

```lean
theorem registry_v2_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v2 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program
```

### AspisRefine.Payment.registry_selection_read

docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:280

Local source refinement of actual registry/checkpoint reads and V1/V2 checks; does not identify a deployed image or actual loader authority.

```lean
theorem registry_selection_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v1 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program
```

### AspisRefine.Payment.Codecs.transition_read_agreement

docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean:10

Source decoder correspondence with total translation on the entire slice domain, including exactly 320 bytes; does not prove the runtime entry/settlement linkage.

```lean
theorem transition_read_agreement (tag : U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag =
    mapDecoded poolPoolV1TransitionKind poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag)
```

### AspisRefine.Payment.Codecs.request_read_agreement

docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean:25

Source decoder correspondence with total translation on the entire slice domain, including exactly 320 bytes; does not prove the runtime entry/settlement linkage.

```lean
theorem request_read_agreement
    (hn1 : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hn2 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
```

### AspisRefine.Payment.Codecs.request_codec_agreement

docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean:83

Source decoder correspondence with total translation on the entire slice domain, including exactly 320 bytes; does not prove the runtime entry/settlement linkage.

```lean
theorem request_codec_agreement
    (hn1 : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hn2 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : RequestCodecAgreement
```

### AspisRefine.Payment.Codecs.pool_result_bytes

docs/research/future-version/lean/refine/AspisPaymentResultAgreement.lean:11

Source result-size/tag/envelope refinement or successful verifier-encode to Pool-decode round trip as displayed; does not prove deployment identification or a payment probability bound.

```lean
theorem pool_result_bytes : POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize
```

### AspisRefine.Payment.Codecs.result_transition_tag

docs/research/future-version/lean/refine/AspisPaymentResultAgreement.lean:20

Source result-size/tag/envelope refinement or successful verifier-encode to Pool-decode round trip as displayed; does not prove deployment identification or a payment probability bound.

```lean
theorem result_transition_tag
    (k : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) :
    transition_kind (match k with | .PrivateTransfer => 1#u8 | .Withdrawal => 2#u8) =
      .ok (.Ok (poolPoolV1TransitionKind k))
```

### AspisRefine.Payment.Codecs.result_decode_wire

docs/research/future-version/lean/refine/AspisPaymentResultAgreement.lean:37

Source result-size/tag/envelope refinement or successful verifier-encode to Pool-decode round trip as displayed; does not prove deployment identification or a payment probability bound.

```lean
theorem result_decode_wire
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ()))
    (ha : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      r.verified_afterstate = .ok (.Ok ())) :
    decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice (resultWire r (afterstateWire r.verified_afterstate))) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r))
```

### AspisRefine.Payment.Codecs.result_codec_roundtrip

docs/research/future-version/lean/refine/AspisPaymentResultAgreement.lean:84

Source result-size/tag/envelope refinement or successful verifier-encode to Pool-decode round trip as displayed; does not prove deployment identification or a payment probability bound.

```lean
theorem result_codec_roundtrip
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (he : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice b) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r))
```

### AspisRefine.Payment.Codecs.result_codec_agreement

docs/research/future-version/lean/refine/AspisPaymentResultAgreement.lean:101

Source result-size/tag/envelope refinement or successful verifier-encode to Pool-decode round trip as displayed; does not prove deployment identification or a payment probability bound.

```lean
theorem result_codec_agreement
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ResultCodecAgreement
```

### AspisRefine.Payment.Codecs.account_tree_digest_agreement

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:26

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem account_tree_digest_agreement (a : Array U32 8#usize) :
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a
```

### AspisRefine.Payment.Codecs.account_digest_agreement

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:39

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem account_digest_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a
```

### AspisRefine.Payment.Codecs.first_byte_agreement

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:53

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem first_byte_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte a =
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte a
```

### AspisRefine.Payment.Codecs.output_lane_agreement

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:61

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem output_lane_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a =
    mapDecoded id poolPoolV1PairForestAccountErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a)
```

### AspisRefine.Payment.Codecs.lane_success_canonical

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:72

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem lane_success_canonical (a : Array U32 8#usize) (lane : U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a = .ok (.Ok lane)) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true
```

### AspisRefine.Payment.Codecs.afterstate_encode_transport

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:82

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem afterstate_encode_transport
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok (afterstateWire a))
```

### AspisRefine.Payment.Codecs.result_validation_bindings

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:112

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_validation_bindings (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.master_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      r.nullifier = .ok (.Ok r.output_lane)
```

### AspisRefine.Payment.Codecs.result_validation_transport

docs/research/future-version/lean/refine/AspisPaymentResultValidation.lean:149

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_validation_transport
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
      (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.result_encode_validated

docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:10

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_encode_validated (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    validate_result r = .ok (.Ok ())
```

### AspisRefine.Payment.Codecs.result_validation_afterstate

docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:24

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_validation_afterstate (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)
```

### AspisRefine.Payment.Codecs.result_encode_wire

docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:66

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_encode_wire (r : PoolV1PairForestTerminalResultV1)
    (a : Array U8 688#usize)
    (hv : validate_result r = .ok (.Ok ()))
    (ha : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)) :
    encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok (resultWire r a))
```

### AspisRefine.Payment.Codecs.result_encode_layout

docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:101

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem result_encode_layout (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a) ∧ b = resultWire r a
```

### AspisRefine.Payment.Codecs.tree_digest_next

docs/research/future-version/lean/refine/AspisPaymentTreeDigest.lean:10

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem tree_digest_next (a : Array U32 8#usize) (i : Usize) (hi : i.val < 8)
    (h : digest_is_canonical_loop a i = .ok true) :
    (a.val[i.val]'(by have := a.property; scalar_tac)) < aspis_core.field.P ∧
    digest_is_canonical_loop a (Usize.wrapping_add i 1#usize) = .ok true
```

### AspisRefine.Payment.Codecs.tree_digest_pool_canonical

docs/research/future-version/lean/refine/AspisPaymentTreeDigest.lean:41

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem tree_digest_pool_canonical (a : Array U32 8#usize)
    (h : digest_is_canonical a = .ok true) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true
```

### AspisRefine.Payment.Codecs.digest_canonical_agreement

docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:7

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem digest_canonical_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical a
```

### AspisRefine.Payment.Codecs.common_validation_agreement

docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:16

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem common_validation_agreement
    (pool deployment : Array U8 32#usize) (sequence : U64)
    (root nullifier : Array U32 8#usize) (asset : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_common
      ⟨pool,deployment,sequence,root,nullifier,asset⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_common
        ⟨pool,deployment,sequence,root,nullifier,asset⟩)
```

### AspisRefine.Payment.Codecs.transfer_validation_agreement

docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:35

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem transfer_validation_agreement
    (pool deployment : Array U8 32#usize) (sequence : U64)
    (root nullifier recipient change : Array U32 8#usize) (asset : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,recipient,change⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,recipient,change⟩)
```

### AspisRefine.Payment.Codecs.withdrawal_validation_agreement

docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:54

Local source/helper theorem with the exact equality, implication or bounded-loop invariant displayed below; does not by itself establish deployment identity, the complete handler settlement relation, or a payment probability theorem.

```lean
theorem withdrawal_validation_agreement
    (pool deployment destination : Array U8 32#usize) (sequence : U64)
    (root nullifier change : Array U32 8#usize) (asset amount : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,amount,destination,change⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,amount,destination,change⟩)
```
