# RR-KS round 60: nodeC collision targets (partial)

Proved: the old node parser and child targets reject nodeC inputs; replacement nodeC child targets, their collision mass bound, and child-before-node chronology outside that event. Actual-cut recovery, terminal transport, word alignment, failure-or-collision transport and campaign_D4 remain open. Obligation advanced: the D4 campaign theorem at nodeC. These are model results, not source-to-model refinements.

The old `recover_at_first_commitment` proof uses `target_cases` and `pred_child` to extract a child from a recorded old-format node, then `parsed_target_after` to prove chronology. This use of the concrete grammar is essential to that proof: the old parser accepts exactly the 65-byte format, whereas nodeC has 66 bytes. The replacement target keeps the three existing commitment/duplex positions and reads nodeC children at offsets 1 and 34. Its collision event is a different event; its mass bound does not itself transport any earlier event or prove recovery.

The named item-29 emission is the prover extraction at 6e52deafce8 for source c88da9f6fbd, with lexical call-graph check c00a8de6d66. Its binary parent and merged loop use the 66-byte nodeC layout; the call-graph check is not a Lean proof. The measured P values are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment are not established by this record; this emission is not a pin of record here. The real program and any bit figure are out of scope.

## Statements and hypotheses

`AspisRRKS60Codec.lean:15`:

```lean
theorem old_parser_rejects_nodeC (l r : State) :
    BinMerkleNodeCodec.parse (nodeC 0xFF l r) = none
```

`AspisRRKS60Codec.lean:25`:

```lean
theorem old_child_target_rejects_nodeC (j : Fin 2) (l r : State) :
    BinRawByteCollisionTargets.child j (nodeC 0xFF l r) = none
```

`AspisRRKS60Codec.lean:34`:

```lean
theorem nodeC_target_left (l r : State) :
    nodeCTarget 0 (nodeC 0xFF l r) = some l
```

`AspisRRKS60Codec.lean:42`:

```lean
theorem nodeC_target_right (l r : State) :
    nodeCTarget 1 (nodeC 0xFF l r) = some r
```

`AspisRRKS60Codec.lean:51`:

```lean
theorem nodeC_collision_mass {O : Type} (iv : State) (Q : Nat)
    (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator
      (hitsBad (AllAddressCollision.bad iv nodeCTarget Q) emptyTable v.1)) ≤
        6 * (Q : ℚ)^2 / (256^32 : ℚ)
```

`AspisRRKS60Order.lean:13`:

```lean
theorem child_before_nodeC (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv nodeCTarget Q) emptyTable tr)
    (l r : State) (j : Fin 2) (a : Bytes)
    (ha : Read tr a) (hn : Read tr (nodeC 0xFF l r))
    (he : H a = if j = 0 then l else r) : Before tr a (nodeC 0xFF l r)
```

The parser and target equalities have no hypotheses. `nodeC_collision_mass` assumes only a uniform first-read budget `hQ` for the program; it does not restrict the program's queries. `child_before_nodeC` assumes log consistency, a first-read budget, absence of its stated collision event, the two reads and the stated output equality; these are the causal lemma's trace and event conditions. It does not establish that the actual terminal cut meets those conditions. No structural premise on adversary submissions or queries was added.

Validation: focused X20 compiles and axiom outputs are in RR-KS-ROUND60-RECEIPTS.json. Earlier dependency objects were reused. landing check exits 0.

Next: build the parameterised recorded-node parser and recovery proof using `nodeCTarget`, prove the actual cut's inputs and root conditions from the accepted run, and compose terminal authentication. Then complete the terminal arm of failure-or-collision, word alignment, and campaign_D4 with adversary-own reads charged at capMax and total reads only in collision terms. The deployed-verifier refinement remains paused. Status: target not yet established.
