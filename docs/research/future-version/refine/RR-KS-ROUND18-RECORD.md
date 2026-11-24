# RR-KS round 18: collision event transport, partial

Proved: a collision in a selected single-pass prefix, including an exact replay of its verifier segment, implies the shared campaign collision event for any decision. Open: the single-pass extraction at nodeC, its connection to this event, the nodeC verifier-read budget, campaign D4 and requested figures, and the client merged-level body. This advances the D4 campaign theorem contract obligation; it does not establish it.

These are model results. The relevant client union emission is extraction 6e52deafce8 of source c88da9f6fbd, not a pin of record; fixtures and devnet deployment remain owed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524. The real program and any bit figure are out of scope.

`AspisRRKS18Collision.lean:17`:

```lean
theorem collision_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (k N : Nat) (H : Bytes → State) (i : Nat) (hi : i < k) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (AspisR33.HitMass.original D d (pre D d A i [] []))) →
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (camp D d A k [] []))
```

The decoder, decision, adversary, oracle and budget parameter are arbitrary. `hi` selects an existing submission. The implication assumes the indicated prefix collision; it imposes no restriction on submitted or queried values.

`AspisRRKS18Collision.lean:34`:

```lean
theorem repeat_collision (N : Nat) (prover verifier : List (Bytes × State)) :
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable (prover ++ verifier ++ verifier) →
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable (prover ++ verifier)
```

The only hypothesis is the displayed collision in the duplicated trace. It shows a repeated segment introduces no fresh collision.

`AspisRRKS18Collision.lean:43`:

```lean
theorem collision_replayed_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (k N : Nat) (H : Bytes → State) (i : Nat) (hi : i < k) :
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable
      ((eval H (pre D d A i [] [])).1 ++
       (eval H (AspisR33.HitMass.verifier D d (eval H (pre D d A i [] [])).2)).1 ++
       (eval H (AspisR33.HitMass.verifier D d (eval H (pre D d A i [] [])).2)).1) →
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (camp D d A k [] []))
```

The hypotheses are `hi` and the displayed collision in the replayed prefix. This composes the two preceding facts; it does not show that the recorded extraction experiment has this trace or that extraction failure implies a collision. Those connections remain open for nodeC.

The X20 compile, source revision, search path, resource measurements and axiom output are recorded in `RR-KS-ROUND18-RECEIPTS.json`; existing dependency objects were reused. Landing check exits 0.

Status: target not yet established.
