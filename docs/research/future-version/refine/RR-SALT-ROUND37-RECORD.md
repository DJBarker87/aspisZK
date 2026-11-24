# RR-SALT round 37: child root lookups, partial

Proved: both child positions in each generalized generated subtree resolve to the corresponding subtree root events. Open: the full consumer validity predicate and default transport, genR3I and campaign replay, the joint terminal satisfier, terminal mass bound, RR_end_R3 and the size table. Out of scope: the real program and any bit figure.

Obligation note: this model helper advances obligation 15's real-shaped model transport, needed for obligation 13's composition. Neither is closed.

`AspisRRSalt37Children.lean:14`, `AspisRR.RoundSalt37.child_roots`, states:

```lean
(tag : Fin 256) (family : Tree) (id : CommitmentId)
(leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
(treeEvents tag family id leaf K (n+1) i off)[cellCount n - 1]? =
  some (rootEvent tag family id leaf K n (2*i) off) ∧
(treeEvents tag family id leaf K (n+1) i off)[cellCount n + cellCount n - 1]? =
  some (rootEvent tag family id leaf K n (2*i+1) (off+cellCount n))
```

These are local list indices corresponding to the two absolute child indices recorded by the parent, relative to `off`. The universally quantified inputs include no hypotheses or restrictions on adversary submissions or queries. This is a model helper, not a source refinement; it does not prove validity of all references in a consumer execution or establish the terminal event.

The clean X20 compile and axiom audit are in `RR-SALT-ROUND37-RECEIPTS.json`, using existing dependency objects. The landing check exits 0.

Next: lift these lookups to the consumer's recursive validity predicate, transport it at the defaults, and construct genR3I. Status: target not yet established.
