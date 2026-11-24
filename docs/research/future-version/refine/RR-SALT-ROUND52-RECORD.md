# RR-SALT round 52: absolute subtree root lookup, partial

Proved: a generated subtree's root event remains at its absolute index when the subtree is a contiguous segment of a larger event stream, for any node-address function, including nodeC. Open: arbitrary-height indexed validity, downstream consumer and terminal predicates at nodeC, the indexed campaign, terminal satisfier and bound, RR_end_R3 and the size table. This is a model helper, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache consistency and received labels; actual campaign consistency remains open.
2. Partial: subtree root lookup at an absolute index; induction establishing arbitrary-height validity remains open.
3. Partial: marker and root receipt for a fixture; downstream consumer validity and coverage remain open.
4. Open: construct genR3I with the nodeC indexed tree and actual family and attempt salt.
5. Partial: fixture stage replay; campaign replay remains open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the END bound.

## Statement and scope

`AspisRRSalt52Subtree.lean:15`:

```lean
theorem subtree_root_absolute (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat)
    (before after : List SEvent) (offset : before.length = off) :
    (before ++ events node family id leaf K n i off ++ after)[off + cellCount n - 1]? =
      some (rootEvent node family id leaf K n i off)
```

The sole hypothesis `offset` identifies the prefix length with the subtree's event offset. It is structural, and does not restrict adversary submissions or queries. This statement does not establish that each recursive subtree occurs at that offset in the completed stage run, nor does it establish recursive consumer validity or a terminal event. Rounds 46–49 already parameterized the grammar, reads, cached execution and validity by the address function, proved the old-address correspondences, and instantiated stage replay and marker placement at nodeC. The rest of the requested induction and the terminal arm remain open.

## Validation and handoff

The focused X20 compile, source hash, resource measurements and axiom output are in RR-SALT-ROUND52-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped within step (1): show recursively that each generated subtree is a segment at its declared offset, then use its root lookup, stage metadata and received answers to prove validity by height induction. Next establish downstream consumer coverage and the nodeC terminal arm. The satisfier, END bound and size table are not established. Status: target not yet established.
