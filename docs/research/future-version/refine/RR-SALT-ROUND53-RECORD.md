# RR-SALT round 53: all-height nodeC fixture validity, partial

Proved: the generated subtree root survives embedding in an event run; an induction proves indexed subtree validity at all heights; the nodeC completed stage satisfies that validity and has a valid indexed root before its marker. Open: full consumer coverage and downstream terminal predicates, the indexed campaign, the joint terminal satisfier, terminal bound, RR_end_R3 and size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache consistency and received labels; actual campaign consistency remains open.
2. Partial: nodeC indexed fixture validity at all heights; the campaign instance remains open.
3. Partial: fixture marker and valid indexed root; full consumer coverage remains open.
4. Open: construct genR3I on the nodeC indexed tree.
5. Partial: fixture stage replay; campaign replay remains open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the size table from the END bound.

## Statements and scope

`AspisRRSalt53Lookup.lean:14`:

```lean
theorem embedded_root (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i : Nat) (before after : List SEvent) :
    (before ++ events node family id leaf K n i before.length ++ after)[before.length + cellCount n - 1]? =
      some (rootEvent node family id leaf K n i before.length)
```

`AspisRRSalt53Induction.lean:14`:

```lean
theorem embedded_valid (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (root : State) (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun)
    (metadata : ∀ i, (leaf i).instanceId = id ∧ (leaf i).root = root ∧
      (leaf i).position = i ∧ (leaf i).label = K (leaf i).address)
    (recvd : ∀ j a, receivedAt node x h r j a (K a) = K a)
    (n : Nat) (i : Nat) (before after : List SEvent)
    (shape : r.events = before ++ events node family id leaf K n i before.length ++ after) :
    valid node x h r id family root i (RoundSalt47.build node leaf K n i before.length)
```

`AspisRRSalt53Stage.lean:16`:

```lean
theorem stage_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x start (stageRun D tape h m y c id root K n)
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K n 0 0)
```

`AspisRRSalt53Marker.lean:16`:

```lean
theorem stage_marker_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    let b := RoundSalt47.build nodeC leaf K n 0 0
    b.event = cellCount n - 1 ∧ b.root = value nodeC leaf K n 0 ∧
    valid nodeC x start (stageRun D tape h m y c id root K n)
      id (famT (stageFamily y)) root 0 b ∧ b.event < cellCount n ∧
    (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
      some (.treeBuilt id (famT (stageFamily y)) n b.event b.root)
```

The first theorem is an unconditional structural lookup, a special case of round 52’s `subtree_root_absolute` at the prefix length. The induction assumes leaf metadata and labels agree with the oracle, the stated cache receipt equation, and the displayed event-block shape. These are execution and tree structure conditions; they do not constrain adversary submissions or queries. The stage theorem derives the metadata and receipt conditions from prior stage consistency, leaving only `agree`, the starting-cache agreement with the complete oracle. The marker theorem has the same condition. No source-to-model refinement or terminal probability bound is claimed.

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements and axiom outputs are in RR-SALT-ROUND53-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1) after fixture validity and its marker: full consumer leaf/node coverage and parameterised terminal predicates remain to be proved, followed by the actual campaign and the terminal arm of step (2). The installed-table score equality, satisfier, bound, RR_end_R3 and requested size table remain open. Status: target not yet established.
