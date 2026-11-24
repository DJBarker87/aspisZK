# RR-SALT round 50: nodeC stage lookups and consistency, partial

Proved: parameterized generated-tree root and child-event lookups, and read consistency and received-label equality for a completed nodeC stage fixture. Open: recursive indexed validity, downstream consumer and terminal predicates, the indexed campaign, joint terminal satisfier, terminal bound, RR_end_R3 and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: the completed stage fixture receives its labels from an agreeing starting cache. Actual indexed campaign consistency remains open.
2. Partial: child root lookups are established for each generated subtree; recursive validity remains open.
3. Partial: round 49's marker; full consumer validity and coverage remain open.
4. Open: construct genR3I with the nodeC indexed tree and actual family and attempt salt.
5. Partial: completed stage replay and consistency; campaign replay remains open.
6. Open: inventory and same-instance visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the END bound.

## Statements and scope

The statements are universally quantified model theorems; `node` is an arbitrary address function, so the root lookups include `nodeC`. The `agree` hypothesis says the starting cache agrees with the complete oracle; it does not constrain submissions or queries. The two histories in `stage_run_received` distinguish stage leaf derivation from starting cache. The fixture does not establish that it is the run of a campaign visit. No terminal event inhabitation or security bound follows.

`AspisRRSalt50Roots.lean:22`:

```lean
theorem root_at_end (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K n i off)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n i off)
```

`AspisRRSalt50Roots.lean:36`:

```lean
theorem child_roots (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K (n+1) i off)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n (2*i) off) ∧
    (events node family id leaf K (n+1) i off)[cellCount n + cellCount n - 1]? =
      some (rootEvent node family id leaf K n (2*i+1) (off+cellCount n))
```

`AspisRRSalt50Consistency.lean:14`:

```lean
theorem completed_stage_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) :
    ∀ av ∈ (completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n).flatMap (RoundSalt46.eventReads nodeC x),
      av.2 = K av.1
```

`AspisRRSalt50Received.lean:19`:

```lean
theorem stage_run_received (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    receivedAt nodeC x start (stageRun D tape h m y c id root K n) j l.address
      (K l.address) = l.label
```

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements and axiom outputs are in RR-SALT-ROUND50-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped within step (1), before recursive indexed validity and downstream terminal transport. Next lift subtree lookups to absolute indices of the completed run, prove recursive candidate validity with stage metadata and received answers, then establish coverage and the nodeC terminal arm. No END bound or size table is claimed. Status: target not yet established.
