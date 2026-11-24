# RR-SALT round 69: online stage identification, partial

Proved: at every height, a nodeC rooted online stage evaluates to exactly the previously constructed completed stage, including its indexed events, marker, reads and computed root. Open: lift this identification through the multi-stage installed call and campaign visits; the nodeC terminal predicates and quantitative terminal arm, joint satisfier, RR_end_R3 and size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

All statements below have no propositional hypotheses and place no constraint on submissions or queries. `corrected` replaces a leaf template's label with the complete-oracle answer and its root with the specified root.

`AspisRRSalt69Stage.lean:20`:

```lean
theorem value_corrected (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (root : State) (n i : Nat) :
    value node (corrected leaf K root) K n i = value node leaf K n i
```

`AspisRRSalt69Stage.lean:27`:

```lean
theorem events_attach (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (events node family id (corrected leaf K 0) K n i off).map (attachRoot root) =
      events node family id (corrected leaf K root) K n i off
```

`AspisRRSalt69Online.lean:17`:

```lean
theorem online_labels (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    online node family id (fun j => {leaf j with label := K (leaf j).address}) n i off =
      online node family id leaf n i off
```

`AspisRRSalt69Online.lean:25`:

```lean
theorem stage_template (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (K : Bytes → State) (root : State) :
    corrected (stageLeaf D tape h m y c id 0 (fun _ => 0)) K root =
      stageLeaf D tape h m y c id root K
```

`AspisRRSalt69Rooted.lean:16`:

```lean
theorem rooted_stage_eval (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (K : Bytes → State) (n : Nat) (x : Public) :
    let leaf := stageLeaf D tape h m y c id 0 (fun _ => 0)
    let root := (eval K (program nodeC (addrC D tape h m y c) n 0)).2
    eval K (rootedStage nodeC (famT (stageFamily y)) id leaf n) =
      ((eval K (program nodeC (addrC D tape h m y c) n 0)).1,
       (completed nodeC (famT (stageFamily y)) id
         (stageLeaf D tape h m y c id root K) K n, root))
```

`value_corrected` and `events_attach` show root metadata changes do not alter hash values and that attaching a root commutes with the indexed event list. `online_labels` shows online execution overwrites template labels with oracle answers. `stage_template` connects the corrected template to the existing stage leaves. `rooted_stage_eval` identifies the online buffered nodeC stage with the round 49 completed event list; it does not itself prove that a particular list occurs at a campaign visit.

## Ten-item list

1. Partial: stage answers and exact online stage identification; campaign occurrence remains open.
2. Partial: all-height constructed stage validity; lift it to actual installed events.
3. Partial: stage consumer holds for constructed stages; installed-call coverage and terminal predicates remain open.
4. Partial: nodeC campaign installs buffered stages; lift the stage equality through its call chain.
5. Done for public campaign replay by round 68; private event lists are not equated by that theorem.
6. Open: same-instance inventory and visibility, factored saved_exactR3, installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: both missing-label arms, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

Round 68's terminal parameterisation, old-address equality and public replay are reused. Round 17's pre-sampling remains to be attached to this campaign and its installed score. No endpoint or numerical table is claimed.

## Validation and handoff

Focused X20 compiles, hashes, resource measurements, ordered search path and axiom audits are in RR-SALT-ROUND69-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped at the exact online stage equality. Next lift it through `instrumented` and `installedCall`, establish actual visit coverage and the nodeC terminal event transport, then the inventory, satisfier and bounds. Status: target not yet established.
