# RR-SALT round 32

Proved: the existing stage saves contain no internal-node event, and appending a completed-tree marker to those saves does not add one. `genR3M`, its observation equivalence and replay, the joint terminal-arm satisfier, the terminal bound, and the size table remain open. This is a model finding, not a source-to-model refinement.

Obligation note: this advances RR obligation 15 by identifying an instrumentation gap in the real-shaped model; it does not close obligations 13, 14 or 15.

The marker's `rootEvent` is an absolute structured-event index. A faithful positive-height build trace needs its internal-node events and correct indices, as well as the completion marker. The existing saves contain only leaf commits. A marker-only extension can satisfy the weak `Round56.Instance` predicate, which does not assert build well-formedness, but the results below do not establish a linked root or a terminal satisfier. They do not prove that the requested construction or satisfier is impossible. In addition, `LeafRead` requires the event's read offset to match the actual log; the current stage list omits internal-node and challenge reads. These links must be built and checked rather than inferred from a marker. The next step is to construct stage events in the actual query order, including node and challenge reads and absolute references, then prove erasure, replay, and the requested terminal witness on all branches. No condition is imposed on adversary queries or submissions.

The complete statements, in `lean/refine/AspisRRSalt32NodeGap.lean`, are:

```lean
theorem stage_no_node (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (id : CommitmentId) (t : Tree)
    (level index leftEvent rightEvent : Nat) (left right answer : State)
    (pole commit : Bool) (origin : State × List Bytes) :
    SEvent.buildNode id t level index leftEvent rightEvent left right answer pole commit origin ∉
      RoundSalt26.saves D tape h m s

theorem marker_only_no_node (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (mid id : CommitmentId) (mt t : Tree)
    (height rootEvent level index leftEvent rightEvent : Nat) (root left right answer : State)
    (pole commit : Bool) (origin : State × List Bytes) :
    SEvent.buildNode id t level index leftEvent rightEvent left right answer pole commit origin ∉
      (RoundSalt26.saves D tape h m s ++ [.treeBuilt mid mt height rootEvent root])
```

`stage_no_node` (line 15) and `marker_only_no_node` (line 24) have no propositional hypotheses. They concern arbitrary stage data and do not prove a campaign theorem, a probability bound, or a property of the real program. The focused X20 compile is recorded in `RR-SALT-ROUND32-RECEIPTS.json`. Both axiom audits report `propext`, `Classical.choice`, and `Quot.sound`; existing dependency objects were reused.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
