# RR-SALT round 59: stage consumer, partial

Proved: a completed nodeC stage satisfies the complete address-parameterised whole-tree consumer, under starting-cache agreement and equality between its advertised and computed roots. Open: the campaign instance, downstream terminal predicates, quantitative terminal arm and END bound. This is a model theorem, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height stage validity and indexed receipts; campaign instance open.
3. Partial: the complete nodeC stage consumer is established; campaign consumer open.
4. Open: genR3I at nodeC.
5. Partial: stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statement and scope

`AspisRRSalt59Consumer.lean:20`:

```lean
theorem stage_wellFormedTree (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root) :
    RoundSalt55.WellFormedTree nodeC x start (stageRun D tape h m y c id root K n)
```

The theorem assembles saved-leaf coverage, internal-node coverage and completion-marker validity for the same indexed build. `agree` asserts the starting cache agrees with the complete oracle; `root_eq` relates the advertised root to the stage's computed root. Both are structural facts about this honest stage; neither restricts adversarial submissions or queries. The theorem does not discharge those facts for the campaign, establish a terminal event, or refine the pinned program.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND59-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1) after assembling the stage consumer. Next: connect it to genR3I at nodeC, including root and cache agreement at each visit, then instantiate the downstream consumer and terminal arm. The terminal arm of step (2), installed-table score equality, campaign, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
