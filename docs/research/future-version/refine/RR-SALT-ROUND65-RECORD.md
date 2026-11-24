# RR-SALT round 65: instrumented call chain, partial

Proved: a height-parameterised call chain buffers the executed indexed stages and markers, with the same oracle reads and original call result as its plain chain; installing those buffered events preserves its public call record and reads. At height 18 the plain chain is the node-address-parameterised campaign chain. Open: campaign-wide replay, the connection of installed events to the nodeC consumer and terminal predicates, the joint satisfier, the terminal bound, RR_end_R3 and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt65Chain.lean:38`:

```lean
theorem instrumented_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    let a := eval K (instrumented node D tape x h height k y es)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.1 = b.2
```

No propositional hypotheses. The first component is the ordered oracle read and answer list. The second compares the original call result carried alongside the event list. Each stage takes its labels from received answers and attaches the computed root. This is a call-chain theorem; it does not establish a campaign replay or validate the accumulated events against the consumer.

`AspisRRSalt65Install.lean:14`:

```lean
theorem plain_campaign (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (k : Nat) (y : Yc) :
    plain node D tape x h 18 k y = RoundSalt61.chain node D tape x h k y
```

No propositional hypotheses. This identifies the uninstrumented chain, including at nodeC; it is not itself a campaign-level theorem.

`AspisRRSalt65Install.lean:27`:

```lean
theorem installedCall_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.toCallRecord = b.2.toCallRecord
```

No propositional hypotheses. Installation replaces the private run's events after the chain; equality concerns reads and the public call record, not the private run or downstream observer semantics. No hypothesis restricts adversarial submissions or queries.

## Ten-item list

1. Partial: online leaf labels use received answers; campaign-wide consistency is open.
2. Partial: stage validity is proved; installed campaign validity is open.
3. Partial: nodeC stage consumer is proved; installed campaign consumer is open.
4. Partial: a call chain accumulates and installs buffered events; genR3I is not yet defined.
5. Partial: call reads and public records replay; campaign submissions and answers replay is open.
6. Open: same-instance inventory and visibility, including saved_exactR3 and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound, including both MissingLabelSHA2 arms.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are recorded in RR-SALT-ROUND65-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. The first chain proof attempt hit kernel recursion with a concrete height; the replacement keeps height symbolic and compiles. Landing check exits 0.

Stopped at item 4: define the nodeC campaign using the installed call, prove campaign replay across adversarial interactions, and connect its installed events to the nodeC consumer and terminal predicates. The terminal arm of step (2), saved_exactR3 score equality, inventory, satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
