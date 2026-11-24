# RR-SALT round 27 — abstract execution inventory

Proved: an abstract oracle-stage execution returns exactly the accumulated saves of its evaluated stages. Open: identifying this execution with `chainS` and campaign visits, `saved_exactR3`, replay consistency, oracle-answer equality, the terminal-arm satisfier and bound, `RR_end_R3`, and the size table. This is a model helper, not a source refinement. The real program and any bit figure are out of scope.

Obligation note: this advances RR obligation 15 by factoring an execution-level inventory; it does not discharge obligations 13, 14 or 15.

`AspisRRSalt27Chain.lean:25`, `collect_events`, has the full statement:

```lean
{Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
(events : Stage → List Event) (K : Bytes → State) :
∀ (k : Nat) (y : Y) (es : List Event),
  (eval K (collect step events k y es)).2 = es ++ (stages step K k y).flatMap events
```

There are no propositional hypotheses and no restriction on adversarial submissions or queries. The statement applies to the abstract `collect` program; it does not establish that `chainS` or any campaign invocation is an instance. A direct concrete chain proof encountered Lean's memory limit; the remaining bridge must factor its definitional equality without reducing the height-18 tree. No counterexample is asserted.

The focused X20 compile and axiom audit are recorded in `RR-SALT-ROUND27-RECEIPTS.json`; existing dependency objects were reused. The landing check exits 0.

Status: target not yet established.
