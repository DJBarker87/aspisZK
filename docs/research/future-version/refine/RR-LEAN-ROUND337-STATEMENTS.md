FINDING K0: the exact round-333 existential is false in X22; the retained collision event now enforces left-child order. Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FIXTURE SCOPE: one fixed EMPTY public input with tag 2, a transcript fixture, not a spend.

All declarations below are in `AspisRR.Round337`, in `lean/refine/AspisRR337Routing.lean`. They are local model statements, not real-program refinement or a composed security bound. No earlier statement or shared module was edited.

Line 15, exact grammar identity. Parameters only; no hypotheses. Axioms: propext, Quot.sound.

```lean
theorem nodeC_eq_binary (left right : State) :
    nodeC 0xFF left right = BinMerkle32Path.nodeInput
      (OracleDecisionMultiTree.children left right)
```

Line 22, the order forced by the existing event complement. Every hypothesis is a conjunct of the original K0 existential, except Q, which generalizes its fixed budget 3. Consistency identifies actual oracle answers; budget bounds first reads; clean is precisely the retained collision complement; child and parent are the two original read receipts; answer is the original output equation. None constrains adversary behavior. Axioms: propext, Classical.choice, Quot.sound.

```lean
theorem retained_collision_left_order (H : Bytes → State) (iv left right : State)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (child : Read log []) (parent : Read log (nodeC 0xFF left right))
    (answer : H [] = left) : Before log [] (nodeC 0xFF left right)
```

Line 35, unconditional exact negation of Round333.retained_collision_left_order_obstruction. No hypotheses. The original existential body is preserved verbatim. The three-read log equation is not needed: the other conjuncts already contradict one another under the new format. Axioms: propext, Classical.choice, Quot.sound.

```lean
theorem previous_format_obstruction_false :
    ¬ (∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right))
```

The proof uses BinRawByteCollisionTargets.child_before_node after nodeC_eq_binary, then contradicts the existential's final conjunct. This is a format-specific refutation of the old finding, not a proof of round 335's H1 or of any prestart-event bound. K1–K4 remain unstarted; the lead decides the old finding's disposition.

Status: target not yet established.
