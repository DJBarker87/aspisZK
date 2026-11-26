Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FIXTURE SCOPE: one fixed EMPTY public input, a transcript fixture, not a spend.

Contract text, owner decision 34, 25 November 2026: “each honest spend the attacker observes counts as one unit of attacker work, alongside each hash query and each submitted proof.” Work remains t = Q_H + k + n. Out of scope: the five terminal consumers, a format check, the real program; any bit figure.

## Previous-format findings

Removed `retained_collision_left_order_obstruction` and its axiom audit from AspisRR333Routing. The module contained no other public declaration; its two private helpers served only that theorem, including the retired codec reference. The obsolete module was deleted. There were no Lean imports of it. The independent arbitrary_decision_parser_obstruction in AspisRR333Receipts is unchanged.

Last commit containing the removed finding: `eda98e99304`.

true at the previous node layout, false at the item-29 layout (compiled negation: AspisRR337Routing); retained here and at that commit

Full statement of the removed finding:

```lean
theorem retained_collision_left_order_obstruction :
    ∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right)
```

Round 334's cached_producer_tree_route can use noCollision alone at the item-29 layout; the extra noTarget exclusion is unnecessary for its tree-edge descent.

K1–K4: work in progress; no new mass bound or closure claimed.
