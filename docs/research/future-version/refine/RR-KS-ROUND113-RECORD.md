# RR-KS round 113: table growth at later reads

Proved: a counterexample to unqualified table-value monotonicity on arbitrary logs, table-value monotonicity on oracle-consistent logs, and its specialization to evaluation logs with consistency discharged. Open: accepted-run link-list reads, commitment-to-query first-read order, recovery stability under table growth, and row-31 recovery. This model work advances the D4 campaign theorem contract obligation; it does not establish that theorem.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. Measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

`lean/refine/AspisRRKS113TableCounterexample.lean:8` states:

```lean
theorem before_does_not_preserve_table :
    let tr : List (Nat × Nat) := [(0, 0), (1, 0), (0, 1), (2, 0)]
    Before tr 1 2 ∧
    tableBefore emptyTable tr 1 0 = some 0 ∧
    tableBefore emptyTable tr 2 0 = some 1
```

This is a model counterexample to the arbitrary-log form: a repeated address is overwritten with a different value. It has no hypotheses and is not a counterexample to an actual deterministic oracle evaluation.

`lean/refine/AspisRRKS113TableMono.lean:8` states:

```lean
theorem tableBefore_subtable {I A : Type} [DecidableEq I] (H : I → A)
    (tr : List (I × A)) (f g : I)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (order : Before tr f g) :
    ∀ a v, tableBefore emptyTable tr f a = some v →
      tableBefore emptyTable tr g a = some v
```

The structural consistency premise is necessary for this form, and order is the requested first-read order. The theorem neither establishes that order for the commitment and query nor proves recovery stability.

`lean/refine/AspisRRKS113EvalTable.lean:12` states:

```lean
theorem eval_tableBefore_subtable {O : Type} (H : Bytes → State)
    (P : Program Bytes State O) (f g : Bytes)
    (order : Before (eval H P).1 f g) :
    ∀ a v, tableBefore emptyTable (eval H P).1 f a = some v →
      tableBefore emptyTable (eval H P).1 g a = some v
```

This model theorem discharges consistency using `AspisRR.Round223.eval_log_consistent`. Its sole premise is first-read order; it adds no condition on the prover's submissions or queries and no campaign charge. It is not a source refinement.

The three focused X20 compiles exit 0; source hashes, resource receipts and axiom audits are in `RR-KS-ROUND113-RECEIPTS.json`. Earlier objects were reused. Landing check exits 0.

Stopped in item (a3), after establishing table inclusion. The next work is recovery stability under inclusion, allowing the existing combined collision event, and then the concrete accepted-run reads and order needed for row-31 recovery. Items (a1), (a2), and (a4) remain open. Selected-word alignment, separate-mass single-pass transport and the ASK/honest-read D4 campaign theorem are also open. Status: target not yet established.
