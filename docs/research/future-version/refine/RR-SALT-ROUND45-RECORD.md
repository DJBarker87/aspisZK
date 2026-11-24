# RR-SALT round 45: default projection and its limit

Proved: the generalized tree projects at every height when its node tag is the existing consumer's tag, and projection preserves all reads. A non-default tag already fails projectability at height one. Open: the actual indexed campaign connection, recursive validity, the terminal satisfier and bound, `RR_end_R3`, and the complete size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: this advances RR obligation 15's model transport, needed for obligation 13's composition; neither is closed.

## Remaining obligations, in order

1. Partial: visit cache agreement and stage read consistency are known; default-tag projectability is now unconditional, but the actual indexed campaign and its received answers are not connected. The old consumer cannot project non-default nodes.
2. Partial: stageBuild's root and a height-zero single-leaf fixture are valid; indexed lookups and recursive child validity remain open.
3. Open: marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Open: construct `genR3I` from the generalized indexed tree with actual family, attempt salt and node tag.
5. Open: stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Open: saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Open: joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Open: instantiate label-window transport and prove `terminal_mass_window` on `genR3I`, with exceptional branches and query budget.
9. Open: compose remaining END obligations, including stored arm, freshness and collision charges, into `RR_end_R3`.
10. Open: derive the complete requested size table from the established bound.

## Statements and scope

`AspisRRSalt45Projection.lean:13`:

```lean
theorem default_tree_projectable (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    ∀ e ∈ treeEvents 0x12 family id leaf K n i off,
      ∃ old, e.toDefault = some old
```

`AspisRRSalt45Projection.lean:33`:

```lean
theorem nondefault_tree_not_projectable (tag : Fin 256) (family : Tree)
    (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (i off : Nat)
    (different : tag ≠ 0x12) :
    ¬ (∀ e ∈ treeEvents tag family id leaf K 1 i off,
      ∃ old, e.toDefault = some old)
```

`AspisRRSalt45Reads.lean:12`:

```lean
theorem default_tree_reads (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) (x : Public) :
    allReads x ((treeEvents 0x12 family id leaf K n i off).filterMap
      TreeEvent.toDefault |>.flatMap SEvent.erase) =
      (treeEvents 0x12 family id leaf K n i off).flatMap TreeEvent.reads
```

All data are arbitrary. The `different` hypothesis selects the structural non-default node domain in the counterexample; it imposes no condition on adversary submissions or queries. The corrected projection statement uses the fixed consumer node tag. These statements do not prove that the actual stage uses that tag, that the projected list is the indexed campaign's event list, or that the terminal event is satisfiable. The non-default result rules out the unrestricted structural projection route, not the real program.

## Sizes and validation

The END bound and its terms are not established, so the complete requested table cannot be derived. The following round 16 `total16` charge sheet is only a reference, in units of 2^-100, and is not an END bound (rounded values):

| n | Q | seed collision | TouchLab | NodeHit | total16 |
|---|---|---:|---:|---:|---:|
| 1 | 1 | 3.07e-46 | 8.76e-47 | 1.74e-33 | 1.74e-33 |
| 1 | 2^40 | 3.07e-46 | 9.63e-35 | 1.51e-28 | 1.51e-28 |
| 1000 | 1 | 3.50e-40 | 8.26e-34 | 1.30e-27 | 1.30e-27 |
| 1000 | 2^40 | 3.50e-40 | 9.71e-32 | 1.53e-25 | 1.53e-25 |

The X20 receipts record the two successful focused compiles and their axiom audits. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 1. The next step is a consumer representation and transport that retains the actual node tag, then the indexed campaign connection and recursive validity. The requested terminal arm and satisfier remain open. Status: target not yet established.
