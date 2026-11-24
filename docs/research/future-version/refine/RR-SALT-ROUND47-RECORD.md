# RR-SALT round 47: address-parameterized indexed candidate, partial

Proved: the indexed tree candidate takes a node-address function, specializes to the earlier candidate at the old address, and has the expected root and event index. Open: parameterizing the consumer's cached execution and terminal predicates, the indexed campaign, terminal satisfier and bound, RR_end_R3 and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Remaining obligations

1. Partial: round 46 establishes nodeC stage reads and agreeing-cache replay; their connection to the indexed campaign remains open.
2. Partial: the indexed build now accepts nodeC; recursive consumer validity and the consumer's address-parameterized execution remain open.
3. Open: marker placement and full consumer validity and coverage including saves at nodeC.
4. Open: construct genR3I using the generalized indexed tree and actual family and attempt salt.
5. Open: stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Open: saved-leaf inventory, same-instance label and publication visibility for that run.
7. Open: joint terminal-arm satisfier for all branches without restricting adversary submissions or queries.
8. Open: instantiate label-window transport and terminal_mass_window, including exceptional branches and query budget.
9. Open: compose END obligations, stored arm, freshness and collision charges into RR_end_R3.
10. Open: derive the requested size table from the established END bound.

## Statements and scope

All quantified inputs are arbitrary. The only explicit hypothesis, `labels`, says each candidate leaf's recorded label equals the oracle answer at its address; it is a structural consistency condition, not a restriction on adversary submissions or queries. These are model theorems. The construction uses round 46's `nodeC`, whose input is `0x12 || l || 0xFF || r`, and applies equally to arbitrary node functions. The old consumer's `receivedAt` still uses fixed erasure, so these statements do not establish the parameterized consumer or its terminal event.

`AspisRRSalt47Build.lean:25`:

```lean
theorem build_old (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State)
    (n i off : Nat) : build (nodeAddrT tag) leaf K n i off =
      RoundSalt40.stageBuild tag leaf K n i off
```

`AspisRRSalt47Build.lean:32`:

```lean
theorem build_event (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (n i off : Nat) : (build node leaf K n i off).event = off + cellCount n - 1
```

`AspisRRSalt47Build.lean:41`:

```lean
theorem build_root (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (n i off : Nat) : (build node leaf K n i off).root = value node leaf K n i
```

## Validation and handoff

The focused X20 compile and axiom outputs are in RR-SALT-ROUND47-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

The complete END bound is not established, so the requested table cannot be derived. Stopped within step (1), before parameterizing the cached consumer semantics: its fixed node-event erasure must be replaced consistently in the execution and validity predicates, with an old-address specialization proved, before the nodeC terminal arm can be stated. No terminal-arm result is claimed. Status: target not yet established.
