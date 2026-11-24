# RR-SALT round 48: address-parameterized structured consumer, partial

Proved: structured-event cached replay, indexed tree validity, and the enclosing commit and tree predicates accept a node-address function and specialize to the existing consumer at the old address. Open: the nodeC terminal arm, the indexed campaign and its replay, terminal satisfier and bound, RR_end_R3, and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Remaining obligations

1. Partial: nodeC stage reads and agreeing-cache replay are established in round 46; connection to the indexed campaign and received answers remains open.
2. Partial: recursive indexed validity is parameterized here and specializes to the old predicate; validity of the generated nodeC candidate remains open.
3. Partial: the enclosing marker and coverage predicate is parameterized here; its nodeC instance remains open.
4. Open: construct genR3I using the generalized indexed tree and actual family and attempt salt.
5. Open: stage and campaign erased-program, oracle-log and public-output replay equivalence at nodeC.
6. Open: saved-leaf inventory, same-instance label and publication visibility for that run.
7. Open: joint terminal-arm satisfier for all branches without restricting adversary submissions or queries.
8. Open: instantiate label-window transport and terminal_mass_window, including exceptional branches and query budget.
9. Open: compose END obligations, stored arm, freshness and collision charges into RR_end_R3.
10. Open: derive the requested size table from the established END bound.

## Statements and scope

All the following are model theorems, with arbitrary quantified inputs and no additional hypotheses. The new `step` changes the address for structured `buildNode` events; ordinary events retain their existing semantics, including ordinary node queries. In particular, no transport for the downstream terminal consumer or arbitrary ordinary node queries is claimed. `receivedAt` replays every earlier structured event with cache and opening behavior intact. The original event data and indices are retained.

`AspisRRSalt48Consumer.lean:18` (step), `:22` (fold), `:33` (received answer), and `:53` (validity):

```lean
theorem step_old (x : Public) (s : Acc) (e : SEvent) :
    step Fixed.nodeAddress x s e = e.erase.foldl (PVSim.Round23.step x) s

theorem fold_old (x : Public) (es : List SEvent) (s : Acc) :
    es.foldl (step Fixed.nodeAddress x) s =
      (es.flatMap SEvent.erase).foldl (PVSim.Round23.step x) s

theorem receivedAt_old (x : Public) (h : History) (r : SRun) (j : Nat)
    (address : Bytes) (fallback : State) :
    receivedAt Fixed.nodeAddress x h r j address fallback =
      Round50.receivedAt x h r j address fallback

theorem valid_old (x : Public) (h : History) (r : SRun) (id : CommitmentId)
    (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    valid Fixed.nodeAddress x h r id t root i b ↔ b.valid x h r id t root i
```

`AspisRRSalt48WellFormed.lean:14` (execution), `:23` (commit), and `:44` (tree):

```lean
theorem execute_old (x : Public) (h : History) (r : SRun) :
    execute Fixed.nodeAddress x h r = PVSim.Round23.execute x h r.erase

theorem commit_old (x : Public) (h : History) (r : SRun) :
    WellFormedCommit Fixed.nodeAddress x h r ↔ Round49.WellFormedCommit x h r

theorem tree_old (x : Public) (h : History) (r : SRun) :
    WellFormedTree Fixed.nodeAddress x h r ↔ Round50.WellFormedTree x h r
```

These equivalences do not establish that the parameterized predicates hold for any particular campaign, nor that the terminal event is inhabited. They impose no conditions on adversary queries or submissions. Round 160's salt-log law presamples derivation addresses under its inventory premise; it does not by itself supply the nodeC execution and visibility transport required here.

## Validation and handoff

The focused X20 compiles and axiom outputs are in RR-SALT-ROUND48-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped within step (1): the downstream consumer, including ordinary node query interpretation and terminal predicates, has not been transported. Next connect the parameterized structured replay and indexed build at nodeC, prove generated-tree validity and marker coverage, then propagate the address function through the terminal consumer. No terminal-arm result or size table is claimed. Status: target not yet established.
