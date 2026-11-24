# RR-SALT round 46: address-parameterized stage reads, partial

Proved: an address-function-parameterized tree program, value, structured events and node-read interpretation; old-format specialization; exact stage read replay and cache agreement at nodeC. Open: parameterizing the full consumer execution and terminal predicates, the indexed campaign, terminal satisfier and bound, RR_end_R3 and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Remaining obligations

1. Partial: nodeC stage reads and agreeing-cache replay are established. Connect them to the actual indexed campaign and received answers.
2. Partial: old event projection is recovered. Parameterize the consumer execution, indexed build and recursive validity at nodeC.
3. Open: marker placement and full consumer validity and coverage including saves at nodeC.
4. Open: construct genR3I using the generalized indexed tree and actual family and attempt salt.
5. Open: stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Open: saved-leaf inventory, same-instance label and publication visibility for that run.
7. Open: joint terminal-arm satisfier for all branches without restricting adversary submissions or queries.
8. Open: instantiate label-window transport and terminal_mass_window, including exceptional branches and query budget.
9. Open: compose END obligations, stored arm, freshness and collision charges into RR_end_R3.
10. Open: derive the requested size table from the established END bound.

## Statements and scope

The following are the complete statements. All are model theorems. All quantified data are arbitrary; the only explicit hypothesis is `agree`, cache agreement with the complete oracle. It is the precondition of the cache replay result, not a restriction on adversary submissions or queries. The consumer's existing erasure and terminal predicates still use the old address; `eventReads` generalizes its read interpretation only. No full consumer equivalence or terminal event satisfiability follows.

`AspisRRSalt46Grammar.lean:40`:

```lean
theorem old_value (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State) (n i : Nat) :
    value (nodeAddrT tag) leaf K n i = treeValue tag leaf K n i
```

`AspisRRSalt46Grammar.lean:46`:

```lean
theorem old_program (tag : Fin 256) (addr : Nat → Bytes) (n i : Nat) :
    program (nodeAddrT tag) addr n i = stageProgram tag addr n i
```

`AspisRRSalt46Grammar.lean:52`:

```lean
theorem old_eventReads (x : Public) (e : SEvent) :
    eventReads Fixed.nodeAddress x e = allReads x e.erase
```

`AspisRRSalt46Grammar.lean:56`:

```lean
theorem replay (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) (x : Public) :
    eval K (program node (fun j => (leaf j).address) n i) =
      ((events node family id leaf K n i off).flatMap (eventReads node x), value node leaf K n i)
```

`AspisRRSalt46Stage.lean:16`:

```lean
theorem old_events (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf)
    (K : Bytes → State) (n i off : Nat) :
    events (nodeAddrT 0x12) family id leaf K n i off =
      (treeEvents 0x12 family id leaf K n i off).filterMap TreeEvent.toDefault
```

`AspisRRSalt46Stage.lean:27`:

```lean
theorem stage_replay_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) :
    eval K (program nodeC (addrC D tape h m y c) n i) =
      ((events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap
        (eventReads nodeC x), value nodeC (stageLeaf D tape h m y c id root K) K n i)
```

`AspisRRSalt46Stage.lean:39`:

```lean
theorem stage_reads_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) :
    ∀ av ∈ (events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap
      (eventReads nodeC x), av.2 = K av.1
```

`AspisRRSalt46Stage.lean:48`:

```lean
theorem stage_cache_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) (s : Acc)
    (agree : TableAgrees K s.table) :
    let reads := (events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap (eventReads nodeC x)
    TableAgrees K (reads.foldl readOne s).table ∧ (reads.foldl readOne s).log = s.log ++ reads
```

The `nodeC` definition is `[0x12] ++ bytes l ++ [0xFF] ++ bytes r`. `old_events` equates the old projected tree event list to the new structured list. The replay statements concern the newly defined program; they do not show equality to genR3, whose tree still has the old address format. The existing stage leaf metadata and address results are reused unchanged.

## Validation and handoff

The two focused X20 compiles and their axiom outputs are in RR-SALT-ROUND46-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

The complete END bound is not established, so the requested table cannot be derived. Stopped within the address-function parameterization: extend the execution and terminal consumer semantics to nodeC, prove their old specialization, and then establish the marker-bearing indexed campaign and terminal satisfier. No terminal-arm result is claimed. Status: target not yet established.
