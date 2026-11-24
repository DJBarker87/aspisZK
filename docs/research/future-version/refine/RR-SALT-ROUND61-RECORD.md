# RR-SALT round 61: address-parameterised campaign, partial

Proved: a node-address-parameterised campaign specialises exactly to genR3 at the old address; all its campaign-visit caches agree with the oracle. At nodeC the tree-program result equals the stage grammar root, and a stage constructed at a visit with that root satisfies the whole-tree consumer. Open: indexed event installation by the campaign itself, campaign replay and the terminal predicates. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: campaign visit cache agreement for the parameterised campaign; actual indexed labels open.
2. Partial: all-height stage validity from round 53; actual campaign instance open.
3. Partial: a constructed stage at a nodeC visit satisfies the consumer using the actual tree-program result; its installation in the campaign is open.
4. Partial: node-address campaign defined and old campaign recovered; genR3I with indexed events open.
5. Partial: stage replay and old campaign equality; indexed campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt61Campaign.lean:33`:

```lean
theorem chain_old (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (k : Nat) (y : Yc) :
    chain (nodeAddrT D.tag) D tape x h k y =
      chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
        updC (finC D tape x h) k y
```

`AspisRRSalt61Campaign.lean:43`:

```lean
theorem campaign_old {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    genR3Node (nodeAddrT D.tag) D tape C dec = genR3 D tape C dec
```

`AspisRRSalt61Campaign.lean:52`:

```lean
theorem captured_root (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (seed : State) (K : Bytes → State) (x : Public) :
    (eval K (program nodeC (addrC D tape h m y c) 18 0)).2 =
      value nodeC (stageLeaf D tape h m y c id seed K) K 18 0
```

`AspisRRSalt61Visit.lean:16`:

```lean
theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3Node node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table
```

`AspisRRSalt61Visit.lean:25`:

```lean
theorem visit_captured_root_stage {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3Node nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State) (x : Public) :
    let root := (eval K (program nodeC (addrC D tape v.history m y c) 18 0)).2
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K 18)
```

The universally quantified data, campaign, decoder and oracle are arbitrary. The membership premise `hv` identifies an actual visit; it does not constrain adversary submissions or queries. The extra `seed` is used to specify a stage leaf whose computed value is independent of root metadata. The final theorem constructs a stage using the captured tree-program root; it does not prove that the run records that stage or its marker. No terminal event or probability bound follows from this result.

## Validation and handoff

Focused X20 compiles and axiom audits are recorded in RR-SALT-ROUND61-RECEIPTS.json; the search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 4 after defining the uninstrumented node-address campaign and proving the two facts for a constructed stage at its visits. Next define its indexed event-producing execution, prove that it installs the stage events and root and preserves the uninstrumented campaign's reads and output, then connect the downstream consumer and terminal arm. The installed-table score equality, inventory, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
