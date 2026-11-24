# RR-SALT round 68: parameterised terminal replay, partial

Proved: the terminal decision accepts a node-address function, agrees with the existing decision at the old 0x12 address and with the RR-KS separated decision at nodeC. The installed and plain campaigns replay with that same decision. Visit caches agree with the complete oracle, and a constructed nodeC stage at such a visit satisfies the existing stage consumer. Both nodeC child labels occur as literal windows in the node address. Open: identification of installed events with that constructed stage, the nodeC terminal event and its quantitative bound, the joint satisfier, RR_end_R3 and its size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt68Terminal.lean:15` defines `terminal node` as the round 14 KS decision applied to `fun c => node (c 0) (c 1)`. The following statements have no propositional hypotheses:

```lean
theorem terminal_old : terminal (nodeAddrT 0x12) = AspisR33.dV_aspisR33

theorem terminal_nodeC : terminal nodeC = RoundKS14.decision RoundKS14.separatedNode

theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genI node D tape C dec)).1, (run K (genI node D tape C dec)).2.1) =
    ((run K (genPlain node D tape C dec)).1, (run K (genPlain node D tape C dec)).2.1)
```

`terminal_old` is at line 18, `terminal_nodeC` at line 24, and `campaign_replay` at line 39. `genI` installs the round 66 call code and `genPlain` uses the round 61 plain call code; both use `terminal node`. Replay preserves ordered reads and the public outcome for every complete oracle and adaptive campaign, not private event lists.

`AspisRRSalt68Visit.lean:16`, `old_installed`, has no propositional hypotheses:

```lean
theorem old_installed {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    genI (nodeAddrT 0x12) D tape C dec = genR3I (nodeAddrT 0x12) D tape C dec
```

`visit_agree` at line 21 and `visit_stage` at line 31:

```lean
theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table

theorem visit_stage {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State) (x : Public) :
    let root := (eval K (program nodeC (addrC D tape v.history m y c) 18 0)).2
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K 18)
```

The only proposition `hv` identifies a visit; it does not constrain adversary submissions or queries. `visit_stage` concerns a constructed stage and does not identify installed events.

`AspisRRSalt68Window.lean:14` gives the literal window fact, with no propositional hypotheses:

```lean
theorem nodeC_contains (children : Children) (slot : Fin 2) :
    Round56.SuppliedLabel (nodeC (children 0) (children 1)) (children slot)
```

The offsets are 1 and 34. This is not a proof that an accepted verifier execution issued either parent input.

## Ten-item list

1. Partial: received labels at constructed stages; installed-event identification remains open.
2. Partial: all-height constructed stage validity and actual visit cache agreement; identification remains open.
3. Partial: constructed stage consumer at nodeC; actual installed-event coverage and terminal predicates remain open.
4. Partial: installed campaign with nodeC terminal; identify its installed events with the valid stage construction.
5. Done for public replay at arbitrary node addresses, including nodeC and its corresponding terminal; private events are not equated.
6. Open: same-instance inventory and visibility, factored `saved_exactR3`, and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: both missing-label arms, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

Round 64's `terminal` explicitly replays `dV_aspisR33`, so the existing `MissingLabelSHA2` terminal arm and round 133 inclusion do not establish the corresponding nodeC claim. The new literal-window lemma is a local ingredient; an accepted-path and event transport for the parameterised decision remains necessary. Round 17's pre-sampling also remains to be attached to the new campaign and the installed score. No endpoint or size table is claimed.

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements, path list and axiom audits are in RR-SALT-ROUND68-RECEIPTS.json. Existing dependency objects were reused. A development compile of the visit theorem failed at the heartbeat limit when applying an old-verifier specialisation; the successful proof uses its decision-generic predecessor. Landing check exits 0.

Stopped after the nodeC literal-window ingredient: identify the installed stage events, then prove the nodeC accepted-path and terminal event transport before the inventory, satisfier and quantitative bounds. Status: target not yet established.
