# RR-SALT round 80: rooted visit witnesses

Proved: every event at an actual nodeC installed-campaign visit lies in a rooted stage with a valid absolute-index tree, and every visit marker identifies a valid tree with matching root and root-event index. Open: the whole-visit consumer, missing-label terminal transport and mass, joint terminal satisfier, and END endpoint and complete size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

`AspisRRSalt80Marker.lean:21`:

```lean
theorem visit_event_rooted {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (hit : e ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id root K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length) ∧
      value nodeC leaf K 18 0 = root ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC leaf K 18 0 before.length)
```

`AspisRRSalt80Marker.lean:55`:

```lean
theorem visit_marker_rooted {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t height rootEvent root ∈ v.call.privateRun.events) :
    ∃ b : Round50.TreeBuild height, b.event = rootEvent ∧ b.root = root ∧
      valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b
```

The visit-membership and event-membership hypotheses select an observed visit and event. They do not constrain submissions or queries. All other arguments are arbitrary. The first result assembles stage placement, computed-root equality and validity for a single event. The second connects the marker's advertised root and index to a valid tree. Neither proves that the marker follows the root event, nor the consumer's cross-stage coverage of all leaves sharing an instance ID. Neither establishes the whole consumer, a probability bound, or a source-to-model refinement.

## Ten-item status

1. Partial: visit placement, reverse event coverage and received-answer consistency; each observed event now has a rooted valid stage.
2. Partial: marker root and index attachment; marker ordering and the whole-visit consumer remain.
3. Partial: stage consumer and rooted visit witnesses; global leaf and node coverage remain.
4. Partial: offset-aware installation and public replay; whole-visit consumer attachment remains.
5. Done at the public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and both axiom audits are recorded in RR-SALT-ROUND80-RECEIPTS.json. Dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped within the whole-visit consumer assembly, before its cross-stage coverage and marker ordering. Next establish uniqueness of stage instance IDs across the constructed stage list, relate absolute event positions to marker positions, and complete the consumer; then transport the terminal missing-label event to the parameterised verifier. No new END size table is claimed. Status: target not yet established.
