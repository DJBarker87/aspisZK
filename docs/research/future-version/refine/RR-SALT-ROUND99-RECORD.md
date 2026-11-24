# RR-SALT round 99: saved-stage bounds and per-call derivation inventory

Proved: each saved leaf belongs to one actual nodeC visit stage with both its leaf index and stage counter bounded, and its salt is the history-table value, with fallback, at an address in that call's finite derivation inventory. Sampler presence, campaign-wide inventory and visibility, stored-arm routing, the joint satisfier, terminal mass bounds, the END endpoint and size table remain open. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt99Bound.lean:16`, model theorem:

```lean
theorem saved_stage_joint_bounds {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (y : Yc) (mid root : State) (i : Nat),
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∈ RoundSalt82.visitStages D tape K v ∧
      l = stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K i ∧
      i < 2^18 ∧ y.s < 3 * nAttempts D tape v.history ∧ y.s < 24
```

The visit and save hypotheses select actual observations; they impose no restriction on adversarial submissions or queries. The same stage witness carries both bounds. This does not establish the derivation read or its visibility.

`AspisRRSalt99Inventory.lean:16`, model theorem:

```lean
theorem saved_salt_inventory {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (j : Fin 24) (i : Fin 262144),
      l.salt = (v.history.table (RoundSalt13.derivA D tape v.history.replies.length (j,i))).getD 0
```

The hypotheses again select an actual visit and save. This identifies a per-call inventory address, but permits the table's default zero. It does not prove that the address was sampled, is in the full campaign inventory, or is visible. There are no cryptographic assumptions or external contracts.

## Ten-item status

1–3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed events, public replay and visit consumer established; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: exact pre-sampling, saved-label consistency, same-stage bounds and per-call derivation-address membership established; sampler presence, full inventory, visibility and installed-table score remain.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion established; stored-arm routing and mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND99-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped within item 6 after the per-call inventory address. Next prove the selected sampler read is present in the visit table and visible in the run log, establish the call index bound and full inventory, then route the stored arm and construct the joint satisfier. No terminal mass bound or numerical table is claimed. Status: target not yet established.
