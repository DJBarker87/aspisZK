# RR-SALT round 66: installed campaign, partial

Proved: the address-parameterised installed campaign is defined, its visit caches agree with the complete oracle, and a constructed nodeC stage at any such visit satisfies the whole-tree consumer. Open: campaign-wide replay, identification of the constructed stage with the events actually installed, downstream terminal predicates, the joint satisfier, the terminal bound, RR_end_R3 and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Definitions and statements

`AspisRRSalt66Campaign.lean:16` defines `callCodeI` using round 65's `installedCall` at height 18 and the same attempt count and initial state as the existing campaign. `genR3I` at line 20 uses this code in the address-parameterised campaign and includes the existing terminal verifier. The definition alone does not establish public replay or consumer validity of the installed events.

`AspisRRSalt66Campaign.lean:26`:

```lean
theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3I node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table
```

The sole proposition `hv` identifies an actual visit, not a restriction on submissions or queries. This is cache agreement, not campaign replay.

`AspisRRSalt66Campaign.lean:34`:

```lean
theorem visit_captured_root_stage {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3I nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State) (x : Public) :
    let root := (eval K (program nodeC (addrC D tape v.history m y c) 18 0)).2
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K 18)
```

The sole proposition `hv` identifies a visit. The stage is constructed from the visit history and arbitrary stage parameters; the theorem does not identify it with a stage actually installed in the visit. It uses the previously established stage theorem and the new cache agreement. No hypothesis restricts the adversary.

## Ten-item list

1. Partial: online labels use received answers; campaign-wide consistency remains open.
2. Partial: stage validity and installed-campaign visit cache agreement; actual installed stages not yet identified.
3. Partial: a constructed nodeC stage is valid at installed-campaign visits; actual-event coverage and terminal predicates remain open.
4. Partial: `genR3I` is defined with installed calls; event identification remains open.
5. Partial: round 65 proves one-call replay; campaign-wide submissions and answers replay remains open.
6. Open: same-instance inventory and visibility, including factored `saved_exactR3` and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: both missing-label arms, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND66-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Two development attempts at a specialised one-call comparison timed out in elaboration; no campaign replay was derived. Landing check exits 0.

Stopped at item 5: prove the public campaign replay by induction over submissions using round 65's installed-call replay, then identify installed nodeC stages and establish their consumer and terminal predicates. The score equality, inventory, satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
