# RR-SALT round 109: same-stage pre-sampled coordinate

Proved: a saved leaf in an actual installed nodeC visit belongs to a completed stage whose stage counter, tree family, call and leaf position identify the exact pre-sampled salt. This is a model theorem. Stored-byte routing, terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt109Stage.lean:20`, model theorem:

```lean
theorem saved_stage_presampled {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    let K := complete (Round102.install (derivAddress D seeds) values emptyTable) H
    ∃ (m : Fin n) (j : Fin 24) (i : Fin 262144) (y : Yc) (mid root : State),
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∈
            RoundSalt82.visitStages D (tapeOf seeds) K v ∧
      l = stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K i.val ∧
      j.val = y.s ∧ m.val = v.history.replies.length ∧
      t = famT (j.val % 3) ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i)))
```

The inputs D, C, decoder, oracle completion and values are arbitrary. `hv` selects an actual visit and `saved` selects a saved leaf; neither constrains the adversary. `distinct` is seed injectivity, needed for pre-sampling; in the sampled experiment its failure must be charged by the seed birthday term. This establishes a shared stage witness and its indexed installed value; it does not establish the stored-byte routing or a missing-label mass bound. Round 102 already established FreshSaltInventory and the duplicate target, conditional on distinct seeds; this theorem joins the separate stage and pre-sampling results. Round 108 established the one-call joint satisfier, not the general sampled-seed probability claim.

## Ten-item status

1–3. Done at model whole-visit consumer level. 4. Partial: installed events, replay and visit consumer; downstream attachment remains. 5. Done at public replay level. 6. Partial: same-stage logical coordinate and pre-sampled value now joined; sampled seed collision accounting and downstream assembly remain. 7. Done for the one-call model satisfier in round 108. 8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain. 9. Open: RR_end_R3. 10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND109-RECEIPTS.json; existing dependency objects and the round 16 path-list file were reused. The initial launcher attempt exited 127 because the Lean executable was not on the shell path; the successful attempt used the pinned toolchain executable. Landing check exits 0.

The round 107 direct visit conversion exceeded the kernel memory limit; round 108 replaced it with one-step characteristic equalities and congruence without reducing the height-18 construction. No new limit was raised. Next: establish whether stored bytes are actually issued on the relevant suffix without restricting submissions or queries, then connect the terminal mass and END assembly. Status: target not yet established.
