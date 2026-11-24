# RR-SALT round 107: named one-call terminal visit

Proved: a named one-call game with an unrestricted submission has a visit, and that visit persists through the nodeC terminal experiment. These are model results. The connection of this named expression to the installed campaign's visit list, and hence the joint satisfier, remain open. Stored-byte routing, the tree-coordinate match, FreshSaltInventory, terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt107Joint.lean:15` defines `campaign Pr` as one honest call followed by the submission program `Pr`. `AspisRRSalt107Joint.lean:18` names the corresponding operational `game` using the nodeC installed call. The submission and all oracle answers remain arbitrary.

`AspisRRSalt107Joint.lean:23`, model theorem:

```lean
theorem game_has_visit (D : R3Data) (tape : RTape) (K : Bytes → State)
    (Pr : Program Bytes State Input) : (run K (game D tape Pr)).2.2.2 ≠ []
```

`AspisRRSalt107Joint.lean:28`, model theorem:

```lean
theorem terminal_has_visit (D : R3Data) (tape : RTape)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (Pr : Program Bytes State Input) :
    (run K (VisitTrace.experiment dec (terminal nodeC) (game D tape Pr))).2.2.2 ≠ []
```

Neither theorem has a proposition hypothesis. Both reuse round 106's general operational results; neither proves the installed campaign equality or establishes that the visit satisfies the consumer premises. The concrete seed injectivity and visit-selected stage, cache and consumer facts remain separate round 106 results. The sampled-seed collision still requires the existing birthday charge.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94. 4. Partial: installed events, replay and visit consumer; downstream attachment remains. 5. Done at public replay level in round 74. 6. Partial: the saved salt's installed coordinate is known; tree match and inventory remain. 7. Partial: named one-call terminal visit, distinct fixture seeds, and selected-visit facts; the joint installed instance remains open. 8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain. 9. Open: RR_end_R3. 10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND107-RECEIPTS.json; earlier dependency objects and the round 16 path-list file were reused. Landing check exits 0.

A direct conversion between the named terminal game and the installed visit expression exceeded the kernel memory limit; no larger cap was tried. The next step is to isolate a small characteristic equality for the campaign-to-game expansion without reducing the height-18 computation, and combine it with round 106's seed and visit-stage facts. Stored-byte routing is also open; the generic routing claim has the earlier counterexample recorded in round 105. Status: target not yet established.
