# RR-SALT round 112: stored candidate on the one-call game

Proved: the stored missing-label arm on the one-call nodeC experiment supplies an unseen historical label in the submitted byte candidates, with its address and answer in the same observation log. Per-window routing to an issued suffix query, terminal mass bounds, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this advances the event interface for RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt112Stored.lean:17`, model theorem:

```lean
theorem one_call_stored_candidate (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.MissingLabelSHA dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec))) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates z.2.1.1.forgery.stored
```

The event hypothesis selects the existing stored missing-label arm. It does not constrain the adversary's submissions or queries. The data, decoder, oracle and submission program are arbitrary. The proof uses the existing leaf-read log attachment, same-instance visibility and byte-candidate equivalence. It does not show that any candidate window appears in a suffix input, establish a probability bound, or identify the producer's complete view with the END experiment.

## Remaining work

The required per-window routing and its one-call satisfier remain open. The existing round 165 whole-proof counterexample does not decide individual-window routing. The terminal-arm candidate remains the round 111 result; both arms still need a shared producer-view attachment and an adaptive mass bound. The round 160 pre-sampling law alone does not establish that attachment or adaptive label blindness. Distinct sampled attempt seeds require a birthday charge in the final bound.

Items 1–3 are done at model whole-visit level; 4 is partial, 5 is done at public replay level, 6 is partial, 7 is done for the current visit-level one-call premises, 8 is partial, and 9–10 are open. The round 107 visit conversion hit the kernel memory limit; round 108 replaced it with one-step campaign equalities, and neither was rerun. Next: prove or refute per-window routing on the one-call game, then establish the terminal mass bound with the distinct-seed charge, RR_end_R3 and its size table.

## Validation

The focused X20 compile and axiom audit are in RR-SALT-ROUND112-RECEIPTS.json. Dependency objects and the round 16 path list were reused. Landing check exits 0.

Status: target not yet established.
