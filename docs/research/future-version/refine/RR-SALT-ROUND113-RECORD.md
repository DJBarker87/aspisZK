# RR-SALT round 113: stored-window criterion

Proved: an exact criterion for a label to occur in an issued input and a one-call stored-witness split into routed and unrouted cases. The unrouted case has not been excluded, so stored-window routing, terminal mass bounds, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this advances the event interface for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt113Window.lean:16`, model theorem, full statement:

```lean
theorem issued_candidate_iff (label : State) (reads : List (Bytes × State)) :
    (∃ input answer, (input, answer) ∈ reads ∧
      label ∈ Round153.byteCandidates input) ↔
    bytes label ∈ reads.flatMap (fun r => Round125.windows r.1)
```

This holds for arbitrary label and read list; it identifies all overlapping 32-byte windows of all inputs. It does not establish that a stored window appears in that list.

`AspisRRSalt113Window.lean:32`, model theorem, full statement:

```lean
theorem one_call_stored_window_split (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) (reads : List (Bytes × State))
    (arm : Round56.MissingLabelSHA dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec))) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates z.2.1.1.forgery.stored ∧
      ((∃ input answer, (input,answer) ∈ reads ∧ label ∈ Round153.byteCandidates input) ∨
       bytes label ∉ reads.flatMap (fun r => Round125.windows r.1))
```

The sole event hypothesis selects the existing stored missing-label arm. The data, decoder, oracle, submission program and read list are arbitrary. In particular the split applies to the actual suffix list, but its second disjunct has not been ruled out. No premise constrains adversary submissions or queries. This is a model result, not source refinement or a mass bound. No new satisfier premise is added.

## Remaining work

Items 1–3 are done at model whole-visit level; 4 is partial, 5 is done at public replay level, 6 is partial, 7 is done for the current visit-level one-call premises, 8 is partial, and 9–10 are open. The round 107 visit conversion hit the kernel memory limit; round 108 replaced it with one-step campaign equalities. Neither was rerun. The distinct-seed event still needs a birthday charge.

Next establish or refute per-window routing on the one-call game by addressing the unrouted disjunct, without restricting submissions or queries. Then attach the label inventory and view to the END producer, prove adaptive terminal mass bounds including the distinct-seed charge, and derive RR_end_R3 and the requested size table. The round 160 pre-sampling law by itself does not prove this attachment.

## Validation

The focused X20 compile and axiom audit are in RR-SALT-ROUND113-RECEIPTS.json. Dependency objects and the round 16 path list were reused. Landing check exits 0.

Status: target not yet established.
