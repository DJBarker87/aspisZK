# RR-SALT round 115: actual terminal-read split

Proved a pointwise nodeC missing-label inclusion into an actual terminal hidden-label query or an explicit unrouted stored-window event. The latter's occurrence on the one-call game and its mass remain open; no counterexample or routing theorem is claimed. Terminal mass bounds, the distinct-seed birthday charge in the endpoint, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15, needed for obligation 13; neither is closed here.

## Result

`AspisRR.RoundSalt115.Unrouted` (AspisRRSalt115Terminal.lean:16) is the event that an owning historical label, not shown for the same instance, occurs in the submitted stored bytes but in no actual nodeC terminal verifier input. It is an over-approximation of the unrouted stored arm: it does not retain the parsed-candidate or completed-instance conditions. It is an event to be charged, not a premise on submissions or queries.

`AspisRR.RoundSalt115.missing_split` (AspisRRSalt115Terminal.lean:25) has the full statement:

```lean
(dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
(missing : RoundSalt94.missingLabel nodeC dec z) :
  (∃ id, Round133.HiddenLabelQuery (RoundSalt95.terminalReads dec z)
    (fun _ => Round133.honestFor z id)
    (fun _ => Round132.shownFor z.2.2.2 id)) ∨ Unrouted dec z
```

The sole hypothesis selects the missing-label event being bounded; `dec` and `z` are arbitrary. The theorem handles both arms on the same observation, and applies in particular to the one-call game of round 107 without a new game premise. It strengthens round 113's arbitrary-read-list split by using the actual nodeC terminal replay and retaining same-instance owning inventory. The terminal-preimage case reuses round 95. It establishes neither an adaptive mass bound nor occurrence or impossibility of `Unrouted`, and is a model theorem, not a source refinement.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. The birthday charge for sampled seed collisions remains owed. No new constraint on adversary submissions or queries is introduced.

Next decide the actual one-call unrouted case by proof or compiled counterexample; if real, bound its mass as an event. Then attach the terminal producer to the END experiment, charge seed collisions, and derive the endpoint and size table. The round 107 memory failure and its one-step replacement remain recorded in rounds 107–108; neither was rerun.

## Validation

The clean compile and its resource and axioms evidence are in RR-SALT-ROUND115-RECEIPTS.json. The first attempt failed on missing index type annotations; the source was corrected before the clean compile. Earlier results are reused, not replayed. Landing check exits 0.

Status: target not yet established.
