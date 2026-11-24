# RR-SALT round 116: missing-label mass split

Proved a union bound for the nodeC missing-label event on the original lazy END experiment, separating actual terminal hidden-label queries and the unrouted stored-window event. Their individual masses, the terminal bound, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt116.TerminalQuery` (AspisRRSalt116Mass.lean:16) is the existential same-instance hidden-label-query event on the actual terminal verifier inputs. `AspisRR.RoundSalt116.missing_mass_split` (AspisRRSalt116Mass.lean:23) has the full statement:

```lean
(T : Trace SRun (Outcome × Bool)) (dec : LiteralByteProtocol.Decoder) :
  Round154.mass T (RoundSalt94.missingLabel nodeC dec) ≤
    Round154.mass T (TerminalQuery dec) +
      Round154.mass T (RoundSalt115.Unrouted dec)
```

The trace and decoder are arbitrary; there are no hypotheses and no restrictions on adversary submissions or queries. The theorem applies to the round 107 one-call experiment as an instance, with no new premise. It is a model-level integration of round 115's pointwise split, not a source refinement or a numerical bound on either summand. In particular it does not establish impossibility or a useful upper bound for the unrouted event.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. The injective-seed condition used by pre-sampling still needs its birthday charge in the endpoint. Round 160's salt law supplies an exact pre-sampling law, but does not alone prove the label-window ownership, visibility and adaptive selection attachments required for a terminal mass bound.

Stopped at the first unresolved requested step: deciding or quantitatively bounding the unrouted event on the one-call game. Next prove that bound without restricting submissions or queries, then the hidden-label-query bound, birthday charge and endpoint. The round 107 memory failure and its one-step replacement remain recorded in rounds 107–108; neither was rerun.

Validation: the clean X20 compile, source hash, revision, resource data and axioms are in RR-SALT-ROUND116-RECEIPTS.json. Earlier objects were reused. Landing check exits 0.

Status: target not yet established.
