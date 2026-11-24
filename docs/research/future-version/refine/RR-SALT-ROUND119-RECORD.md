# RR-SALT round 119: post-read window counterexample

Proved that a one-window candidate selected after seeing a uniform label can match it with mass one. The one-call unrouted-event mass, its causal attachment, hidden-label-query mass, terminal bound, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model counterexample advances the analysis of RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt119.post_read_copy` (AspisRRSalt119Causality.lean:14) states:

```lean
(label : State) :
  Round56.SuppliedLabel (bytes label) label ∧ (bytes label).length - 31 = 1
```

`AspisRR.RoundSalt119.post_read_copy_mass` (AspisRRSalt119Causality.lean:21) states:

```lean
mean (fun label : State =>
  if Round56.SuppliedLabel (bytes label) label then (1 : ℚ) else 0) = 1
```

`AspisRR.RoundSalt119.post_read_copy_not_bounded` (AspisRRSalt119Causality.lean:30) states:

```lean
¬ mean (fun label : State =>
  if Round56.SuppliedLabel (bytes label) label then (1 : ℚ) else 0) ≤
  (1 : ℚ) / (2 : ℚ)^256
```

The first theorem has an arbitrary label parameter; the other two have no hypotheses. These are model results, not source refinements. The post-read candidate is the label's bytes, so uniformity of the label and a one-window length bound alone do not imply the fixed-window estimate. The corrected form requires an appropriate pre-read selection or blindness argument; round 118 proves a first-read bound for candidates selected from the preceding table. This counterexample does not establish an actual one-call unrouted execution or refute a bound for that event. No new game premise is asserted.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. Distinct-seed collisions still require their birthday charge. The round 107 kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is its replacement.

Stopped at the actual-game causal attachment: determine how an unrouted stored window can depend on a hidden label and account for prior exposure without restricting adversarial submissions or queries. Establish the inclusion on the one-call game, then bound hidden-label queries and terminal mass, charge seed collisions, and assemble the endpoint and size table. The focused clean X20 compile and axioms audit are in RR-SALT-ROUND119-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
