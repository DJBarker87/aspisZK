# RR-SALT round 121: submission-view oracle invariance

Proved that agreement of two oracles on the keys queried by the fixed submission program preserves its complete evaluation, including its query-and-answer view and output. The actual one-call hidden-label absence or exposure, conditional law, terminal masses, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model lemma advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt121.eval_eq_of_agree_on_view` (AspisRRSalt121View.lean:15):

```lean
(Pr : Program Bytes State Input) (K L : Bytes → State)
(agree : ∀ a, a ∈ (submissionView K Pr).map Prod.fst → K a = L a) :
  eval K Pr = eval L Pr
```

`AspisRR.RoundSalt121.view_eq_of_agree_on_view` (AspisRRSalt121View.lean:35):

```lean
(Pr : Program Bytes State Input) (K L : Bytes → State)
(agree : ∀ a, a ∈ (submissionView K Pr).map Prod.fst → K a = L a) :
  submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2
```

The sole hypothesis compares oracle answers at the keys queried in the first evaluation. It does not constrain the submission program or its queries. The statements hold for every program and pair of agreeing oracles; they do not establish that a saved label's address is unqueried, that the label is absent from answers at other addresses, or its conditional distribution. Both are model theorems, not source refinements.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. Distinct-seed collisions still require their birthday charge. The round 107 kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality remains its replacement.

Stopped before the actual one-call absence or exposure finding. Next relate the saved label and its derivation to the submission transcript, account for answer aliases, and establish the conditional law needed for the fixed-window estimate. Then bound the hidden-label-query and terminal masses, charge seed collisions, and assemble the endpoint and size table. The focused X20 compile and axioms audit are in RR-SALT-ROUND121-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
