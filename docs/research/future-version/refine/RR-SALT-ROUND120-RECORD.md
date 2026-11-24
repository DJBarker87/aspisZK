# RR-SALT round 120: submission view and visibility distinction

Proved that the fixed one-call submission program's query-and-answer view determines its submission, and that same-instance non-visibility alone does not exclude an oracle answer from such a view. The latter is a structural counterexample, not an exposure in the installed one-call game. The actual-game absence or exposure, conditional distribution, terminal mass, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model results advance RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt120.submissionView` (AspisRRSalt120View.lean:17) is `(eval K Pr).1`, the ordered query-and-answer transcript of the fixed submission program. Round 107's one-call continuation discards the honest reply. This definition does not assert that the transcript excludes a particular label.

`AspisRR.RoundSalt120.submission_fixed` (AspisRRSalt120View.lean:21):

```lean
(Pr : Program Bytes State Input) (K L : Bytes → State)
(same : submissionView K Pr = submissionView L Pr) :
(eval K Pr).2 = (eval L Pr).2
```

The only hypothesis is equality of the two views; this is a deterministic comparison, not a new game premise. It proves equality of submissions under equal views and does not establish the distribution of a hidden label given the view.

`AspisRR.RoundSalt120.shown_absence_does_not_exclude_query` (AspisRRSalt120View.lean:38):

```lean
(id : CommitmentId) (K : Bytes → State) (address : Bytes) (input : Input) :
K address ∉ Round132.shownFor [] id ∧
  K address ∈ (submissionView K (.ask address (fun _ => .done input))).map Prod.snd
```

There are no hypotheses. The empty invocation list is a structural witness: same-instance non-visibility alone cannot exclude a label from arbitrary query answers. It is not a counterexample involving a saved hidden label or an actual one-call visit. The corrected inference requires a separate account of oracle-answer exposure.

`AspisRR.RoundSalt120.fixed_view_windows` (AspisRRSalt120View.lean:49):

```lean
{V : Type} (choose : V → Bytes) (view : V) (B : Nat) :
mean (fun labels : Fin B → State =>
  if ∃ i, Round56.SuppliedLabel (choose view) (labels i) then (1:ℚ) else 0) ≤
  (((choose view).length - 31 : Nat) : ℚ) * B / (2:ℚ)^256
```

There are no hypotheses. This restates round 117 for a fixed view and independent uniform labels. It does not prove the conditional law of actual labels in the game. All three results are model theorems, not source refinements.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. Distinct-seed collisions still require their birthday charge. Round 107's kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is its replacement.

Stopped before proving the actual one-call view's hidden-label absence or an actual exposure. Next relate the saved label and its derivation to the query transcript, separately charge any exposure event, and prove the conditional law needed to apply the fixed-window estimate. Then bound the hidden-label-query and terminal masses, charge seed collisions, and assemble the endpoint and size table. The focused X20 compile and axioms audit are in RR-SALT-ROUND120-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
