# RR-SALT round 122: chosen-address queries in the one-call game

Proved that an arbitrary chosen address and its oracle answer appear in a submission view while the installed one-call terminal experiment has an honest visit. Actual hidden-label exposure or absence, its conditional law, the terminal mass bounds, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model result advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt122.one_call_queries_address` (AspisRRSalt122Exposure.lean:18):

```lean
(D : R3Data) (tape : RTape) (dec : LiteralByteProtocol.Decoder)
(K : Bytes → State) (address : Bytes) (input : Input) :
  let Pr : Program Bytes State Input := .ask address (fun _ => .done input)
  address ∈ (submissionView K Pr).map Prod.fst ∧
  K address ∈ (submissionView K Pr).map Prod.snd ∧
  (run K (genI nodeC D tape (RoundSalt107.campaign Pr) dec)).2.2.2 ≠ []
```

There are no hypotheses. All arguments are arbitrary; the constructed submission asks the selected address. This model theorem refutes a blanket claim that the existence of the one-call visit excludes a chosen key from the submission view. It does not establish that the chosen address is a terminal hidden label's address or that its answer is a hidden label, and it is not a source refinement. The remaining question is whether an actual terminal witness can coincide with such an exposure, or whether exposure must be charged as an event.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. The distinct-seed collision still needs a birthday charge. Round 107's kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is its replacement.

Stopped before actual hidden-label absence or an actual hidden-label exposure finding. Next connect a saved label's address and same-instance visibility to the one-call submission view, treating query exposure as an event if needed, and establish the conditional law. The focused X20 compile and axioms audit are in RR-SALT-ROUND122-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
