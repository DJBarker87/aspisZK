# RR-SALT round 114: stored-window routing remains open

No new theorem or counterexample was established in this round. The one-call unrouted stored-witness case remains undecided. Terminal mass bounds, the distinct-seed birthday charge in the endpoint, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: the attempted routing advances RR obligation 15, needed for obligation 13; neither is closed here.

## Findings and handoff

Round 113's `one_call_stored_window_split` gives a witness that is either present in an issued input or absent from every window in the chosen read list. The latter disjunct is not a counterexample to routing until a witness and the actual suffix are constructed together on the one-call experiment. The theorem's arbitrary read-list argument cannot by itself establish such a counterexample. Conversely, the supplied-byte condition in `Round56.MissingAt` does not itself identify a suffix read, so it cannot by itself establish routing.

Round 95's `semantic_preimage_included` handles the separate terminal-preimage arm at nodeC by producing an actual verifier read. Round 110's `joint_inventory` supplies the existing one-call visit and fresh-salt inventory premises for arbitrary submission programs and concrete distinct seeds. These results are reused, not newly proved here; they do not discharge the stored arm. Round 160's `salt_log_law` pre-samples fixed injective derivation addresses for an arbitrary END score, but does not alone identify the stored-window event with the producer's issued-input event.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for the current one-call premises, item 8 is partial, and items 9–10 are open. The birthday charge for sampled distinct seeds remains owed. The round 107 conversion failure and its one-step replacement are recorded in rounds 107–108; neither was rerun.

Next: decide whether an actual one-call stored witness can be absent from all eligible suffix windows. If so, retain it as an event and bound its mass; if not, prove routing without restricting submissions or queries. Then attach the terminal producer to the END experiment, account for seed collisions, and derive the endpoint and size table.

## Validation

No Lean compile was run and no new Lean source is claimed. Prior receipts are reused only for the earlier results. Landing check exits 0.

Status: target not yet established.
