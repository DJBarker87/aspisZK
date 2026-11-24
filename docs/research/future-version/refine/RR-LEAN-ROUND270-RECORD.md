Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

# Round 270

`Round270.trailing_read_shape` and `Round270.trailing_read_not_in_ks_campaign` in `AspisRR270Tail.lean` are model theorems. For arbitrary tape, decoder, decision, KS adversary, oracle and address, the genNK campaign `CampNK.ask a (fun _ => .stop)` has no submissions and log `[(a, H a)]`, whereas the KS campaign with zero submissions has an empty log. No hypothesis restricts queries or submissions. This is a counterexample to equality of the entire genNK log and the unextended KS campaign log for all `n, k`.

The corrected correspondence must match the prefix ending at the last submission and account separately for any subsequent genNK tail, including the zero-submission case; it must also prove submission equality. This correspondence is not proved. The KS `Adv` receives the accumulated log and submission history; constructing its next program requires recovering the genNK control state and honest-call state from that history without introducing oracle reads. No impossibility of this construction is claimed.

The split campaign interface remains open: total reads must enter the collision terms, and only the adversary's own read count may be charged at `capMax`. The exact Lean premise and prodNK instance have not been constructed. The pointwise FreshKS sum, same-block hit inclusion, route-dependent mass, `RR_end_NK`, and requested comparisons remain open. No premise or earlier theorem was changed.

The focused X20 compile and axioms audit are in `RR-LEAN-ROUND270-RECEIPTS.json`; earlier objects were reused. Landing check exits 0.

The terminal-arm transport, stored-arm routing, END attachments, and obligations 1–8, 10–12 and 14–15 remain open. The real program and any bit figure are out of scope. Status: target not yet established.
