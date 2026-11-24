# RR-SALT round 25 — stage saves and public equivalence

Proved: a new model run collects a commit for every position at each executed tree stage, and its erased query program, oracle log and public output equal those of genR3. The stage save constructor records the stage family, payload, salt, root and a label recovered from its captured log. The exact address of each constructed leaf is the stage's address. These are model results. Open: the campaign-wide saved-leaf inventory, the equality of each recovered label with the oracle answer, consistency of the modified call record with replay, the joint terminal-arm satisfier, the terminal mass bound, RR_end_R3 and the size table. In particular, the public equivalence does not establish the provenance observers' properties or a nonvacuous terminal event.

Obligation note: this advances RR obligation 15 by preparing the real-shaped model's terminal attachment; it does not discharge obligation 15, nor the missing-target obligations 13 and 14. The real program and any bit figure are out of scope.

## Definitions and theorems

All parameters below are universally quantified as in the linked declarations. There are no propositional hypotheses except `mem` in `stageSaves_exact`, which selects a commit in the constructed list. No proposition constrains adversary submissions or queries.

- `AspisRRSalt25Stage.lean:34`, `stageLeaf_address`: for every `D tape h m y c root log u`, `(stageLeaf D tape h m y c root log u).address = addrC D tape h m y c u`. This is an address identity, not an oracle-answer theorem.
- `AspisRRSalt25Stage.lean:50`, `stageSaves_exact`: for every `D tape h m y c root log t l v p q o`, if `SEvent.commit t l v p q o ∈ stageSaves D tape h m y c root log`, then `∃ u < 262144, l = stageLeaf D tape h m y c root log u ∧ t = famT (y.s % 3) ∧ l.address = addrC D tape h m y c u`. This classifies one stage's list, not every campaign invocation.
- `AspisRRSalt25Run.lean:36`, `chainS_reply`: for every `D tape x h k y es`, `bind (chainS D tape x h k y es) (fun r => .done r.reply) = bind (chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length) updC (finC D tape x h) k y) (fun r => .done r.reply)`. This establishes program equality after reply projection, not replay consistency.
- `AspisRRSalt25Equiv.lean:13`, `callCodeR3S_reply`: for every `D tape s x h`, `bind (callCodeR3S D tape s x h) (fun r => .done r.reply) = bind (callCodeR3 D tape s x h) (fun r => .done r.reply)`.
- `AspisRRSalt25Equiv.lean:19`, `genR3S_erasure`: for every `n D tape C dec`, `erase (genR3S D tape C dec) = erase (genR3 D tape C dec)`.
- `AspisRRSalt25Equiv.lean:31`, `genR3S_log_output`: for every `n D tape C dec H`, `((run H (genR3S D tape C dec)).1, (run H (genR3S D tape C dec)).2.1) = ((run H (genR3 D tape C dec)).1, (run H (genR3 D tape C dec)).2.1)`. Invocation event lists are not equal and are not covered by this projection.

The construction sets the call record's private event list after constructing its other fields. Whether that record meets the existing replay and well-formedness interfaces remains an explicit obligation. The code records commits in a separate list after each captured stage; this does not yet establish tree-build event order or opening coverage.

## Validation and handoff

Focused X20 compiles and their source hashes, revisions, timings, memory, swap, search path and axiom audits are in `RR-SALT-ROUND25-RECEIPTS.json`. Earlier dependency objects were reused. A campaign-inventory proof attempt reached a kernel deep-recursion error and is not claimed; the next step is to factor the generic list-accumulation proof away from the concrete height-18 stage, then connect captured stage answers and replay consistency before constructing the joint satisfier. No terminal bound or numerical table is claimed.

The landing check exits 0.

Status: target not yet established.
