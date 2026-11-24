# RR-KS round 68

Proved a linked chain for every nodeC path, and instantiated the accepted-run propagation theorem with that chain. The first chain input's membership in the actual commitment cut remains open; actual cut recovery, terminal authentication composition, word alignment, the failure-or-collision transport, and campaign_D4 remain open. This advances the D4 campaign theorem's recovery obligation. The real program and any bit figure are out of scope. The deployed-verifier refinement is paused.

The model results in `lean/refine/AspisRRKS68Chain.lean` are:

- `node_child_link` (line 18): for arbitrary oracle, binary slot, siblings and child input, the nodeC parent input and child form a linked pair. No hypotheses.
- `linked_snoc` (line 27): a nonempty linked list remains linked when appended with a child linked to its last element. Hypotheses are nonemptiness and the two linked relations; these are generic structural conditions.
- `path_chain_linked` (line 41): the reverse of any nodeC path trace followed by its starting child is linked. No hypotheses.
- `accepted_path_chain` (line 57): for an accepted model run and first-read budget, each accepted path has its committed root and, for any frame, either the nodeC child collision event occurs or every path input lies in the frame cut, provided the first input of the constructed chain lies in that cut. The acceptance and query-count budget are the existing game conditions. The cut-membership premise is an undischarged execution fact, not an adversary restriction or a completed recovery theorem. The full formal statements are at the cited lines.

The compile and axiom audit are in `RR-KS-ROUND68-RECEIPTS.json`. Dependencies were reused. These are model theorems, not source refinement. They are stated against the nodeC layout in the client emission recorded at `6e52deafce8`; its lexical call-graph check is `c00a8de6d66`, not a Lean proof. Fixtures and the devnet deployment remain owed before a pin of record. The measured public lengths are 1520 for transfer and 1524 for withdrawal.

Next: derive the first chain input in the actual commitment cut or the appropriate collision event, then recover the indexed comparison path and compose terminal authentication. Retain the split in which the adversary's own reads alone incur capMax and total reads occur only in collision terms. Landing check exits 0. Status: target not yet established.
