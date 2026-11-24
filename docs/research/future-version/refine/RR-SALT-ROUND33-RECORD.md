# RR-SALT round 33: tree builder route

Proved: the existing indexed tree cannot be substituted directly for the tagged tree at non-default node tags, even for one level, and its completion marker names C1. The requested genR3I, observation equivalence, terminal satisfier, terminal mass bound, and size table remain open. This model-level finding advances the interface analysis for RR obligation 15; it is not a source-to-model refinement. The real program and any bit figure are out of scope.

The route's identification of `Round77.buildProgram` as genN's instrumented tree builder is inaccurate: it is the subsequent chain program. The tree in genN is `Round163Core.indexedProgram`, with events reconstructed by `indexedRun`. It fixes node addresses to `Fixed.nodeAddress` and the completion marker to C1. A corrected construction must generalize the tree program and its reconstructed events to the stage's node tag and family, prove its erasure stage by stage, and then connect the campaign and terminal satisfier. The results below do not establish that construction.

All declarations are in `lean/refine/AspisRRSalt33Route.lean`, namespace `AspisRR.RoundSalt33`:

- `node_tag_injective` (line 15): for tags `t u` and states `l r l' r'`, `nodeAddrT t l r = nodeAddrT u l' r' → t = u`. It establishes address tag injectivity, with equality as its only premise.
- `node_nondefault` (line 22): for `t`, `l r l' r'`, `t ≠ 0x12 → nodeAddrT t l r ≠ Fixed.nodeAddress l' r'`. The tag inequality selects the non-default case; it does not constrain an adversary.
- `indexed_one_level_ne` (line 30): for `σ`, `base`, and `t`, `t ≠ 0x12 → indexedProgram σ base 1 0 ≠ RoundSalt11.programT t (indexedAddress σ base) (Round176.HashTree.perfect 1 0)`. This is an execution-program counterexample to direct substitution, proved by comparing logs with a constant oracle. It does not refute a generalized construction.
- `indexed_marker_family` (line 44): for `σ`, `base`, `K`, and `n`, `((indexedRun σ) base K n).eventAt (Round89.cellCount n) = some (.treeBuilt base.instanceId .C1 n ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0))`. There are no propositional hypotheses; this identifies the existing marker and does not show a marker for another family.

The successful focused compile and its per-theorem axiom audit are recorded in `RR-SALT-ROUND33-RECEIPTS.json`. The existing X20 dependency objects were reused. Landing check exits 0.

Next: implement a family- and node-tag-parametric counterpart of the indexed tree's program, node events, save events, and marker; prove a symbolic per-stage erasure and lift through the stage chain. Then build the requested joint terminal-arm satisfier on all branches before stating a terminal bound. No numerical table is claimed.

Status: target not yet established.
