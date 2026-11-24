# RR-SALT round 34: parameterized tree, partial

Proved: a node-tag and event-family parameterization of the existing indexed tree specializes to the original tree, and a traversal over arbitrary leaf addresses equals the tagged perfect-tree program. The existing structured node event erases to the fixed node address; at any other tag it cannot represent that tagged node query. The existing indexed leaf also fixes its family tag and payload. genR3I, its observation and replay consistency, the terminal-arm satisfier and bound, RR_end_R3, and the size table remain open. This is model-level work advancing RR obligation 15, not a source-to-model refinement. The real program and any bit figure are out of scope.

All variables below are universally quantified with their types as in the linked Lean declarations. The full statements are the displayed equations or inequalities; there are no propositional hypotheses except the explicitly stated tag inequality.

In `lean/refine/AspisRRSalt34Tree.lean`:

- `value_default` (line 46): `value 0x12 σ base K n i = indexedValue σ base K n i`.
- `program_default` (line 52): `program 0x12 σ base n i = indexedProgram σ base n i`.
- `build_default` (line 58): `build 0x12 σ base K root n i off = indexedBuild σ base K root n i off`.
- `events_default` (line 64): `events 0x12 .C1 σ base K root n i off = indexedEvents σ base K root n i off`.
- `run_default` (line 70): `run 0x12 .C1 .C1 σ base K n = indexedRun σ base K n`. These five equations prove the default specialization for arbitrary height; they do not establish nondefault event replay.
- `node_event_address_fixed` (line 75): `allReads x (SEvent.erase (.buildNode id family level index le re l r v p c o)) = [(Fixed.nodeAddress l r, v)]`. This identifies the existing event's query.
- `tagged_node_event_mismatch` (line 81): `τ ≠ 0x12 → nodeAddrT τ l r ≠ Fixed.nodeAddress l' r'`. The only hypothesis selects a nondefault tag; it imposes no condition on adversary behavior. Together with the preceding equation it rules out a faithful nondefault node query using that existing event constructor and erasure.

In `lean/refine/AspisRRSalt34Stage.lean`:

- `stage_program` (line 20): `stageProgram τ addr n i = programT τ addr (Round176.HashTree.perfect n i)`. The equality covers arbitrary address functions, tags, heights and indices; it identifies the value-level traversal, not a structured execution.
- `indexed_stage` (line 26): `program τ σ base n i = stageProgram τ (indexedAddress σ base) n i`.
- `indexed_leaf_shape` (line 33): `(indexedLeaf σ base i label root).payload = List.replicate 480 0 ∧ (indexedLeaf σ base i label root).tag = treeTag .C1`. Arbitrary stage payloads and family tags require a more general leaf constructor.

The `events` and `run` definitions carry the requested family and marker values, but their underlying `SEvent.buildNode` still erases through the fixed node frame. For nondefault tags their node event answers are therefore not a faithful replay of the tagged traversal. A corrected route needs a tagged structured-event representation and a proved transport to the terminal consumer, or a separately justified structural specialization to the default tag; it also needs a general leaf constructor. Neither follows from the present statements. No adversary restriction is used.

The focused X20 compiles, source hashes, resource results and individual axiom audits are in `RR-SALT-ROUND34-RECEIPTS.json`; the committed path list is `RR-SALT-ROUND16-LEAN-PATH.txt`. Existing dependency objects were reused. Landing check exits 0.

Next: construct the general leaf and tagged event representation, establish its relation to the existing terminal consumer without changing earlier theorems, and prove stage-by-stage observation and replay equivalence. Then construct the joint terminal-arm satisfier on the requested branches before attempting a terminal mass bound. No numerical table is claimed.

Status: target not yet established.
