# Round 57 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms; none depends on a pinned emitted external declaration. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisGlobalRoot57.lean | global_root57 | propext, Classical.choice, Quot.sound | 0 |
| AspisGlobalRoot57.lean | global_root_shape57 | propext, Classical.choice, Quot.sound | 0 |
| AspisCheckpointPlan57.lean | plan_checkpoint57 | propext, Classical.choice, Quot.sound | 0 |
| AspisLanePath57.lean | lane_path57 | propext, Classical.choice, Quot.sound | 0 |
