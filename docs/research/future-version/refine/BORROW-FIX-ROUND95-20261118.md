# BORROW-FIX round 95 — checkpoint and withdrawal bridges

Status: target not yet established.

The requested composed witness is not established. Four local source-helper lemmas compile independently in X21. They are conditional bridges, not a successful checkpoint-to-withdrawal execution. Full statements are in [STATEMENTS.md](BORROW-FIX-ROUND95-20261118-evidence/STATEMENTS.md); [compile receipts](BORROW-FIX-ROUND95-20261118-evidence/COMPILES.json) and [ordered path](BORROW-FIX-ROUND95-20261118-evidence/LEAN-PATH.txt) record validation. The working-tree base revision was `3bdf78ad2e4060c0a85dd8f89f223a15973dcb68`; the reused runner printed its older stored revision `02a128cd1978760001a769ada7fcbed534d8bc70`. The four direct imported sources used for these compiles match the working-tree versions by SHA-256. This is not a coherent replay of the complete dependency closure.

- `checkpoint_master_image95`, `lean/refine/AspisCheckpointMasterImage95.lean:11`, proves that if the round-60 master value and a successful checkpoint plan's next master both encode successfully, their images coincide. It obtains a shared lane-sequence array and checked successor from the plan. It does not instantiate round 91's plan or establish the withdrawal witness.
- `checkpoint_image95`, `lean/refine/AspisCheckpointImage95.lean:10`, proves the corresponding equality for a first-checkpoint sequence of zero, conditional on both encoder observations. It does not instantiate round 91's plan.
- `checkpoint_lane_root95`, `lean/refine/AspisCheckpointLaneRoot95.lean:10`, derives the root of each indexed decoded lane from round 86's eight-element list equation. It does not prove the withdrawal's routed lane is one particular input tree or connect the deposit to that tree.
- `checkpoint_anchor95`, `lean/refine/AspisCheckpointAnchor95.lean:15`, proves that the planned checkpoint root and a withdrawal value constructed with `G` have root `G`, and composes the deposit append path with the global lane path under `Global57` and a selected-root equality. It does not derive those conditions from the checkpoint run or show that the composed withdrawal uses this value.

Round 94 had already compiled corresponding first-checkpoint image, selected-lane and leaf-path helpers (`checkpoint_master_image94`, `checkpoint_image94`, `checkpoint_selected_lane94`, `checkpoint_leaf_path94`). The present image lemmas generalize the master input and explicitly compare a second encoder result; the lane mapping overlaps round 94, while the anchor lemma also states the planned checkpoint and withdrawal-value roots. These overlaps do not close the join.

landing check exits 0.

## Premises

The complete statements specify all variables and hypotheses. In the two image lemmas `hp` is successful pure planning; `plannedEncode` and `witnessEncode` are encoder equations; `hmint`, `htok`, `hasset`, `hpol`, `hmask` identify the master fields required by round 60; `first` is the first-checkpoint sequence condition. The lane-sequence equality and successor are conclusions, not premises. In the lane lemma `decoded` is the list equation supplied by round 86 B and `i` selects any of eight entries. In the anchor lemma `hp` is the successful plan; `lc`, `fc`, `ec` are canonicality conditions; `app` is successful emitted append; `global` is the seven-node global-root relation; `selected` ties the selected decoded lane to the appended tree. Other arguments supply the values referred to by those conditions. No runtime observation is discharged by these lemmas.

## Account observation audit and next join

Round 91 takes the checkpoint master as writable and observes the pre-write master image; the withdrawal constructs a readonly master and observes the post-write image. Its checkpoint account likewise changes from writable during the run to readonly during withdrawal. `Accounts19` preserves supplied keys and opaque data cells while changing metadata. Thus the two borrow calls have different full `AccountInfo` arguments, and their differing image observations are not automatically contradictory solely by functional equality of those calls. This is not a proof of joint satisfiability or a model of mutation: the correspondence of keys and cells across the checkpoint and withdrawal tables, and compatibility of every pre-write and post-write observation, remain to be proved. In particular, write-success observations at the planned images remain observations, not consequences of item 32's adopted row R. Item 33 covers the adopted `Array::each_ref` and `Array::map` rows used by round 86; neither item is newly derived here.

The first master attempt exited 1 due to dependent elimination; it was changed to result injectivity and then exited 0. All four successful attempts printed only `propext`, `Classical.choice`, and `Quot.sound`. No unchanged compile was repeated.

## Item 31 scope

Item 31 remains suspended. No composed withdrawal witness over the images written by the source-shaped checkpoint run was compiled. The next deliverable is the join of `checkpoint_run_observations91`, round 86 B, these image and root bridges, and `relative_whole_and_consistent60` with the proved round-64 codec; it must connect the account tables and establish the consistency of their observations, enumerate all resulting premises, and retain the deposit-to-lane condition explicitly until proved. The results above are local helpers and do not lift the withdrawal kind or establish source-to-model refinement.
