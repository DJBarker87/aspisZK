# Round 57 premises

Classes as in round 56. Every theorem of this round is generic over its inputs; no adopted row, observation hypothesis or contract hypothesis is used.

## `global_root57` and `global_root_shape57` (AspisGlobalRoot57.lean)
* `roots : Array Digest12 8#usize` and `rc : CanonicalNodes12 roots` (DOMAIN): the eight lane roots are canonical word vectors. Needed only so that each emitted `pool_v1_tree_parent` call succeeds (`tree_parent_success`).
* `global_root_shape57` additionally takes `h : pool_v1_pair_forest_global_root_v1 roots = .ok g` (the hypothesis that the emitted combiner returned `g`; not a premise about the world).

## `plan_checkpoint57` (AspisCheckpointPlan57.lean)
* `h : plan_pool_v1_pair_forest_checkpoint_v1 master lanes global_root bump = .ok (.Ok plan)`: the emitted plan succeeded. No other premise; `master`, `lanes`, `global_root` and `bump` are arbitrary.

## `lane_path57` (AspisLanePath57.lean)
* `h : Global57 r g` (the combiner's result, as produced by `global_root57`/`global_root_shape57`). No other premise.

No hypothesis of this round carries its own conclusion.
