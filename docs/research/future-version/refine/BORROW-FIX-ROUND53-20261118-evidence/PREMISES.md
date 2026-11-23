# Round 53 hypotheses, by theorem and class

Classes: ADOPTED (an adopted owner row or runtime class, unchanged from the round 22 to 25, 46 and 52 theorems); DOMAIN (a condition on an
image, a tree or a digest, no trust content); CASE (a case split inside a proof, not a premise); CONDITIONAL (an antecedent of an
implication in the conclusion: the carried-cell and clone rows and the finite SDK observation set `Obs53`, as in rounds 22 to 25 and 52).

The only new hypotheses of this round are the digest `z : Digest12` and `zc : CanonicalWords11 z` (DOMAIN) of every theorem that replaces
`ZeroDigest11`; no hypothesis of a round 52 theorem is removed or weakened, and none is added.

| Theorem | Hypothesis | Class |
|---|---|---|
| `nm_canonical53` | `CanonicalWords11 z` | DOMAIN |
| `marker_valid53` | `zc`; the four marker bindings nonzero | DOMAIN |
| `prefix_consistent53` | those of `prefix_consistent21` (keys, guards and data handles pairwise distinct; the zero key constructor equation; master, mint, checkpoint, lane byte equations; `fixed`) | DOMAIN; ADOPTED (`fixed` rows) |
| `page_boundary53` | `zc`, `prevCanonical`, canonical lane root, `indexTwo`, account 3 flags, `fixed`; `ObsPage20` | DOMAIN; ADOPTED; CONDITIONAL (`obs`) |
| `request_accounts53`, `load_relative53`, `relative_prefix53` | `zc`; the premises of `load_relative52` and `relative_prefix52` (the lane tree: `emptyOk`, `indexTwo`, canonical root and frontier, `FrontierShape12`; `fixed`; `closedLoad`, `closedMarker`; account distinctness; nonzero bindings) | DOMAIN; ADOPTED |
| `withdrawal_result_validation53`, `continuation_values53` | `zc`; `routed : output lane of z = output`; the premises of the round 47 and 52 theorems (`candidateC` = `poolOptionU64Eq18`, nonzero bindings, tree premises) | DOMAIN; ADOPTED |
| `obs_consistent53`, `complete_observed53`, `relative_coherent53` | `zc`; those of `obs_consistent52`, `complete_observed52`, `relative_coherent52` | as the round 52 theorems |
| `relative_whole_and_consistent53`, `tx_class53_withdrawalV1` | `zc` and every premise of `relative_whole_and_consistent52` and `tx_class52_withdrawalV1` (rows A, B, C, E, the System constant row; DOMAIN account separation and nonzero registry delay; CONDITIONAL carried-cell, clone and observation antecedents) | as the round 52 theorems |
| `withdraw_weak53`, `withdraw_shape53` | the antecedent; ownership rows of the four Splice atoms (proved); `hFt`, `hFb` (the Token call's decoded transfer or burn touches no frozen entry image) | DOMAIN (derived in `withdraw_class53`) |
| `withdraw_class53`, `tx_class53_withdrawalV1_51` | those of `withdraw_class52`, `tx_class52_withdrawalV1`; plus `planIx : plan.instruction = transferOne2 token (a 12).key (a 11).key (a 13).key (a 14).key` (by `rfl` for `Plan21`) | as the round 52 theorems; DOMAIN |
| `deposit_shape53`, `tx_class53_existing` | those of `tx_class45_existing` (round 45) unchanged; row F is not a premise: it holds of the constructed `exec` | as the round 45 theorem |
| `lane_digest_byte{0..7}_53`, `lane_digest_canonical53` | none (`k.val < 8` for the last) | none; DOMAIN |
| `lane_digest53` | `L.val < 8` | DOMAIN |
| `lane_routing53` | `CanonicalWords11 commitment` | DOMAIN |

Raised limits: the one `set_option maxHeartbeats 800000 in` on `relative_coherent53` (AspisWithdrawCoherentWitness53.lean), the value of `relative_coherent52`, with the
reason in the comment above it; the module compiled in 1 min 1 s and 6.0 GB peak RSS.
