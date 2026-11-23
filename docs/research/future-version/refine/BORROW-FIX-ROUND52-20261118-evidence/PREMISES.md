# Round 52 hypotheses, by theorem and class

Classes: ADOPTED (an adopted owner row or runtime class, unchanged from the round 22 to 25 and round 46 theorems); DOMAIN (a condition on an
image, a tree or a digest, no trust content); CASE (a case split inside a proof, not a premise); CONDITIONAL (an antecedent of an
implication in the conclusion: the carried-cell and clone rows and the finite SDK observation set `Obs52`, as in rounds 22 to 25).

| Theorem | Hypothesis | Class |
|---|---|---|
| `page_image_decodes52`, `page_header52` | `poolSliceArrayNe`, `poolDeposit10`, `poolPubkeyEq`; the three roots canonical; the lane key constructor equation | ADOPTED (the rows `page_image_decodes3` takes), DOMAIN |
| `page_append_three52` | `header.filled = 3`, the digest encoder equation | DOMAIN |
| `page_boundary52` | `indexTwo : lane.tree.next_leaf_index = 2#u64`; `prevCanonical`; `CanonicalWords11 lane.tree.root`; account 3 owner, writable, signer, executable flags; `ObsPage20` | DOMAIN; CONDITIONAL (`obs`) |
| `writes52`, `tail_consistent52`, `obs_consistent52`, `verify_from_calls52`, `handler_from_stages52`, `antecedent_from_source52` | those of `writes21`, `tail_consistent21`, `obs_consistent21`, `verify_from_calls22`, `handler_from_stages22`, `antecedent_from_source22`; the lane counter word is 2, the afterstate index 3, the page append at bytes 160 to 192 and the filled counter 3 to 4 | as the round 21 and 22 theorems |
| `load_relative52` | `empty`, `tree`, `emptyOk`, `indexTwo`, `canonical`, `nodes`, `shape` (the lane tree and its table) | DOMAIN: exactly the properties `initial_tree19` supplied for index 1; jointly satisfiable, `two_leaf_tree52` |
| `continuation_values52` | `poolOptionU64Eq18` (`candidateC`) | ADOPTED (item 14); the other four targets are proved POOL-HASH theorems, no `ClosedValues22c` premise |
| `relative_prefix52`, `relative_coherent52`, `relative_whole_and_consistent52`, `tx_class52_withdrawalV1` | `prev`, `prevCanonical` (the retained root at page slot 1); `empty`, `tree`, `emptyOk`, `indexTwo`, `treeRoot`, `treeNodes`, `treeShape` | DOMAIN (new in round 52) |
| | `fixed`, `total`, `candidateC`, `thenRow`, `hdelay`, `different`, `verifierPool`, `verifierToken`, `unique`, `systemKey`, `tokenKey`, `guards`, `handles`, `systemId`, `systemTokenRow` | unchanged from `relative_whole_and_consistent25` and `tx_class46_withdrawalV1`: ADOPTED (rows A, B, C, E and the System-constant row) and DOMAIN (nonzero registry delay, account separation) |
| | `PoolBorrowCarried`, `poolAccountInfoClone`, `Obs52` | CONDITIONAL (antecedents of the final implication) |
| `withdraw_class52` | those of `withdraw_class46`, with the lane counter `n` a parameter | as `withdraw_class46` |
| `two_leaf_tree52` | the leaf is canonical | DOMAIN |
| `lane_first_byte52`, `output_lane_zero52`, `first_byte_zero52`, `deposit_lane_cases52` | canonical digest | DOMAIN |

Removed: none. Added: `prev`, `prevCanonical`, and the tree premises (they replace the internal `initial_tree19`; they are not conclusions in disguise: each is
a property of an input value, satisfied by `two_leaf_tree52` and any canonical `prev`). `relative_whole_and_consistent52` is a sibling theorem for lane index 2, not a
generalisation of the index 1 theorem: its conclusion has `inputs.lane.tree = tree`, `next_leaf_index = 2#u64`, afterstate index `3#u64`, the page `Page52` with three
roots, and the write sites at bytes 160 to 192.
