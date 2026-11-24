# RR-SALT round 41: stage reads and leaf build, partial

Proved: every read in an actual stage tree records the complete-oracle answer, including repeated addresses; the zero-height candidate build is consumer-valid in a single-leaf fixture. Open: the indexed campaign's cache and read agreement, all recursive build lookups and validity, the terminal satisfier, terminal bound and size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: these results advance RR obligation 15's model transport, needed for obligation 13's composition; neither is closed.

## Remaining obligations, in order

1. Partially done: stage reads agree with the complete oracle. Prove received answers for actual stage leaves from the indexed campaign's cache and oracle, including repeated addresses.
2. Partially done: the height-zero candidate is valid in a single-leaf fixture. Prove all event lookups and recursive child-reference validity in the indexed campaign.
3. Prove marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Construct `genR3I` from the generalized indexed tree, with actual family, attempt salt and node tag.
5. Prove stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Establish the saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Construct the joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Instantiate the label-window transport and prove `terminal_mass_window` on `genR3I`, including its charged exceptional branches and query budget.
9. Compose the remaining END obligations, including the stored arm, freshness and collision charges, into `RR_end_R3`.
10. Derive the complete requested size table from the established bound.

## Statements and scope

`AspisRRSalt41StageReads.lean:16`, `stage_reads_consistent`, for all `D : R3Data`, `tape : RTape`, `h : History`, `m : Nat`, `y : Yc`, `c : State`, `id : CommitmentId`, `root : State`, `K : Bytes → State`, and `n i off : Nat`, states:

```lean
∀ av ∈ (treeEvents D.tag (famT (stageFamily y)) id
  (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads,
  av.2 = K av.1
```

This uses the stage replay and oracle evaluation consistency, with no freshness or distinctness premise. It does not identify the structured reads of an indexed campaign or its starting cache.

`AspisRRSalt41LeafBuild.lean:16`, `stage_leaf_build_valid`, for all `D : R3Data`, `tape : RTape`, `h : History`, `m : Nat`, `y : Yc`, `c : State`, `id : CommitmentId`, `K : Bytes → State`, and `x : Public`, states:

```lean
let root := K (addrC D tape h m y c 0)
let leaf := stageLeaf D tape h m y c id root K
(stageBuild D.tag leaf K 0 0 0).valid x Provenance.empty.history
  (Round50.completedSingle (famT (stageFamily y)) (leaf 0))
  id (famT (stageFamily y)) root 0
```

This is a zero-height fixture with an empty starting history, not the campaign or recursive case. Neither theorem has a propositional hypothesis or constrains adversarial inputs.

## Sizes and validation

The requested four-column table in units of 2^-100 cannot yet be derived: `RR_end_R3` and its terms remain open. No size estimate is asserted for this lane.

The clean X20 compiles, hashes, revision, resource measurements, path and axiom audits are in `RR-SALT-ROUND41-RECEIPTS.json`. Existing dependency objects were reused. The first stage compile failed on an unopened namespace; the source was corrected before the clean compile. Landing check exits 0.

Stopped within item 1 and at the height-zero fixture for item 2. The indexed campaign is still item 4, so its cache and structured reads have not been constructed or related to the stage results. Next: construct that run and prove its agreement, then lift the build validity through recursive event lookups. Status: target not yet established.
