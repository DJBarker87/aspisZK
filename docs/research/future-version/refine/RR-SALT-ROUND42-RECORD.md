# RR-SALT round 42: stage cache replay, partial

Proved: replaying the actual stage's reads preserves agreement with the complete oracle and records exactly those reads, including repeated and previously cached addresses. Open: the indexed campaign's starting-cache agreement and received answers, recursive build validity, the terminal satisfier, terminal bound and size table. This is a model helper, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: this advances RR obligation 15's model transport, needed for obligation 13's composition; neither is closed.

## Remaining obligations, in order

1. Partial: stage reads agree with the complete oracle and their replay preserves an agreeing cache; prove received answers for actual stage leaves from the indexed campaign's cache and oracle, including repeated addresses.
2. Partial: the height-zero candidate is valid in a single-leaf fixture. Prove all event lookups and recursive child-reference validity in the indexed campaign.
3. Open: prove marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Open: construct `genR3I` from the generalized indexed tree, with actual family, attempt salt and node tag.
5. Open: prove stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Open: establish the saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Open: construct the joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Open: instantiate the label-window transport and prove `terminal_mass_window` on `genR3I`, including its charged exceptional branches and query budget.
9. Open: compose the remaining END obligations, including the stored arm, freshness and collision charges, into `RR_end_R3`.
10. Open: derive the complete requested size table from the established bound.

## Statement and scope

`AspisRRSalt42StageCache.lean:16`, `stage_cache_replay`, for all `D : R3Data`, `tape : RTape`, `h : History`, `m : Nat`, `y : Yc`, `c : State`, `id : CommitmentId`, `root : State`, `K : Bytes → State`, `n i off : Nat`, and `s : Acc`, states:

```lean
TableAgrees K s.table →
let reads := (treeEvents D.tag (famT (stageFamily y)) id
  (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads
TableAgrees K (reads.foldl readOne s).table ∧
  (reads.foldl readOne s).log = s.log ++ reads
```

The sole hypothesis is agreement of the starting cache with the complete oracle; this is the structural invariant to be established for the indexed campaign, not a constraint on submissions or queries. The result applies to every stage and starting accumulator satisfying that invariant, including duplicate reads and cache hits. It does not establish that a campaign reaches that accumulator, identify structured consumer reads, or establish received answers. It combines round 41's actual-stage read consistency with round 87's replay lemma.

## Sizes and validation

The requested table in units of 2^-100 for n = 1 and 1000 and Q = 1 and 2^40 remains open: `RR_end_R3` and its terms have not been established. No size estimate is asserted.

The clean X20 compile, source hash, revision, resource measurements, ordered search path and axiom audit are in `RR-SALT-ROUND42-RECEIPTS.json`. Existing dependency objects were reused. The first attempt failed because the `VisitTrace` namespace was not opened; the source was corrected for the clean compile. Landing check exits 0.

Stopped within item 1 at stage-local cache replay. Next: construct the indexed campaign and establish agreement of its visit caches and structured reads, then derive the received answers. The terminal satisfier and all subsequent items remain open. Status: target not yet established.
