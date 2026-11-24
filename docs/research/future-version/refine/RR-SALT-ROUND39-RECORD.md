# RR-SALT round 39: stage leaf metadata and replay, partial

Proved: a leaf constructor for the actual `genR3` stage addresses has the intended instance, root, position and oracle label, and its generalized tree replays the stage's reads and output at every height. Open: the received-answer and consumer validity properties, the instrumented campaign, and the terminal satisfier. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: these helpers advance RR obligation 15's model transport, needed for obligation 13's composition; neither is closed.

## Remaining obligations, in order

1. Prove received answers for actual stage leaves from the run's cache and oracle, including repeated addresses.
2. Construct the indexed consumer build and prove all event lookups and recursive child-reference validity.
3. Prove marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Construct `genR3I` from the generalized indexed tree, with actual family, attempt salt and node tag.
5. Prove stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Establish the saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Construct the joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Instantiate the label-window transport and prove `terminal_mass_window` on `genR3I`, including its charged exceptional branches and query budget.
9. Compose the remaining END obligations, including the stored arm, freshness and collision charges, into `RR_end_R3`.
10. Derive the complete requested size table from the established bound.

## Statements and scope

`AspisRRSalt39StageLeaf.lean:29`, `stage_leaf_address`, states for all `D : R3Data`, `tape : RTape`, `h : History`, `m : Nat`, `y : Yc`, `c : State`, `id : CommitmentId`, `root : State`, `K : Bytes → State` and `i : Nat`:

```lean
(stageLeaf D tape h m y c id root K i).address = addrC D tape h m y c i
```

`stageLeaf` records the stage's actual family tag, payload and salt. The identifier and root are parameters and are not yet identified with a campaign commitment and completed root.

`AspisRRSalt39StageLeaf.lean:38`, `stage_leaf_metadata`, with the same parameters, states:

```lean
let l := stageLeaf D tape h m y c id root K i
l.instanceId = id ∧ l.root = root ∧ l.position = i ∧ l.label = K l.address
```

This identifies the complete-oracle answer, not the cached `receivedAt` answer. It does not establish the consumer predicate.

`AspisRRSalt39StageLeaf.lean:46`, `stage_replay`, with the same parameters and `n i off : Nat`, states:

```lean
eval K (programT D.tag (addrC D tape h m y c) (Round176.HashTree.perfect n i)) =
  ((treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads,
   treeValue D.tag (stageLeaf D tape h m y c id root K) K n i)
```

This is an arbitrary-height, single-stage read/output equality; it does not construct `genR3I`, establish structured erasure including saves, or prove campaign replay. None of these theorems has a propositional hypothesis or constrains the adversary. The previous round's counterexample to arbitrary leaf metadata remains applicable.

## Validation and handoff

The clean X20 compile, source hash, revision, resource measurements, search path and individual axiom audits are in `RR-SALT-ROUND39-RECEIPTS.json`; existing dependency objects were reused. The first development compile failed on a namespace and proof elaboration; the source was corrected before the clean compile. Landing check exits 0.

Stopped within item (1), immediately before the actual cached received-answer and full consumer build proofs. The terminal satisfier, terminal mass bound and size table were not attempted. Status: target not yet established.
