# RR-SALT round 40: cached-answer and indexed-build helpers, partial

Proved: a stage leaf receives its complete-oracle label under table and read agreement, including repeated addresses; a recursive consumer build has the expected root event index and root value. Open: agreement for the indexed campaign, the event lookups and recursive validity, the terminal satisfier and the END bound. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: this advances RR obligation 15's model transport, needed for obligation 13's composition. Neither is closed.

## Remaining obligations, in order

1. Prove received answers for actual stage leaves from the run's cache and oracle, including repeated addresses. Partial: conditional cache lemma below; campaign agreement remains open.
2. Construct the indexed consumer build and prove all event lookups and recursive child-reference validity. Partial: build and root identities below; all event lookups and validity remain open.
3. Prove marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Construct `genR3I` from the generalized indexed tree, with actual family, attempt salt and node tag.
5. Prove stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Establish the saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Construct the joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Instantiate the label-window transport and prove `terminal_mass_window` on `genR3I`, including its charged exceptional branches and query budget.
9. Compose the remaining END obligations, including the stored arm, freshness and collision charges, into `RR_end_R3`.
10. Derive the complete requested size table from the established bound.

## Statements and scope

`AspisRRSalt40Received.lean:17`, `stage_received_of_agreement`, states for all `D : R3Data`, `tape : RTape`, `h : History`, `m : Nat`, `y : Yc`, `c : State`, `id : CommitmentId`, `root : State`, `K : Bytes → State`, `x : Public`, `r : SRun`, `j i : Nat`, with `agree : TableAgrees K h.table` and `consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1`:

```lean
let l := stageLeaf D tape h m y c id root K i
Round50.receivedAt x h r j l.address (K l.address) = l.label
```

The two agreement hypotheses are structural oracle consistency conditions; they have not been proved here for the eventual indexed campaign. They do not assert address freshness or restrict adversary submissions or queries. The result alone does not establish the actual run's received answers.

`AspisRRSalt40Build.lean:24`, `stageBuild_event`, states for all `tag`, `leaf`, `K`, `n`, `i`, `off`:

```lean
(stageBuild tag leaf K n i off).event = off + cellCount n - 1
```

`AspisRRSalt40Build.lean:33`, `stageBuild_root`, states for the same parameters and `labels : ∀ i, (leaf i).label = K (leaf i).address`:

```lean
(stageBuild tag leaf K n i off).root = treeValue tag leaf K n i
```

The label hypothesis is a structural property of the selected leaves; round 39's `stage_leaf_metadata` proves it for `stageLeaf`. The build is a candidate consumer witness; these identities do not prove its event lookups, recursive child-reference validity or consumer validity.

## Validation and handoff

The two focused X20 compiles and axiom audits are in `RR-SALT-ROUND40-RECEIPTS.json`; existing dependency objects were reused. Landing check exits 0.

Stopped within item 1 at the campaign agreement bridge, and within item 2 before event lookups and recursive validity. The terminal arm of item 2 was not established. No `RR_end_R3` bound exists from which to calculate the requested four-column size table; it remains item 10. Status: target not yet established.
