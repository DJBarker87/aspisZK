Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

S1 source/import scope at `37d96268e10`. `RR_end_NK` has not been declared, so it has no existing import cone. Its current proof frontier is scoped using `AspisRR317Count`, `AspisRR311BoundarySound`, `AspisRR309Reads`, `AspisRR307Entry`, `AspisRR281Fresh`, together with the named terminal consumer. This is a compile-free source inventory.

The previous-format execution is the entire existing `genNK` stack: `gameNK`, its blocks, classification, first-reader charging, selected freshness, counted-prefix replay, marked-prefix replay, structural ask budget, and matched campaign telescoping. None of those execution results has yet been transferred to the item-29 decision. Format-independent list/arithmetic lemmas remain reusable. The terminal consumer itself fixes the previous decision in its experiment.

Definitions mentioning `dV_aspisR33` or `nodeInput` directly in this union of import cones:

| File | Definitions |
|---|---|
| `AspisDigTransport.lean` | `ModelAccepts` |
| `AspisHonestMerkleTree.lean` | `root` |
| `AspisHonestSparseLevel.lean` | `construct` |
| `AspisHonestSparseTree.lean` | `layer` |
| `AspisMerkleLevelHead.lean` | `levelHead` |
| `AspisMerkleLevelStep.lean` | `parentDigest` |
| `AspisR33Decision.lean` | `dV_aspisR33` |
| `AspisR33Experiment.lean` | `exp` |
| `AspisR33Run.lean` | `run40` |
| `AspisRR154Toy.lean` | `campaign` |
| `AspisRR155Campaign.lean` | `campaign` |
| `AspisRR156Campaign.lean` | `campaign`, `terminal` |
| `AspisRR157Campaign.lean` | `campaign`, `terminal` |
| `AspisRR158Campaign.lean` | `campaign`, `terminal` |
| `AspisRR163Campaign.lean` | `campaign`, `terminal` |
| `AspisRR168Campaign.lean` | `campaign`, `terminal` |
| `AspisRR168Operational.lean` | `campaign` |
| `AspisRR174Terminal.lean` | `terminalFirstBad` |
| `AspisRR180Terminal.lean` | `endSuffix` |
| `AspisRR187Windows.lean` | `advSuffix` |
| `AspisRR188Campaign.lean` | `genFixed`, `gen` |
| `AspisRR190Extract.lean` | `singleView` |
| `AspisRR196_191Fixture.lean` | `genN` |
| `AspisRR196_193Classify.lean` | `verLog` |
| `AspisRR201Run.lean` | `Vt` |
| `AspisRR226Model.lean` | `gameNK` |
| `AspisRR228View.lean` | `GoodK` |
| `AspisRR296Segment.lean` | `countedSegment` |
| `AspisRR312Segment.lean` | `originSegment` |
| `AspisRR314Budget.lean` | `askReads` |
| `AspisRR317Fuel.lean` | `remainingAsks` |
| `AspisRR64MissingLabelSHA2.lean` | `terminal` |
| `AspisRRKS14Model.lean` | `oldNode` |
| `AspisRRKS7Campaign.lean` | `PassExpected` |
| `AspisRRKS8Trace.lean` | `ConsumedBy` |

The following are theorem counts by file whose import cones include one of `AspisRR226Model`, `AspisRR296Segment`, `AspisRR312Segment`, or `AspisRR314Budget`. These are conservative module-dependency counts, not a kernel declaration-dependency audit; a theorem in such a file can still be format independent. They quantify the port review surface without claiming all those proofs require changes.

| File | Theorems |
|---|---:|
| `AspisRR226Model.lean` | 7 |
| `AspisRR226Passes.lean` | 7 |
| `AspisRR228Class.lean` | 7 |
| `AspisRR228View.lean` | 29 |
| `AspisRR229Prefix.lean` | 1 |
| `AspisRR230Entry.lean` | 1 |
| `AspisRR230PrefixVisit.lean` | 1 |
| `AspisRR231Visits.lean` | 5 |
| `AspisRR232Binding.lean` | 1 |
| `AspisRR233PrefixOwner.lean` | 1 |
| `AspisRR235CallClass.lean` | 1 |
| `AspisRR236Prefix.lean` | 5 |
| `AspisRR238Prefix.lean` | 2 |
| `AspisRR239First.lean` | 1 |
| `AspisRR241Honest.lean` | 1 |
| `AspisRR243Honest.lean` | 1 |
| `AspisRR244Binding.lean` | 1 |
| `AspisRR244First.lean` | 2 |
| `AspisRR272Cut.lean` | 4 |
| `AspisRR272Events.lean` | 1 |
| `AspisRR272Reuse.lean` | 2 |
| `AspisRR273Reuse.lean` | 3 |
| `AspisRR273Score.lean` | 3 |
| `AspisRR281Fresh.lean` | 1 |
| `AspisRR284Cache.lean` | 2 |
| `AspisRR285Replay.lean` | 1 |
| `AspisRR293Segment.lean` | 3 |
| `AspisRR294Boundary.lean` | 1 |
| `AspisRR294Submission.lean` | 2 |
| `AspisRR295Count.lean` | 1 |
| `AspisRR296Segment.lean` | 3 |
| `AspisRR297Prover.lean` | 2 |
| `AspisRR298Segment.lean` | 1 |
| `AspisRR298Step.lean` | 1 |
| `AspisRR299Campaign.lean` | 2 |
| `AspisRR300Campaign.lean` | 4 |
| `AspisRR301Prefix.lean` | 1 |
| `AspisRR302Final.lean` | 1 |
| `AspisRR302Prefix.lean` | 2 |
| `AspisRR306Fresh.lean` | 1 |
| `AspisRR307Entry.lean` | 2 |
| `AspisRR308Entry.lean` | 2 |
| `AspisRR309Reads.lean` | 1 |
| `AspisRR311Boundary.lean` | 1 |
| `AspisRR311BoundarySound.lean` | 1 |
| `AspisRR312Prover.lean` | 1 |
| `AspisRR312Replay.lean` | 1 |
| `AspisRR312Segment.lean` | 1 |
| `AspisRR314Boundary.lean` | 1 |
| `AspisRR314Budget.lean` | 1 |
| `AspisRR314Eval.lean` | 2 |
| `AspisRR314Next.lean` | 1 |
| `AspisRR314Remove.lean` | 1 |
| `AspisRR314Replay.lean` | 2 |
| `AspisRR314Tags.lean` | 1 |
| `AspisRR315BoundaryCount.lean` | 2 |
| `AspisRR315ReplayCount.lean` | 2 |
| `AspisRR316FirstCount.lean` | 2 |
| `AspisRR317Campaign.lean` | 3 |
| `AspisRR317Count.lean` | 3 |
| `AspisRR317Fuel.lean` | 1 |
| `AspisRR317Step.lean` | 2 |

Total: 62 files and 150 theorem declarations in the conservative interleaved-execution review surface. The terminal consumer additionally has five theorem declarations, each fixing the old decision directly; its earlier source imports are not included in this interleaved count.

The boundary and ask-count arguments use the decision only to construct the verifier program, its log, its verdict, and the continuation history. No grammar-specific decoding lemma occurs in their induction. The earlier mismatch was the hardcoded decision at those recursion sites, not an arithmetic step requiring the old grammar.
