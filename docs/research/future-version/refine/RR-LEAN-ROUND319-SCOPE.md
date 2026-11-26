FORMAT CHECK: `campaign_bound_NK_raw` still depends on the previous-format honest tree through `Fixed.nodeAddress`; its verifier is `decision separatedNode`. `RR_end_NK` and the terminal-arm target are not proved.

T4, performed after the focused Lean work, without compilation. This audits the proved frontier `AspisRR319Bound`, since no `RR_end_NK` declaration exists. The table below is a conservative module-import inventory, not a kernel declaration-dependency inventory. A definition appearing in an imported module need not be used by the final proof.

The actual previous-format dependencies retained by the proved campaign bound are:

- `Round196.callCodeN` calls `Round163Core.publishedCode`; `publishedCodeAt`, `codeAt`, `jointCode`, and `jointProgram` execute `indexedProgram`, which constructs `Fixed.nodeAddress`. `indexedValue` and `indexedLog` use the same address. `joint_route_raw` bounds this old honest tree rather than claiming it is separated.
- `Round318.honest_route_eq_old` uses the proved decoder success-domain equality with `AspisRows40.FinalStarts.decFinal` for first-read weights. This is a decoder-domain transport, not an equality of verifier executions.
- `prodNKAt`, `originProdNKAt`, `originSegmentAt`, and `countedSegmentAt` share the parameter `decision separatedNode` in the endpoint. `campaign_route_exact` uses the same decision in every boundary and replay. The final proof does not invoke their old-decision instance theorems.
- The imported old `gameNK`, `genNK`, `countedSegment`, `originSegment`, `askReads`, `GoodK`, and prior campaign results remain in the module cone. They are not a proved transport of execution or freshness at the separated decision.

No claim of previous-format-free closure is made. In particular, the previous honest-tree address is a substantive dependency, not merely a historical name. The separated verifier alone does not establish `NodeInert` for the old honest tree. The existing `node_class_inhabited` supplies a decoder-table witness for the old node format; it is not a campaign counterexample to the requested sharper route bound.

Old-format definitions appearing directly in the conservative import cone:

| Module | Definitions |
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
| `AspisRR128TreeControl.lean` | `NodeSubstitution`, `nodes` |
| `AspisRR154Toy.lean` | `campaign` |
| `AspisRR155Campaign.lean` | `campaign` |
| `AspisRR156Campaign.lean` | `campaign`, `terminal` |
| `AspisRR157Campaign.lean` | `campaign`, `terminal` |
| `AspisRR157Tree.lean` | `indexedValue`, `indexedLog`, `indexedProgram` |
| `AspisRR158Campaign.lean` | `campaign`, `terminal` |
| `AspisRR163Campaign.lean` | `campaign`, `terminal` |
| `AspisRR163Tree.lean` | `indexedValue`, `indexedLog`, `indexedProgram` |
| `AspisRR167BlindnessObstruction.lean` | `parentTest` |
| `AspisRR168Campaign.lean` | `campaign`, `terminal` |
| `AspisRR168Operational.lean` | `campaign` |
| `AspisRR169Publication.lean` | `publishParents` |
| `AspisRR170Frontier.lean` | `ParentFrontier` |
| `AspisRR171PublicationFinding.lean` | `firstRootAddress`, `oneLeaf` |
| `AspisRR174Terminal.lean` | `terminalFirstBad` |
| `AspisRR176TreeLaw.lean` | `sampleLog`, `program` |
| `AspisRR176TreeShape.lean` | `value`, `address` |
| `AspisRR177Coordinates.lean` | `evaluated` |
| `AspisRR178Trees.lean` | `log` |
| `AspisRR180Terminal.lean` | `endSuffix` |
| `AspisRR187Windows.lean` | `advSuffix` |
| `AspisRR188Campaign.lean` | `genFixed`, `gen` |
| `AspisRR190Extract.lean` | `singleView` |
| `AspisRR196_191Fixture.lean` | `genN` |
| `AspisRR196_193Classify.lean` | `verLog` |
| `AspisRR200NodeHit.lean` | `nodeInputsG` |
| `AspisRR201NodeHit.lean` | `nodeInputsP` |
| `AspisRR201Run.lean` | `Vt` |
| `AspisRR223Class.lean` | `NodeAddr` |
| `AspisRR223Node.lean` | `NodeSepModel` |
| `AspisRR226Model.lean` | `gameNK` |
| `AspisRR228View.lean` | `GoodK` |
| `AspisRR296Segment.lean` | `countedSegment` |
| `AspisRR312Segment.lean` | `originSegment` |
| `AspisRR314Budget.lean` | `askReads` |
| `AspisRR317Fuel.lean` | `remainingAsks` |
| `AspisRR49WellFormed.lean` | `Build.valid` |
| `AspisRR50TreeCoverage.lean` | `TreeBuild.valid` |
| `AspisRR54RootsBuilt.lean` | `RootRead` |
| `AspisRR59SemanticDefiners.lean` | `NodeDefinition` |
| `AspisRR64MissingLabelSHA2.lean` | `terminal` |
| `AspisRR80DescentAudit.lean` | `buildAddress` |
| `AspisRR84HonestRunsClassified.lean` | `ReadOfKind` |
| `AspisRR86RootsAudit.lean` | `buildProgram` |
| `AspisRR87RealCall.lean` | `prefixLog`, `rootValue`, `realProgram` |
| `AspisRR89SymbolicTree.lean` | `uniformValue`, `uniformLog`, `uniformProgram` |
| `AspisRRKS14Model.lean` | `oldNode` |
| `AspisRRKS7Campaign.lean` | `PassExpected` |
| `AspisRRKS8Trace.lean` | `ConsumedBy` |

The requested terminal consumer remains unported. Its five declarations in `AspisRR165TerminalEnd.lean` all fix `dV_aspisR33` in the experiment:

1. `reused_inclusion` (`:29`).
2. `reused_mass_composition` (`:59`).
3. `residual_bound_one` (`:93`).
4. `RR_end_one_collision_charged` (`:130`).
5. `RR_end_one_collision_duplicate_reuse` (`:166`).

The per-submission and summed freshness comparisons still require the decision-parametric execution-prefix and selected-block correspondence, including the reuse predicate on the matching prefix. The old-decision versions are not substituted. The final campaign bound here is about `nodeCampaignWin` of `prodNKAt`, not the terminal-arm event of `genNKAt`.
