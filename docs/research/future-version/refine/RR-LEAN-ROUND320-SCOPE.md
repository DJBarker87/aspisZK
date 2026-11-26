FORMAT CHECK: the proved frontier `campaign_work_bound_all` uses `item29Node = RoundKS9.nodeC 0xFF` and `decision separatedNode`; no previous-format input/decision is used through an old-instance lemma. `RR_end_NK` and the terminal-arm target are not proved.

U5, performed after the focused Lean work, without compilation. This is a source dependency audit of the proved frontier, not a claim that every declaration in imported historical modules has been ported.

U1 honest-stack inventory:

| Previous stack | Port or status |
|---|---|
| `Round163Core.indexedValue`, `indexedLog`, `indexedProgram` | Node parameter throughout `AspisRR320Tree`; value, trace, and issued program share it. |
| `indexedBuild`, `indexedEvents`, `indexedRun` | Parameter propagated to all root values, child labels, events and build witnesses; explicit old instances. |
| `Repaired.frameAddress`, `PVSim.Round23.eventReads`, `step`, `execute`, `Round47.replay` | New `frameAddress`, `eventReads`, `eventStep`, `step`, `execute`, `replay` interpret both structured and ordinary node frames using the parameter. Cache, opening, conflict and programming behaviour retained; explicit old instances. |
| `Round87.frameFor`, `queryEvent` | New parameterised frame reconstruction and query-event construction, including chain and challenge events. The old versions occur only in old-instance proofs. |
| `jointLog`, `jointRun`, `jointFinish`, `jointProgram`, `jointCode` | Ported in `AspisRR320Honest`, including replay-oracle recovery and every use of the new tree root. |
| `codeAt`, `code`, `publishedCodeAt`, `publishedCode`, `Round196.callCodeN` | Ported; height 18 selected by `publishedCode`, as before. `codeAt` covers arbitrary height. Old `code` is its height-18 instance and need not be used by the endpoint. |
| `Round163Core.rootOf`, `publish`, `Round155.proofInput` | Reused as format-independent data functions: marker lookup, result/reply update and proof-message construction. They do not interpret node inputs or select a verifier decision. |
| `genNKAt`, `prodNKAt`, `originProdNKAt`, structural ask budget | New concrete instances in `AspisRR320Model` use the parameterised honest code and the shared decision parameter. Existing generic game/segment/ask recursions are reused. |
| `publishedRuns`, `callRunsN`, provider/law and honest-classification stack | Not assumed of the ported code. Their new-grammar instances remain open for U4. The campaign route and count bounds do not require them. |
| `Round47.drawn`, `source`, `trace`, `opened`, `scope`, `pole`, `commit`, `publication`, `path`, `own` | Unported structured observers still interpret old erased node frames; they are not used to claim new-grammar freshness. |
| `NodeReceipt.address`, `TreeBuild.valid`, `Frame.node`, `ReadOfKind`, receipts and authentication consumers | Old declarations fix the previous frame interpreter. New-grammar versions and their execution/observer joins remain U4 obligations. |

Generic and property-dependent lemmas:

- `indexed_eval`, log/event lengths, build root/event arithmetic, consistency, replay-oracle recovery, `joint_eval`, publication's issued-log equation, all old-instance equations, generic counted-prefix lengths and campaign replay/telescoping require no node property.
- `indexedValue_salt` is a generic equality with `RoundSalt46.value`; it does not assume either node grammar. The chosen node is definitionally `RoundKS9.nodeC 0xFF`, so no privacy adapter is involved.
- `item29_node_injective` is derived from `RoundKS23.node_injective`. It supplies the node authentication property; it does not assert that an old-grammar authentication theorem has transported to the new execution.
- `item29_node_length` is `nodeC_length` at 0xFF. The leaf-versus-node counterexample uses length 514 versus 66. Other width-exclusion obligations in the old classification stack must be proved when that stack is ported.
- `item29_node_separated` is `nodeC_ff_separated`. It and the final decoder's proved domain equality give `item29_NodeDec_none` at every table. Leaves are separately dead. No coverage or adversary-content assumption occurs in `indexed_route_zero`, `call_route_sharp` or `routeMass_sharp`.
- The chain envelope is independent of the tree's node function and root value. It is applied once per call. The shared decision parameter makes occurrence replay and verifier-boundary accounting generic; the final instantiation uses only `decision separatedNode`.

Narrow frontier dependencies checked:

1. The execution cone is `callCodeN → publishedCode/publishedCodeAt → codeAt/jointCode → jointProgram/jointFinish → indexedProgram/indexedRun/indexedEvents/indexedBuild/indexedValue` and the new `replay`, `frameFor`, `queryEvent`. The generic node argument reaches every node interpretation in this cone.
2. `Round163Core.indexedLeaf/indexedAddress` are reused only for salted leaves. Their definitions contain no node input. `Round87.capture`, `extend`, `payload`, `Round77.buildProgram/buildLog/buildState`, `Round89.replayOracle` and the sampler helpers are likewise format-independent in this use.
3. `Round318.gameNKAt`, `countedSegmentAt`, `originSegmentAt`, `askReadsAt`, remaining-ask fuel and occurrence replay are generic in the honest code and decision. Their old-decision instances are unused.
4. The route proof uses the existing generic route-append/count helpers and the chain envelope. `honest_route_eq_old` is only a decoder-success-domain/weight equality, with no previous node input or verifier-execution equality. Its historical name does not change its statement.
5. The numerical proof reuses `Round319.cap_units`, `submission_units` and the purely arithmetic `collisionCharge`. It does not use `rawCallCharge`, `campaign_bound_NK_raw`, any previous honest code or any old decision.
6. The campaign endpoint and probability cap use `nodeCampaignWin`, whose extraction node and verifier decision are the item-29 node and separated decision.

Explicit exceptions and limitations:

- New-source occurrences of `Fixed.nodeAddress`, old `Round87.frameFor/queryEvent`, and old `Round47.replay` are confined to `_old` instance declarations and their proofs. None is used by the proved campaign frontier.
- `indexed_raw_reads` in `AspisRR320Tree` reuses `RoundSalt46.eventReads`. That generic helper's fallback still delegates to the old erased-event interpreter for ordinary events. This tree-only lemma is valid for the generated structured tree events, but is **not** used by the campaign frontier or asserted as a whole-call new-grammar interpreter. The actual honest call uses the new interpreter for all events.
- Historical imports contain old-format definitions and old proofs. This is not an old-format-free module-import inventory. Their presence is not a proved transport of freshness or terminal events.
- There is no final `RR_end_NK` declaration to audit. The five declarations of `AspisRR165TerminalEnd.lean` still fix the previous decision, and their observer/provider/classification stack is unported. No exception is silently allowed into a claimed final theorem, because that theorem is not claimed.

The format check closes the previous-node dependency of the proved numerical campaign frontier. It does not close U4 or establish the terminal-arm target.
