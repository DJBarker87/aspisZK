Cone 1,139 (909 first-walk + 230 certificate); compiled 1139 / failed 0 / blocked 0, pending 0; extra shared patches 0; restated privacy statements 5 (parent width 65 -> 66, right offset 33 -> 34, tag++left++right -> tag++left++[0xFF]++right); legacy-dependent privacy declarations 0; headlines audited 32/32, statements changed 0, bounds/counts unchanged, axiom lists changed 0 (0 UNMEASURED); added auxiliary premise none -> publicWidth_added : P % 4 = 0, headline premises unchanged; client emission: cone 1292, compiled 253 / failed 0 / blocked 0 / pending 1039; code-attached headlines re-audited 0/6, changed 0, unmeasured 6.

Recording snapshot: `9b2ff8cf5fa487660c2157f2fffe030cdceb6f60`. This is a scratch-overlay result on proposed root bytes: it becomes a source change only when the soundness lead lands the roots. Target not established.

The inclusive cone adds BinMerkle32Path itself to the supplied 908-row first-walk table; all other rows match. The three manifests contribute 909 first-walk, zero extra prerequisite and 230 certificate modules. Non-cone objects are used by reference from accepted unified receipts; the overlay guard forbids cone fallback.

Host preflight: 3573 staged source hashes checked; 2434 non-cone source receipts checked. Current free space: 67.112 GiB. Per-target caps are 5G/6G, swap 0; the inherited Bin-only one-off remains restricted as documented in BUILD.md.

Receipts: 1168 calls; summed target wall 4034.97 s; maximum RSS 6188148 KiB; maximum recorded swap 0. Exact source revision, SHA-256, exit and normalized command are in LEDGER.tsv. Raw host output is retained only on the host.

The four selected privacy files retain the first-pass layout edits. RESTATED.tsv gives five old/new layout declarations, and ADDED.tsv names publicWidth_added on the new auxiliary lemma. No headline premise is added. UNSELECTED.tsv records the three non-P variants absent from the selection/manifests, LEAD TO CONFIRM. Three of the soundness lane’s nine patch modules occur here; SCRATCH-INPUTS.tsv records exact matching hashes and the six unused modules.

Repair attempts recorded: 0/200. Failures are observations; after three distinct attempts on one goal, escalate it FOR THE STRONGER MODEL and continue independent work. No privacy declaration is deleted. Every observed failed or blocked module is listed in RESULTS.tsv; compiler diagnostics are in FAILURES.tsv.

Certificate cone difference: 6 of the 236 certificate modules are outside the computed import cone and are retained by reference under method 1: `AspisPrivacyCertificate62aa`, `AspisPrivacyCertificate62ac`, `AspisPrivacyCertificate62h0`, `AspisPrivacyCertificate62ab`, `AspisPrivacyCertificate62ad`, `AspisPrivacyCertificate55aP`.

Four switched roots: `BinMerkle32Path` compiled, `BinMerkleNodeCodec` compiled, `AspisRRObligationConcreteGrammar` compiled, `AspisRR84SourceWidths` compiled.

Current failed modules: none.

Historical failure and accepted replacement: `BinHonestStartFrames` / `walk-01700` exit 1, wall 8.39 s, RSS 5633912 KiB, swap 0; `walk-01700-oneoff` exit 0, wall 11.85 s, RSS 6188148 KiB, swap 0. Old/new source SHA-256: eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d / eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d. Scope and Lean limits are recorded on both ledger rows.

Layout controller status: completed; item-29 emission controller paused at a completed receipt barrier.

Walk controller DONE: True. All scheduled layout targets and headline audits are collected; the final closure check has not yet run.

Each headline row in HEADLINES-AFTER.tsv gives its file, recording commit, root list and ordered LEAN_PATH reference. No runtime suite, emission regeneration or package-wide regression was run. The client emission switch is recorded separately by emission_report.py.

Client emission continuation

client emission: cone 1292, compiled 253 / failed 0 / blocked 0 / pending 1039; code-attached headlines re-audited 0/6, changed 0, unmeasured 6.

Recording snapshot `cd3fca79264db6ed7f0b827dee7f16ddba4a8fec`. Immutable item-29 sources are from `49088c61414`; EMISSION-PREFLIGHT.json pins all four old/new file hashes. EMISSION-DIFF.tsv records 3,708 same declarations, 50 comment-only declarations, four changed declarations and three added declarations. The payment type and publication helper are additional declarations beyond the listed separator constant. No emission source was edited.

The 1,292-module reverse cone overlaps 180 modules in the 66-byte layout cone. Every reverse-cone module requires an accepted item-29 receipt with its transitive source-context hash; prior-layout objects cannot satisfy it. Six code-attached headlines are scheduled. The other 26 headline roots do not reach ProverAspis in the manifest import graph.

Host free space 66.957 GiB; controller paused at completed receipt barrier; walk DONE False.

Emission receipts 253; summed target wall 907.01 s; peak RSS 5539460 KiB; maximum recorded swap 0. Exact per-target resources, revision, source hash and transitive context hash are in EMISSION-LEDGER.tsv.

Current emission failures: none.

Item-29 client parent source, immutable emission bytes at 49088c61414.

The four input slices are tag, left child, separator, right child. The separator constant is 255; the tag constant is 18. The intended model match is BinMerkle32Path.nodeInput / AspisRR.Fixed.nodeAddress: [18] ++ left ++ [255] ++ right, length 66, right offset 34. This source comparison does not establish the dependent refinement theorem.

```lean
/-- [aspis_r1_cost_probe::multiproof::BINARY_NODE_TAG]
    Source: 'src/multiproof.rs', lines 21:0-21:37
    Visibility: public -/
@[global_simps, irreducible] def multiproof.BINARY_NODE_TAG : Std.U8 := 18#u8

/-- [aspis_r1_cost_probe::multiproof::BINARY_NODE_SEP]
    Source: 'src/multiproof.rs', lines 24:0-24:37
    Visibility: public -/
@[global_simps, irreducible] def multiproof.BINARY_NODE_SEP : Std.U8 := 255#u8

/-- [aspis_r1_cost_probe::multiproof::binary_parent]:
    Source: 'src/multiproof.rs', lines 52:0-54:1
    Visibility: public -/
def multiproof.binary_parent
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (left : Array Std.U8 32#usize) (right : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_TAG ]))
  let s1 ← lift (Array.to_slice left)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_SEP ]))
  let s3 ← lift (Array.to_slice right)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  aspis_coredigestDigest32Inst.digest hash s4
```

Client versus verifier declaration shapes, compared with the soundness lane's
D-EMISSION-DECLARATIONS.tsv:

| Declaration | Comparison |
|---|---|
| `BINARY_NODE_SEP` | Both provide `Std.U8` separator 255. |
| `binary_parent` | Client provides the standalone function above; the packaged verifier has no standalone counterpart. Its four digest slices match the verifier's node construction. |
| `merged_level_loop.body` | Heads agree in argument and result shape, including the one-byte `sep` argument. Both construct four slices in tag, left, separator, right order; sibling placement depends on child order. |
| `merged_level_loop` | Heads agree in argument and result shape, including `sep`, passed to the body. |
| `merged_level` | Heads agree in argument and result shape; both initialize the tag and separator arrays and pass them to the loop. |

This compares declaration and buffer shapes, not an execution refinement.
The newer soundness scratch tree was compared against every module in this
privacy manifest: its only three present modules are `BinGrammar`,
`BinSharedGrammarBridge`, and `AspisRR51HistoricalPath`, and all three
already match the selected scratch hashes. No lane-specific shared patch was
duplicated or dropped.

This is a scratch-overlay result on proposed root bytes. It becomes a source change only when the soundness lead lands the roots. Target not established.

Continuation checkpoint: controller paused at a completed receipt barrier, with no lane Lean child. The last accepted and acknowledged target is `I3UsizeLiteralAddition` (`emit-01508-9bb3576394`). This round accepted 30 further targets, with no failures or repair attempts. Host admission was delayed by eight occupied build slots; no cap was raised. The local collector stop sentinel is present. Inspect the host receipt and controller state before restarting; never repeat an accepted compile. Resume using the committed tools and a new round label:

```sh
python3 evidence/rootswitch-20261125/tools/emission_resume.py BUILD_USER@BUILD_HOST --start-stopped --round cont6
python3 -c 'from pathlib import Path; Path("/tmp/rootswitch-collector-stop").unlink(missing_ok=True)'
python3 evidence/rootswitch-20261125/tools/collect.py BUILD_USER@BUILD_HOST --phase emission
```

After the walk and repairs, complete the six emission headline audits, run the final closure check once, refresh both reports, commit and mirror the result.
