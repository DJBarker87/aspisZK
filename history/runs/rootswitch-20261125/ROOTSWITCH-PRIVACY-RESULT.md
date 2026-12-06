Cone 1,139 (909 first-walk + 230 certificate); compiled 1139 / failed 0 / blocked 0, pending 0; extra shared patches 0; restated privacy statements 5 (parent width 65 -> 66, right offset 33 -> 34, tag++left++right -> tag++left++[0xFF]++right); legacy-dependent privacy declarations 0; headlines audited 32/32, statements changed 0, bounds/counts unchanged, axiom lists changed 0 (0 UNMEASURED); added auxiliary premise none -> publicWidth_added : P % 4 = 0, headline premises unchanged; client emission: cone 1292, compiled 1292 / failed 0 / blocked 0 / pending 0; code-attached headlines re-audited 6/6, changed 0, unmeasured 0.

Recording snapshot: `b8902262ac4bc85abaeb5366355f2d53068fc198`. This is a scratch-overlay result on proposed root bytes: it becomes a source change only when the soundness lead lands the roots. Target not established.

The inclusive cone adds BinMerkle32Path itself to the supplied 908-row first-walk table; all other rows match. The three manifests contribute 909 first-walk, zero extra prerequisite and 230 certificate modules. Non-cone objects are used by reference from accepted unified receipts; the overlay guard forbids cone fallback.

Host preflight: 3573 staged source hashes checked; 2434 non-cone source receipts checked. Current free space: 66.909 GiB. Per-target caps are 5G/6G, swap 0; the inherited Bin-only one-off remains restricted as documented in BUILD.md.

Receipts: 1168 calls; summed target wall 4034.97 s; maximum RSS 6188148 KiB; maximum recorded swap 0. Exact source revision, SHA-256, exit and normalized command are in LEDGER.tsv. Raw host output is retained only on the host.

The four selected privacy files retain the first-pass layout edits. RESTATED.tsv gives five old/new layout declarations, and ADDED.tsv names publicWidth_added on the new auxiliary lemma. No headline premise is added. UNSELECTED.tsv records the three non-P variants absent from the selection/manifests, LEAD TO CONFIRM. Three of the soundness lane’s nine patch modules occur here; SCRATCH-INPUTS.tsv records exact matching hashes and the six unused modules.

Layout repair attempts recorded: 0/200; emission repair attempts: 1/200, accepted. Failures are observations; after three distinct attempts on one goal, escalate it FOR THE STRONGER MODEL and continue independent work. The payment type and publication helper remain present in the item-29 emission after removal of their duplicate attachment. Every observed failed or blocked module is listed in RESULTS.tsv; compiler diagnostics are in FAILURES.tsv.

Certificate cone difference: 6 of the 236 certificate modules are outside the computed import cone and are retained by reference under method 1: `AspisPrivacyCertificate62aa`, `AspisPrivacyCertificate62ac`, `AspisPrivacyCertificate62h0`, `AspisPrivacyCertificate62ab`, `AspisPrivacyCertificate62ad`, `AspisPrivacyCertificate55aP`.

Four switched roots: `BinMerkle32Path` compiled, `BinMerkleNodeCodec` compiled, `AspisRRObligationConcreteGrammar` compiled, `AspisRR84SourceWidths` compiled.

Current failed modules: none.

Historical failure and accepted replacement: `BinHonestStartFrames` / `walk-01700` exit 1, wall 8.39 s, RSS 5633912 KiB, swap 0; `walk-01700-oneoff` exit 0, wall 11.85 s, RSS 6188148 KiB, swap 0. Old/new source SHA-256: eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d / eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d. Scope and Lean limits are recorded on both ledger rows.

Both layout and item-29 emission controllers completed.

Both walks and all scheduled headline audits are collected. The final source-closure check is recorded below.

Each headline row in HEADLINES-AFTER.tsv gives its file, recording commit, root list and ordered LEAN_PATH reference. No runtime suite, emission regeneration or package-wide regression was run. The client emission switch is recorded separately by emission_report.py.

Client emission continuation

client emission: cone 1292, compiled 1292 / failed 0 / blocked 0 / pending 0; code-attached headlines re-audited 6/6, changed 0, unmeasured 0.

Recording snapshot `c5860e2843f6753f33c10a3a17939d9c9c8f7bdd`. Immutable item-29 sources are from `49088c61414`; EMISSION-PREFLIGHT.json pins all four old/new file hashes. EMISSION-DIFF.tsv records 3,708 same declarations, 50 comment-only declarations, four changed declarations and three added declarations. The payment type and publication helper are additional declarations beyond the listed separator constant. No emission source was edited.

The 1,292-module reverse cone overlaps 180 modules in the 66-byte layout cone. Every reverse-cone module requires an accepted item-29 receipt with its transitive source-context hash; prior-layout objects cannot satisfy it. Six code-attached headlines are scheduled. The other 26 headline roots do not reach ProverAspis in the manifest import graph.

Host free space 101.254 GiB; controller completed; walk DONE True.

Emission receipts 1299; summed target wall 4117.56 s; peak RSS 5539460 KiB; maximum recorded swap 0. Exact per-target resources, revision, source hash and transitive context hash are in EMISSION-LEDGER.tsv.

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

Emission repair: `CompilerRowBindEntry32a` first failed because the payment type and publication helper were each declared twice. The two copied declaration bodies match the item-29 emission byte for byte. The single repair replaced the attachment with its existing import, leaving both declarations supplied by the emission; it added no premise or restated statement. The failed receipt `emit-02759-112143a8fc` had exit 1, wall 2.33 s, peak RSS 3258380 KiB, swap 0, revision `ed9d6324107184985fadd62f21d3639d3b34b7d3`, source SHA-256 `5fd6f89630519afe180730e7a1e25eb82016b64905745345e826fed4d2df1c6f`. Its accepted replacement `emit-02759-d3f29fb3fe` had exit 0, wall 1.95 s, peak RSS 3281140 KiB, swap 0, revision `e0b5b9e8a1a06dede415861a62f8cb100fa71ff5`, source SHA-256 `9403a847e028de65253e7c64ab9becabc2c502ec67c0e66d6670e8bd36dfa21f`. Both commands and the exact diagnostic are in EMISSION-LEDGER.tsv and EMISSION-FAILURES.tsv.

The six code-attached full statements, axiom lists, source files, recording commits, roots and path-order references are in EMISSION-HEADLINES-AFTER.tsv; comparisons are in EMISSION-HEADLINE-DIFF.tsv. All six headers, printed statements and axiom lists match their baselines. No bound or count changed.

Final source-closure checker output (full receipt and roots in CLOSURE.tsv):

```
commit c5860e2843f6753f33c10a3a17939d9c9c8f7bdd: roots 31, closure modules found 3603
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1436
```

The checker reports repository-wide duplicate module names; the overlay selection and path ordering are recorded in the manifests and BUILD.md. The ambiguity count is not a clean uniqueness result. Non-cone objects were reused by reference as authorized, so this is not a from-source replay of the entire closure. The closure receipt was run on the final Lean source tree; subsequent changes record evidence and documentation only.
