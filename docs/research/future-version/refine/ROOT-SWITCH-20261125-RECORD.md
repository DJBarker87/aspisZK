NOT landable alone: the fund lanes (1,559 modules) are not walked; the deployed-verifier refinement certificates (about 1,262 modules) are deferred and not verified at the new format.

HAND BACK: AspisRRKS94NodeTables.nodeC_recorded_table_mismatch

Full statement:
```lean
theorem nodeC_recorded_table_mismatch (l r d : State) :
    let log := [(AspisRR.RoundKS9.nodeC 0xFF l r, d)]
    BinMerkleRecordedLog.nodes log = [] ∧
      ∃ cs, BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) d = some cs
```

One focused compile of the unchanged branch source; no proof edit or new proof idea attempted. Repair would require a statement change outside the recorded changes or a new proof idea. Source left out of the change.

Exact failure / goal:
```text
AspisRRKS94NodeTables.lean:16:38: error(lean.unknownIdentifier): Unknown identifier `AspisRR.RoundKS60.old_parser_rejects_nodeC`
AspisRRKS94NodeTables.lean:16:2: error: unsolved goals
case left
l r d : State
⊢ BinMerkleNodeCodec.parse (RoundKS9.nodeC 255 l r) = none
'AspisRR.RoundKS94.nodeC_recorded_table_mismatch' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

HAND BACK: AspisRRKS9Campaign.nodeInput_not_separated

Full statement:
```lean
theorem nodeInput_not_separated : ¬ NodeSep
```

One focused compile of the unchanged branch source; no proof edit or new proof idea attempted. Repair would require a statement change outside the recorded changes or a new proof idea. Source left out of the change.

Exact failure / goal:
```text
AspisRRKS9Campaign.lean:52:29: error(lean.unknownIdentifier): Unknown identifier `AspisRR.RoundKS6.node_class_inhabited`
AspisRRKS9Campaign.lean:52:9: error: Tactic `rcases` failed: `x✝ : ?m.4` is not an inductive datatype
'AspisRR.RoundKS9.nodeInput_not_separated' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.forall2_addr' depends on axioms: [propext, Quot.sound]
'AspisRR.RoundKS9.chain_addr' depends on axioms: [propext, Quot.sound]
'AspisRR.RoundKS9.merged_weight0' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.mergedAll_weight0' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.dV_weight0' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.pass_weight3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.pass_expected_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.campaign_attacker_count5' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.verifierCharge40_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.campaign_D4_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKS9.campaign_sep_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Target not yet established. This lane switches four canonical layout modules to the 55cb79f7f51 bytes, the canonical AspisX1 Funs/Types to the item-29 emission, and applies the accepted S1/S2/S3 source repairs and oracle weakening. It removes the authorized legacy bridges and projected_visit_received. Duplicate previous-format copies are retained. No new proof idea is claimed.

Base: `0cd1979c508325a085920011a4bc39b3455a7072` on `aspis/root-switch-20261125`; the fetched origin/future-version was this same commit. The source application is committed at `352963587ca2ac9a08067cf647c5c4c795448e3e`; `b731a3c63bd` removes the orphaned doc comment left by the received-theorem deletion. Every scratch source matched the frozen original at its canonical branch path: zero RE-DERIVED files. S1 base: 5cc3a4f02447acb872d8a0f680103d6d6dedc652; S2 base: d6c7451ac875774fbdc056b4cba374a03a92d610; S3 base: 139ee4df0a71f7540a5ae37c1c7eae13618716f2. The three AspisHonestOracle* files were checked against the S1 base as well.

The landing lead walks the 1,559 fund modules in X21 on these branch bytes; until then they are NOT verified at the new format. FUND-CONE.txt is copied byte for byte from G-FUND-CONE.txt. The 1,262 deployed-verifier refinement certificates and neighbours in DEFERRED-AT-NEW-FORMAT.tsv were proved against the previous layout and emission, are NOT re-verified at the item-29 format, are in no resolution manifest for the switched format, and must be walked before the refinement lane resumes or before any of them is cited. No fund, deferred or privacy-only sources were edited or compiled. PRIVACY-CONE.tsv is empty under the supplied partition. The privacy lead owns its five prepared layout restatements; its reported 1,139 successful modules are supplied context, not evidence established here.

Canonical source mapping and byte provenance:

| Module | Origin of new bytes | Canonical destination | SHA256 after |
|---|---|---|---|
| AspisRR84SourceWidths | `git:55cb79f7f513537bb1f8f8b272808aa87f0d9bd2:docs/research/future-version/lean/refine/AspisRR84SourceWidths.lean` | `docs/research/future-version/lean/refine/AspisRR84SourceWidths.lean` | `e384cce80db75c5fa5b7d817c72e5cbaa7dc4e3478018a9351ef97f0bd1b2339` |
| AspisRRObligationConcreteGrammar | `git:55cb79f7f513537bb1f8f8b272808aa87f0d9bd2:docs/research/future-version/lean/refine/AspisRRObligationConcreteGrammar.lean` | `docs/research/future-version/lean/refine/AspisRRObligationConcreteGrammar.lean` | `37db4156f7b457292b34bf96b03c48f8aedfbfd55a9893b92ba426454d0149f3` |
| AspisX1.Funs | `scratch-src/AspisX1.Funs.lean` | `evidence/aspis-extraction-20261112/x20-disc/host-record/joint-sources/AspisX1/Funs.lean` | `8f4741019fe1e02425bfc58b35831f13faec0c88bc4939e2eb55281b9af9b7bc` |
| AspisX1.Types | `scratch-src/AspisX1.Types.lean` | `evidence/aspis-extraction-20261112/x20-disc/host-record/joint-sources/AspisX1/Types.lean` | `05c41ca584777f1db93834ea6c04e1bad7ddc7794de5bddb70304478b7cf182b` |
| BinMerkle32Path | `git:55cb79f7f513537bb1f8f8b272808aa87f0d9bd2:docs/research/100bit-spend-path-20261013/lean/BinMerkle32Path.lean` | `evidence/aspis-extraction-20261112/x6-ported-src/BinMerkle32Path.lean` | `427bc8c5b0c6099ca78daa8a99d4e67e3455c4dd2fe06635fa9c91091a10bc24` |
| BinMerkleNodeCodec | `git:55cb79f7f513537bb1f8f8b272808aa87f0d9bd2:docs/research/100bit-spend-path-20261013/lean/BinMerkleNodeCodec.lean` | `evidence/aspis-extraction-20261112/x6-ported-src/BinMerkleNodeCodec.lean` | `071d2bfd644ba75316a5afda1de2c4f0a2ebf83675828c92ba290d57f1f3b64b` |

Phase A and A-ROOT-DIFF.patch identify the two original layout paths under docs/research/100bit-spend-path-20261013/lean/. Those exact blobs at 55cb79f7f513537bb1f8f8b272808aa87f0d9bd2 went to the X20 canonical x6-ported-src/BinMerkle32Path.lean and BinMerkleNodeCodec.lean paths shown above; the old 100bit copies were not changed. The other two layout blobs went to their identically named canonical refine paths. BinGrammar and BinSharedGrammarBridge were resolved from the manifest to x6-ported-src, and their before bytes matched their frozen originals. Sparse-checkout omissions were read from git blobs, never treated as absent sources.

AspisX1.FunsExternal is unchanged; the item-29 package and canonical closure copies are byte-identical: `7acc6ea638f979468d64a2c7e5ab5cc1d70812258318efdfffd1a190ce4510ad`.
AspisX1.TypesExternal is unchanged; the item-29 package and canonical closure copies are byte-identical: `0ccf622d3e5dc341a3cb7558c56a148fbcfa07043f77f8a77f3783b31b0c35e3`.

F1 dependency comparison (accepted F-CLOSURE-DIFF.tsv; these are constant-closure sizes):

| Final theorem | Landed | Switched | Differing constants |
|---|---:|---:|---:|
| single_pass_final | 6014 | 6014 | 9 |
| campaign_D4_final | 5074 | 5074 | 0 |
| campaign_bound_final | 5074 | 5074 | 0 |
| campaign_count_final | 5122 | 5122 | 0 |
| campaign_split_final | 5580 | 5580 | 0 |

The four campaign theorems' statements depend on no changed definition; single_pass_final's printed statement is unchanged but its MEANING changes through these nine node-layout constants:

- `AspisR1.BinMerkle32Path.childByte` (type, value).
- `AspisR1.BinMerkle32Path.childByte._proof_3` (only-in-one).
- `AspisR1.BinMerkle32Path.childByte._proof_4` (type).
- `AspisR1.BinMerkle32Path.childByte._proof_5` (only-in-one).
- `AspisR1.BinMerkle32Path.childByte._proof_6` (only-in-one).
- `AspisR1.BinMerkle32Path.nodeBytes` (value).
- `AspisR1.BinMerkle32Path.nodeInput` (value).
- `AspisR1.BinMerkle32Path.nodeInput._proof_1` (only-in-one).
- `AspisR1.BinMerkleNodeCodec.readChildren` (value).

WITNESS WEAKENING: absorb_answer gains label ≠ 255. A new-format node input whose left child ends in a zero byte is byte-identical to an absorb input with label 255. The universal old answer therefore cannot be retained with the new node oracle. The exact before/after contract and full oracle definition are generated below. The six production applications are ordinary_row (160+i with i<40), row31_blocks (191), query_literal (191), initial_bounded (160), reseed_bounded (186), and ordinary_trace (160+i with i<40); none used label 255, and their statements remain unchanged.

node_charge_le_label and node_decodes_class retain their statements but are VACUOUS at the new layout: their decoding premise is impossible because separator byte 255 exceeds the label bound 199. node_eq_absorb has a different decomposition, with label 255 and a 32-byte payload; its exact statement change follows below. parent_frame, parent_refines, parent_deployed_refines and parent_refines_bytes have unchanged printed heads but now use four-part parentParts (tag, left, separator, right); these restored bridges are not final removals.

The older salt rounds independently retain nodeAddrT (τ) = [τ] ++ bytes l ++ bytes r, length 65 (AspisRRSalt9Trees), beside nodeC = [0x12] ++ bytes l ++ [0xFF] ++ bytes r (AspisRRSalt46Grammar). The old default-tag projection bridges do not establish agreement with the new Fixed constructor.

The removed separated_zero_answer, honest_oracle_node_mismatch and replay_node_prefix_mismatch are FINDINGS about the old-versus-new mismatch, retained at the previous source revision; they are not disowned. The fourth-pass label-255 collision diagnostic and node_nonzero are preserved experiment-only findings, not repository deletions: WitnessCollision was never a canonical branch module and has no last-containing repository commit. Its node_is_absorb byte collision remains meaningful; node_forced_answer uses the former universal contract and is not a theorem of the weakened contract. Their exact inventoried statements are retained below.

The last-containing ancestor for each repository removal is the base commit above; the last source-edit commit is listed per declaration. The previous-format campaign closure stays pinned by x20-rr-ksc-final-resolution.json at 85bf2ebd5fd011754732b1accf3b647826853d80. The S2/S3 removals also retain their frozen bases and full statements in the generated inventory.

evidence by source fingerprint against the scratch measurement plus focused compiles; a coherent rebuild from a fresh clone is owed and is not claimed

EVIDENCE.tsv covers 5471 set-specific occurrences: 5470 equal source hashes, 1 unequal, zero unequal import lists. The unequal source is solely the authorized removal in AspisRRSalt44Received. The fresh branch reverse cone has 5603 modules and no modules beyond G-PARTITION.tsv. Accepted measurement: S1 1,824 compiled / 0 failed; S2 1,956 cone modules compiled / 0 failed (plus two support modules); S3 1,686 compiled / 3 failed. A failed or removed declaration receives no successful reuse claim. EVIDENCE.tsv records accepted status and attempt identifiers separately from hash equality.

Full project dependency source audit: `[{"set": "S1", "project_import_closure": 3120, "mismatches": 0}, {"set": "S2", "project_import_closure": 3563, "mismatches": 0}, {"set": "S3", "project_import_closure": 3292, "mismatches": 1}]`. The only mismatch is the authorized received-theorem removal; no additional changed dependency requires recompilation. Package/toolchain objects are reused from the accepted environment and not freshly rebuilt.

Focused host results: 202 compiler invocations, classification counts `{'COMPILED': 190, 'ENV-OTHER': 9, 'HAND-BACK': 3}`. COMPILE-RESULTS.json retains every exact target, source revision, hash, attempt, exit, wall time, peak RSS, swaps, cgroup peak, no-swap limits, admission reservation and axiom output. One scope at a time; MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. The initial host free-space preflight was 66.3 GiB, checked again before every compile. UNRESOLVED-OWNER.tsv lists every ENV-OTHER module and its error; these environment failures were not investigated. No such module is claimed verified.

Final per-module outcomes (superseded attempts remain in the raw receipts): `{"final_classes": {"COMPILED": 190, "ENV-OTHER": 7, "HAND-BACK": 2}, "final_failures": ["AspisP1AccRound4Audit", "AspisP1AccRound7VerifierAudit", "AspisRRKS113EvalTable", "AspisRRKS94NodeTables", "AspisRRKS9Campaign", "AspisRRKSC4Ordinary", "AspisRRKSC4Raw", "AspisRRKSC4Reads", "AspisSemBRound5Audit"], "invocation_classes": {"COMPILED": 190, "ENV-OTHER": 9, "HAND-BACK": 3}, "invocations": 202, "source_revisions": ["803acb18e27dd387212abeb7f548d79dea58cfd9", "b731a3c63bdb91cdeb05ecde8899ad7307774e68"], "unique_modules": 199}`. The received syntax failure was corrected by removing its orphaned doc comment; the two salt-155 import failures were resolved after compiling the previously failed salt-153 sources. Those retries changed the source or available dependency evidence. No unchanged full regression was rerun.

One recompile of AspisRRKSC5Final from branch bytes, with the five #check and #print axioms commands appended in the temporary overlay: five-statement character-for-character comparison `{'single_pass_final': True, 'campaign_D4_final': True, 'campaign_bound_final': True, 'campaign_count_final': True, 'campaign_split_final': True}`; axioms `["'AspisRR.RoundKSC5.single_pass_final' depends on axioms: [propext, Classical.choice, Quot.sound]", "'AspisRR.RoundKSC5.campaign_D4_final' depends on axioms: [propext, Classical.choice, Quot.sound]", "'AspisRR.RoundKSC5.campaign_bound_final' depends on axioms: [propext, Classical.choice, Quot.sound]", "'AspisRR.RoundKSC5.campaign_count_final' depends on axioms: [propext, Classical.choice, Quot.sound]", "'AspisRR.RoundKSC5.campaign_split_final' depends on axioms: [propext, Classical.choice, Quot.sound]"]`. No whitespace normalization was applied. FINAL-COMPARISON.json contains the exact comparison.

No new extraction, SBF rebuild, Rust rebuild, whole-manifest replay, fund verification or deployed-verifier refinement verification was run or claimed. Runtime, adversarial and reproducible-build gates are not rerun for these Lean source edits. The definitive coherent fresh-clone run is owed after the lanes land. x22-root-switch-resolution.json is an import-closed source-resolution inventory, not a claim of that rebuild.

Files changed by class: `{"EMISSION": 2, "EMISSION-RESTATED": 4, "EMISSION-RESTATED+LAYOUT-ARITHMETIC+LEGACY-REMOVED": 1, "EMISSION-RESTATED+LEGACY-REMOVED": 1, "EMISSION-RESTATED+LEGACY-REMOVED+OLD-STATEMENT-RESTATED": 1, "LAYOUT-ARITHMETIC": 15, "LAYOUT-ARITHMETIC+LEGACY-REMOVED": 1, "LAYOUT-ARITHMETIC+OLD-STATEMENT-RESTATED": 3, "LAYOUT-ROOT": 4, "LEGACY-DEPENDENT-REMOVAL": 1, "LEGACY-REMOVED": 15, "OLD-STATEMENT-RESTATED": 6, "WITNESS-REDESIGN": 6}`. CHANGES.tsv and apply.py verify before/base/after hashes; STALE-COPIES.tsv lists every retained noncanonical copy.

Generated declaration inventory. Input hashes: `{"F-PATCHES.tsv": "e224d202c5e891d207830e8207ae68e219b3e07fec3053f89c58166dfb461f91", "PATCHES.tsv": "1e12d763aa63cfd86956139e7d447013e11e85c7e8427a697beb269913f1bfa6", "SUMMARY-E.md": "b315a54e2d755baa55cc45fd0d02eb8667c5d95bd58c1563ba482961cd236609"}`. PATCHES.tsv/F-PATCHES.tsv identify operation history; the Complete declaration inventory determines the final before/after pairs, avoiding classification of temporarily removed then restored declarations as final removals. DECLARATIONS.json carries the patch-row provenance.

Landing checks: review_landing.py returned exit 0 at `34637f9765083598db3144d8087e837eac295bcb`; no unsound constructs, raised limits, identifier hits, binary identifier hits or coauthor trailers. All 60 changed Lean hashes have exit-0 evidence entries, of which 59 are inherited scratch fingerprint evidence. The generic review did not credit environment-specific X20/X21 or bind-first entries; its heuristic does not replace this lane's stated evidence method and limits. The separate pre-push identifier check ran un-piped and returned exit 0 with zero file or commit-message hits. Manifest recomputation and git diff --check passed. CHECKS.json records these results.

## ADDED-EMISSION-RESTATED — S1 — AspisX1.Funs.aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP

Before:
```lean
[absent]
```

After:
```lean
def aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP : Std.U8
```

## ADDED-LAYOUT-ARITHMETIC — S1,S2,S3 — AspisRRKS6Node.classCap_rawRow_absorb_sep

Before:
```lean
[absent]
```

After:
```lean
theorem classCap_rawRow_absorb_sep {M Cv : Type} {L : Nat} (params : Params M Cv L)
    (pub : UnifiedSampler.Public L) (st : State) (payload : Bytes) (hd : payload.length ≤ params.D) :
    AspisPerStep.RowCharge.classCap
      (AspisPerStep.RowCharge.rawRow pub (absorbA params st 255 payload hd).toBytes) = 0
```

## ADDED-LAYOUT-ARITHMETIC — S1,S2,S3 — AspisRRKS6Node.rawRow_absorb_exact

Before:
```lean
[absent]
```

After:
```lean
theorem rawRow_absorb_exact {M Cv : Type} {L : Nat} (params : Params M Cv L)
    (pub : UnifiedSampler.Public L) (st : State)
    (label : AspisV8R19.DuplexFrames.Byte) (payload : Bytes) (hd : payload.length ≤ params.D) :
    AspisPerStep.RowCharge.rawRow pub (absorbA params st label payload hd).toBytes =
      UnifiedLabels.row label
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelBody.level_body_finish

Before:
```lean
theorem level_body_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot tag idx nxt at_ w i index =
      .ok (.done (some (w, at_), idx, nxt))
```

After:
```lean
theorem level_body_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot tag sep idx nxt at_ w i index =
      .ok (.done (some (w, at_), idx, nxt))
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelBody.level_loop_finish

Before:
```lean
theorem level_loop_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag w i index =
      .ok (some (w, at_), idx, nxt)
```

After:
```lean
theorem level_loop_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag sep w i index =
      .ok (some (w, at_), idx, nxt)
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelBody.level_loop_unfold

Before:
```lean
theorem level_loop_unfold (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag : Array U8 1#usize)
    (w i : Usize) (index : U32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag w i index = (do
        let flow ← aspis_r1_cost_probe.multiproof.merged_level_loop.body
          (dig H) () cur n slot tag idx nxt at_ w i index
        match flow with
        | .done r => .ok r
        | .cont (is, vs, a, width, cursor, carried) =>
          aspis_r1_cost_probe.multiproof.merged_level_loop
            (dig H) () is cur vs n slot a tag width cursor carried)
```

After:
```lean
theorem level_loop_unfold (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag sep w i index = (do
        let flow ← aspis_r1_cost_probe.multiproof.merged_level_loop.body
          (dig H) () cur n slot tag sep idx nxt at_ w i index
        match flow with
        | .done r => .ok r
        | .cont (is, vs, a, width, cursor, carried) =>
          aspis_r1_cost_probe.multiproof.merged_level_loop
            (dig H) () is cur vs n slot a tag sep width cursor carried)
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelBoundary.merged_level_loop_start

Before:
```lean
theorem merged_level_loop_start (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) :
    aspis_r1_cost_probe.multiproof.merged_level (dig H) () idx cur nxt n slot at_ =
    aspis_r1_cost_probe.multiproof.merged_level_loop (dig H) () idx cur nxt n slot at_
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) 0#usize 0#usize
      (if 0 < n.val then idx.val[0]! else 0#u32)
```

After:
```lean
theorem merged_level_loop_start (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) :
    aspis_r1_cost_probe.multiproof.merged_level (dig H) () idx cur nxt n slot at_ =
    aspis_r1_cost_probe.multiproof.merged_level_loop (dig H) () idx cur nxt n slot at_
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) 0#usize 0#usize
      (if 0 < n.val then idx.val[0]! else 0#u32)
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelLoop.level_loop_model

Before:
```lean
theorem level_loop_model (fuel : Nat) (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (inputBound : i.val ≤ n.val) (bound : n.val ≤ 22)
    (enoughFuel : n.val-i.val ≤ fuel) (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevel fuel (pendingLive idx cur n.val i.val index)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none => ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level_loop
        (dig H) () idx cur nxt n slot at_
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) w i index =
        .ok (none,idx',nxt')
    | some (out,remaining) => ∃ idx' nxt' w' at',
        aspis_r1_cost_probe.multiproof.merged_level_loop
          (dig H) () idx cur nxt n slot at_
          (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) w i index =
          .ok (some (w',at'),idx',nxt') ∧
        livePrefix idx' nxt' w'.val = livePrefix idx nxt w.val ++ out ∧
        w'.val = w.val+out.length ∧ w'.val ≤ 22 ∧ at'.val ≤ slot.val.length ∧
        remaining = (slot.val.map byteOf).drop at'.val
```

After:
```lean
theorem level_loop_model (fuel : Nat) (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (inputBound : i.val ≤ n.val) (bound : n.val ≤ 22)
    (enoughFuel : n.val-i.val ≤ fuel) (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevel fuel (pendingLive idx cur n.val i.val index)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none => ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level_loop
        (dig H) () idx cur nxt n slot at_
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) w i index =
        .ok (none,idx',nxt')
    | some (out,remaining) => ∃ idx' nxt' w' at',
        aspis_r1_cost_probe.multiproof.merged_level_loop
          (dig H) () idx cur nxt n slot at_
          (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) w i index =
          .ok (some (w',at'),idx',nxt') ∧
        livePrefix idx' nxt' w'.val = livePrefix idx nxt w.val ++ out ∧
        w'.val = w.val+out.length ∧ w'.val ≤ 22 ∧ at'.val ≤ slot.val.length ∧
        remaining = (slot.val.map byteOf).drop at'.val
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelStep.level_body_paired

Before:
```lean
theorem level_body_paired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val+1 < n.val)
    (sibling : idx.val[i.val+1]! = index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) idx nxt at_ w i index =
      .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
        putDigest nxt w.val (parentDigest H cur.val[i.val]! cur.val[i.val+1]!),
        at_, Usize.wrapping_add w 1#usize, Usize.wrapping_add i 2#usize,
        if i.val+2 < n.val then idx.val[i.val+2]! else 0#u32))
```

After:
```lean
theorem level_body_paired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val+1 < n.val)
    (sibling : idx.val[i.val+1]! = index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
      .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
        putDigest nxt w.val (parentDigest H cur.val[i.val]! cur.val[i.val+1]!),
        at_, Usize.wrapping_add w 1#usize, Usize.wrapping_add i 2#usize,
        if i.val+2 < n.val then idx.val[i.val+2]! else 0#u32))
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelStep.level_body_unpaired

Before:
```lean
theorem level_body_unpaired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (unpaired : i.val+1 < n.val → idx.val[i.val+1]! ≠ index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) idx nxt at_ w i index =
      if at_.val+32 ≤ slot.val.length then
        .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
          putDigest nxt w.val (if index &&& 1#u32 = 0#u32 then
            hashSlices H (Array.to_slice cur.val[i.val]!) (siblingSlice slot at_.val)
            else hashSlices H (siblingSlice slot at_.val) (Array.to_slice cur.val[i.val]!)),
          Usize.wrapping_add at_ 32#usize, Usize.wrapping_add w 1#usize,
          Usize.wrapping_add i 1#usize,
          if i.val+1 < n.val then idx.val[i.val+1]! else 0#u32))
      else .ok (.done (none, idx, nxt))
```

After:
```lean
theorem level_body_unpaired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (unpaired : i.val+1 < n.val → idx.val[i.val+1]! ≠ index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
      if at_.val+32 ≤ slot.val.length then
        .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
          putDigest nxt w.val (if index &&& 1#u32 = 0#u32 then
            hashSlices H (Array.to_slice cur.val[i.val]!) (siblingSlice slot at_.val)
            else hashSlices H (siblingSlice slot at_.val) (Array.to_slice cur.val[i.val]!)),
          Usize.wrapping_add at_ 32#usize, Usize.wrapping_add w 1#usize,
          Usize.wrapping_add i 1#usize,
          if i.val+1 < n.val then idx.val[i.val+1]! else 0#u32))
      else .ok (.done (none, idx, nxt))
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelStep.nodeSlices

Before:
```lean
def nodeSlices (left right : Slice U8) : Parts :=
  Array.to_slice (Array.make 3#usize [
    Array.to_slice (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    left, right])
```

After:
```lean
def nodeSlices (left right : Slice U8) : Parts :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    left, Array.to_slice (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]), right])
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleLevelTransition.level_body_model_step

Before:
```lean
theorem level_body_model_step (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    ∃ flow,
      aspis_r1_cost_probe.multiproof.merged_level_loop.body
        (dig H) () cur n slot
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]) idx nxt at_ w i index =
        .ok flow ∧ levelStepRelation H idx cur nxt n slot at_ w i index flow
```

After:
```lean
theorem level_body_model_step (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    ∃ flow,
      aspis_r1_cost_probe.multiproof.merged_level_loop.body
        (dig H) () cur n slot
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
        .ok flow ∧ levelStepRelation H idx cur nxt n slot at_ w i index flow
```

## EMISSION-RESTATED — S1,S2,S3 — AspisMerkleNodes.parentParts

Before:
```lean
def parentParts (left right : DigestBytes) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    Aeneas.Std.Array.to_slice left, Aeneas.Std.Array.to_slice right])
```

After:
```lean
def parentParts (left right : DigestBytes) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    Aeneas.Std.Array.to_slice left,
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]),
    Aeneas.Std.Array.to_slice right])
```

## EMISSION-RESTATED — S1,S2,S3 — AspisRRKS6Node.node_eq_absorb

Before:
```lean
theorem node_eq_absorb (c : BinMerkle32Path.Children) (h : c 0 ⟨31, by norm_num⟩ = 0) :
    BinMerkle32Path.nodeInput c =
      bytes (stateOfBytes (BinMerkle32Path.nodeInput c)) ++ [0, c 1 ⟨0, by norm_num⟩] ++
        (BinMerkle32Path.nodeInput c).drop 34 ∧
    ((BinMerkle32Path.nodeInput c).drop 34).length = 31
```

After:
```lean
theorem node_eq_absorb (c : BinMerkle32Path.Children) (h : c 0 ⟨31, by norm_num⟩ = 0) :
    BinMerkle32Path.nodeInput c =
      bytes (stateOfBytes (BinMerkle32Path.nodeInput c)) ++ [0, (255 : Fin 256)] ++
        (BinMerkle32Path.nodeInput c).drop 34 ∧
    ((BinMerkle32Path.nodeInput c).drop 34).length = 32
```

## EMISSION-RESTATED — S1 — AspisX1.Funs.aspis_r1_cost_probe.multiproof.merged_level

Before:
```lean
def aspis_r1_cost_probe.multiproof.merged_level
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (idx : Array Std.U32 22#usize)
  (cur : Array (Array Std.U8 32#usize) 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) («at» : Std.Usize) :
  Result ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) ×
    (Array (Array Std.U8 32#usize) 22#usize))
  := do
  let index ← if n > 0#usize
                then Array.index_usize idx 0#usize
                else ok 0#u32
  aspis_r1_cost_probe.multiproof.merged_level_loop aspis_coredigestDigest32Inst
    hash idx cur nxt n slot «at»
    (Array.make 1#usize [ aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG ])
    0#usize 0#usize index
```

After:
```lean
def aspis_r1_cost_probe.multiproof.merged_level
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (idx : Array Std.U32 22#usize)
  (cur : Array (Array Std.U8 32#usize) 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) («at» : Std.Usize) :
  Result ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) ×
    (Array (Array Std.U8 32#usize) 22#usize))
  := do
  let index ← if n > 0#usize
                then Array.index_usize idx 0#usize
                else ok 0#u32
  aspis_r1_cost_probe.multiproof.merged_level_loop aspis_coredigestDigest32Inst
    hash idx cur nxt n slot «at»
    (Array.make 1#usize [ aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG ])
    (Array.make 1#usize [ aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP ])
    0#usize 0#usize index
```

## EMISSION-RESTATED — S1 — AspisX1.Funs.aspis_r1_cost_probe.multiproof.merged_level_loop.body

Before:
```lean
def aspis_r1_cost_probe.multiproof.merged_level_loop.body
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (cur : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) (tag : Array Std.U8 1#usize)
  (idx : Array Std.U32 22#usize) (nxt : Array (Array Std.U8 32#usize) 22#usize)
  («at» : Std.Usize) (w : Std.Usize) (i : Std.Usize) (index : Std.U32) :
  Result (ControlFlow ((Array Std.U32 22#usize) × (Array (Array Std.U8
    32#usize) 22#usize) × Std.Usize × Std.Usize × Std.Usize × Std.U32)
    ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) × (Array
    (Array Std.U8 32#usize) 22#usize)))
```

After:
```lean
def aspis_r1_cost_probe.multiproof.merged_level_loop.body
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (cur : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) (tag : Array Std.U8 1#usize)
  (sep : Array Std.U8 1#usize) (idx : Array Std.U32 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) («at» : Std.Usize)
  (w : Std.Usize) (i : Std.Usize) (index : Std.U32) :
  Result (ControlFlow ((Array Std.U32 22#usize) × (Array (Array Std.U8
    32#usize) 22#usize) × Std.Usize × Std.Usize × Std.Usize × Std.U32)
    ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) × (Array
    (Array Std.U8 32#usize) 22#usize)))
```

## EMISSION-RESTATED-SAME-PRINTED-HEAD — S1 — AspisMerkleLevelBody.parent_refines_bytes

Before:
```lean
theorem parent_refines_bytes (H : Oracle) (left right old : DigestBytes) :
    (dig H).digest_into () (parentParts left right) old =
      .ok (bytesOf (H (AspisR1.BinMerkle32Path.nodeInput
        (AspisR1.OracleDecisionMultiTree.children (stateOf left) (stateOf right)))))
```

After:
```lean
theorem parent_refines_bytes (H : Oracle) (left right old : DigestBytes) :
    (dig H).digest_into () (parentParts left right) old =
      .ok (bytesOf (H (AspisR1.BinMerkle32Path.nodeInput
        (AspisR1.OracleDecisionMultiTree.children (stateOf left) (stateOf right)))))
```

## EMISSION-RESTATED-SAME-PRINTED-HEAD — S1 — AspisMerkleNodes.parent_deployed_refines

Before:
```lean
theorem parent_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right))))
```

After:
```lean
theorem parent_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right))))
```

## EMISSION-RESTATED-SAME-PRINTED-HEAD — S1 — AspisMerkleNodes.parent_frame

Before:
```lean
theorem parent_frame (left right : State) :
    flatten (parentParts (bytesOf left) (bytesOf right)) =
      nodeInput (children left right)
```

After:
```lean
theorem parent_frame (left right : State) :
    flatten (parentParts (bytesOf left) (bytesOf right)) =
      nodeInput (children left right)
```

## EMISSION-RESTATED-SAME-PRINTED-HEAD — S1 — AspisMerkleNodes.parent_refines

Before:
```lean
theorem parent_refines (H : Oracle) (left right : State) (old : DigestBytes) :
    (dig H).digest_into () (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right))))
```

After:
```lean
theorem parent_refines (H : Oracle) (left right : State) (old : DigestBytes) :
    (dig H).digest_into () (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right))))
```

## EMISSION-SWITCH — S1 — AspisX1.Funs.aspis_r1_cost_probe.multiproof.merged_level_loop

Before:
```lean
def aspis_r1_cost_probe.multiproof.merged_level_loop
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (idx : Array Std.U32 22#usize)
  (cur : Array (Array Std.U8 32#usize) 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) («at» : Std.Usize) (tag : Array Std.U8 1#usize)
  (w : Std.Usize) (i : Std.Usize) (index : Std.U32) :
  Result ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) ×
    (Array (Array Std.U8 32#usize) 22#usize))
```

After:
```lean
def aspis_r1_cost_probe.multiproof.merged_level_loop
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (idx : Array Std.U32 22#usize)
  (cur : Array (Array Std.U8 32#usize) 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) («at» : Std.Usize) (tag : Array Std.U8 1#usize)
  (sep : Array Std.U8 1#usize) (w : Std.Usize) (i : Std.Usize)
  (index : Std.U32) :
  Result ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) ×
    (Array (Array Std.U8 32#usize) 22#usize))
```

## LEGACY-DEPENDENT-REMOVAL — branch — AspisRRSalt44Received.projected_visit_received

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `d73ba94ffc2b1a2eb8ab5b703df5ad944f933340`.

Before:
```lean
theorem projected_visit_received {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun) (n i off j k : Nat)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off).filterMap TreeEvent.toDefault) :
    let l := stageLeaf D tape v.history m y c id root H k
    Round50.receivedAt x v.history r j l.address (H l.address) = l.label
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRR317Mismatch.replay_node_prefix_mismatch

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3cc3494a7c51a14101861109300d8df16ffc2bce`.

Before:
```lean
theorem replay_node_prefix_mismatch :
    let H := AspisRefine.HonestCausalSchedule.H
    let old := AspisRR.Fixed.nodeAddress 0 0
    let sep := AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0
    let p : OriginProgram State := .ask old (fun v => .done v)
    originEval H (replayOrigin [(sep,H sep)] p) ≠
      originEval H (replayOrigin [(old,H old)] p)
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRRKS110Fixture.honest_oracle_node_mismatch

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `54047264ce5432c7b83b536d3f74bf3f99f041b9`.

Before:
```lean
theorem honest_oracle_node_mismatch :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) ≠
      HonestCausalSchedule.H (AspisRR.Fixed.nodeAddress 0 0)
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRRKS110Fixture.separated_zero_answer

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `54047264ce5432c7b83b536d3f74bf3f99f041b9`.

Before:
```lean
theorem separated_zero_answer :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) =
      HonestOracle.code 0xFF
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — AspisRRKS5Leaf.node_class

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `d2650942c2089f8078174401048dfc48dec686cc`.

Before:
```lean
theorem node_class (c : BinMerkle32Path.Children) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none) :
    c 0 ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (c 1 ⟨0, by norm_num⟩).val ∧
      (c 1 ⟨0, by norm_num⟩).val ≤ 199
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2 — AspisRRKS60Codec.old_child_target_rejects_nodeC

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `40d06b075f66e614468d51c6ff5f58544ae9139a`.

Before:
```lean
theorem old_child_target_rejects_nodeC (j : Fin 2) (l r : State) :
    BinRawByteCollisionTargets.child j (nodeC 0xFF l r) = none
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2 — AspisRRKS60Codec.old_parser_rejects_nodeC

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `40d06b075f66e614468d51c6ff5f58544ae9139a`.

Before:
```lean
theorem old_parser_rejects_nodeC (l r : State) :
    BinMerkleNodeCodec.parse (nodeC 0xFF l r) = none
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — AspisRRKS6Node.absorb_eq_node

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem absorb_eq_node (s : State) (l : AspisV8R19.DuplexFrames.Byte) (d : Bytes)
    (hd : d.length = 31) (h0 : s ⟨0, by norm_num⟩ = 0x12) :
    ∃ c : BinMerkle32Path.Children, c 0 ⟨31, by norm_num⟩ = 0 ∧ c 1 ⟨0, by norm_num⟩ = l ∧
      BinMerkle32Path.nodeInput c = bytes s ++ [0, l] ++ d
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — AspisRRKS6Node.nodeInput_nodeOf

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem nodeInput_nodeOf (b : Bytes) (hl : b.length = 65) (h0 : b.getD 0 0 = 0x12) :
    BinMerkle32Path.nodeInput (nodeOf b) = b
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — AspisRRKS6Node.node_class_slot

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem node_class_slot (slot : Fin 2) (sib : BinMerkle32Path.Children)
    (cur : BinMerkle32Path.Digest) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal
      (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild slot sib cur)) T ≠ none) :
    (slot = 0 ∧ cur ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (sib 1 ⟨0, by norm_num⟩).val ∧
        (sib 1 ⟨0, by norm_num⟩).val ≤ 199) ∨
    (slot = 1 ∧ sib 0 ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (cur ⟨0, by norm_num⟩).val ∧
        (cur ⟨0, by norm_num⟩).val ≤ 199)
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — AspisRRKS6Node.node_decodes_of_row_frame

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem node_decodes_of_row_frame (s : State) (n : Nat) (h1 : 1 ≤ n) (h31 : n ≤ 31)
    (h26 : n ≠ 26) (d : Bytes) (hd : d.length ≤ p.D) (T : Table Bytes State)
    (h0 : s ⟨0, by norm_num⟩ = 0x12)
    (h : AspisRows40.FinalStarts.decFinal (absorbA p s (p.lbl n) d hd).toBytes T ≠ none)
    (d' : Bytes) (hd' : d'.length = 31) :
    ∃ c : BinMerkle32Path.Children, c 0 ⟨31, by norm_num⟩ = 0 ∧
      c 1 ⟨0, by norm_num⟩ = p.lbl n ∧
      AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRRKS6Witness.node_class_inhabited

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem node_class_inhabited :
    ∃ (T : Table Bytes State) (c : BinMerkle32Path.Children),
      c 0 ⟨31, by norm_num⟩ = 0 ∧ (c 1 ⟨0, by norm_num⟩).val = 161 ∧
        AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRRKS6Witness.witnessChildren

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
def witnessChildren : BinMerkle32Path.Children
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2 — AspisRRKS6Witness.witnessChildren_spec

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `f0dd23b785ecdd61346c2aabad38afe580281afa`.

Before:
```lean
theorem witnessChildren_spec :
    witnessChildren 0 ⟨31, by norm_num⟩ = 0 ∧ witnessChildren 1 ⟨0, by norm_num⟩ = p.lbl 1 ∧
      BinMerkle32Path.nodeInput witnessChildren = bytes x1 ++ [0, p.lbl 1] ++ d1
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt11Node.nodeInputsPT_eq_map

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `903bc93e981535168a253e78b78f7f40e2fc2044`.

Before:
```lean
theorem nodeInputsPT_eq_map (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a t tree),
      nodeInputsPT τ a t tree s = (nodeInputsP a t tree s).map (swapHead τ)
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt11TreeT.logT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `903bc93e981535168a253e78b78f7f40e2fc2044`.

Before:
```lean
theorem logT_default (a : Nat → Bytes) (t : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples a t tree) :
    logT 0x12 a t tree s = PartialTree.log a t tree s
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt11TreeT.programT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `903bc93e981535168a253e78b78f7f40e2fc2044`.

Before:
```lean
theorem programT_default (leafAddress : Nat → Bytes) (tree : Round176.HashTree) :
    programT 0x12 leafAddress tree = Round176.HashTree.program leafAddress tree
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt34Tree.build_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3611a2a88ad2cc42d6c18bd853242424c19b56bf`.

Before:
```lean
theorem build_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    build 0x12 σ base K root n i off = indexedBuild σ base K root n i off
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt34Tree.events_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3611a2a88ad2cc42d6c18bd853242424c19b56bf`.

Before:
```lean
theorem events_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    events 0x12 .C1 σ base K root n i off = indexedEvents σ base K root n i off
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt34Tree.program_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3611a2a88ad2cc42d6c18bd853242424c19b56bf`.

Before:
```lean
theorem program_default (σ : Leaf → Nat → State) (base : Leaf) (n i : Nat) :
    program 0x12 σ base n i = indexedProgram σ base n i
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt34Tree.run_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3611a2a88ad2cc42d6c18bd853242424c19b56bf`.

Before:
```lean
theorem run_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    run 0x12 .C1 .C1 σ base K n = indexedRun σ base K n
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt34Tree.value_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `3611a2a88ad2cc42d6c18bd853242424c19b56bf`.

Before:
```lean
theorem value_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    value 0x12 σ base K n i = indexedValue σ base K n i
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt35Events.default_reads

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `6b531328aa5b8678d3e52bd3c829c4c308a3b586`.

Before:
```lean
theorem default_reads (x : Public) (e : TreeEvent) (old : SEvent)
    (h : e.toDefault = some old) : e.reads = allReads x old.erase
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt44Projection.projected_reads

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `d73ba94ffc2b1a2eb8ab5b703df5ad944f933340`.

Before:
```lean
theorem projected_reads (x : Public) (es : List TreeEvent)
    (projectable : ∀ e ∈ es, ∃ old, e.toDefault = some old) :
    allReads x ((es.filterMap TreeEvent.toDefault).flatMap SEvent.erase) =
      es.flatMap TreeEvent.reads
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt44Projection.projected_stage_consistent

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `d73ba94ffc2b1a2eb8ab5b703df5ad944f933340`.

Before:
```lean
theorem projected_stage_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) (r : SRun)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).filterMap TreeEvent.toDefault) :
    ∀ av ∈ allReads x r.erase.events, av.2 = K av.1
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt45Reads.default_tree_reads

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `af371bc8b2e8c9f53b47caa1c6bcbfb569e6c232`.

Before:
```lean
theorem default_tree_reads (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) (x : Public) :
    allReads x ((treeEvents 0x12 family id leaf K n i off).filterMap
      TreeEvent.toDefault |>.flatMap SEvent.erase) =
      (treeEvents 0x12 family id leaf K n i off).flatMap TreeEvent.reads
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt68Terminal.terminal_old

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `e44fbbb627719f61d1ad9026f347f56ccdd4b41a`.

Before:
```lean
theorem terminal_old : terminal (nodeAddrT 0x12) = AspisR33.dV_aspisR33
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt68Visit.old_installed

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `e44fbbb627719f61d1ad9026f347f56ccdd4b41a`.

Before:
```lean
theorem old_installed {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    genI (nodeAddrT 0x12) D tape C dec = genR3I (nodeAddrT 0x12) D tape C dec
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S3 — AspisRRSalt94Terminal.missingLabel_old

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `a0e61e987b828eeb8111988c28020d5ec3890731`.

Before:
```lean
theorem missingLabel_old (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :     missingLabel (nodeAddrT 0x12) D z ↔ Round64.MissingLabelSHA2 D z
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt9Trees.famLogT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `c7198a92811bd25bdde09e0357d8c4abf9f42d4a`.

Before:
```lean
theorem famLogT_default (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ n i, famLogT 0x12 f pay σ K n i = famLog f pay σ K n i
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt9Trees.famValueT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `c7198a92811bd25bdde09e0357d8c4abf9f42d4a`.

Before:
```lean
theorem famValueT_default (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ n i, famValueT 0x12 f pay σ K n i = famValue f pay σ K n i
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt9Trees.nodeAddrT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `c7198a92811bd25bdde09e0357d8c4abf9f42d4a`.

Before:
```lean
theorem nodeAddrT_default (l r : State) : nodeAddrT 0x12 l r = Fixed.nodeAddress l r
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S2,S3 — AspisRRSalt9Trees.treeLogT_default

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `c7198a92811bd25bdde09e0357d8c4abf9f42d4a`.

Before:
```lean
theorem treeLogT_default (h : S.nodeTag = 0x12) (t : S.Tape) (H : Bytes → State)
    (m k f : Nat) : S.treeLogT t H m k f = S.toCampaignShape3.treeLog t H m k f
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — BinSharedGrammarBridge.node_eq

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `37cccb97b2eae608bc3890682a4af8af806d65d9`.

Before:
```lean
theorem node_eq (cs : Children) : nodeInput cs = AspisR1.SharedBinaryRecordGrammar.nodeInput cs
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — BinSharedGrammarBridge.node_uint8_eq

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `37cccb97b2eae608bc3890682a4af8af806d65d9`.

Before:
```lean
theorem node_uint8_eq (cs : Children) :
    (nodeInput cs).map (fun b => b.val.toUInt8) =
      AspisR1.SharedBinaryRecordGrammar.nodeInput (fun j i => (cs j i).val.toUInt8)
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — BinSharedGrammarBridge.shared_node_length

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `37cccb97b2eae608bc3890682a4af8af806d65d9`.

Before:
```lean
theorem shared_node_length (cs : Children) : (AspisR1.SharedBinaryRecordGrammar.nodeInput cs).length = 65
```

After:
```lean
[removed]
```

## LEGACY-REMOVED — S1,S2,S3 — BinSharedGrammarBridge.shared_node_ne_leaf

Last containing commit: `0cd1979c508325a085920011a4bc39b3455a7072`; last source-edit commit: `37cccb97b2eae608bc3890682a4af8af806d65d9`.

Before:
```lean
theorem shared_node_ne_leaf (cs : Children) (tag : Byte) (packed salt : List Byte) :
    AspisR1.SharedBinaryRecordGrammar.nodeInput cs ≠ AspisR1.SharedBinaryRecordGrammar.leafInput tag packed salt
```

After:
```lean
[removed]
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisMerkleNodes.nodeBytes_children

Before:
```lean
theorem nodeBytes_children (left right : State) :
    nodeBytes (children left right) = bytes left ++ bytes right
```

After:
```lean
theorem nodeBytes_children (left right : State) :
    nodeBytes (children left right) = bytes left ++ [0xFF] ++ bytes right
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR177Campaign.address_width

Before:
```lean
theorem address_width (leafAddress : Nat → Bytes) (width : ∀ i, (leafAddress i).length = 514)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (tree.address leafAddress H).length = 514 ∨ (tree.address leafAddress H).length = 65
```

After:
```lean
theorem address_width (leafAddress : Nat → Bytes) (width : ∀ i, (leafAddress i).length = 514)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (tree.address leafAddress H).length = 514 ∨ (tree.address leafAddress H).length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR177Campaign.cell_address_width

Before:
```lean
theorem cell_address_width (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i).length = 514 ∨ (cellAddress tape H a i).length = 65
```

After:
```lean
theorem cell_address_width (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i).length = 514 ∨ (cellAddress tape H a i).length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR203Split.nodeAddress_length

Before:
```lean
theorem nodeAddress_length (l r : State) : (Fixed.nodeAddress l r).length = 65
```

After:
```lean
theorem nodeAddress_length (l r : State) : (Fixed.nodeAddress l r).length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206AliasG.alias_facts

Before:
```lean
theorem alias_facts (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    TT.leaves.Nodup ∧
    (∀ p ∈ TT.leaves, ∀ q ∈ TT.leaves, aOf C τ H m lb p = aOf C τ H m lb q → p = q) ∧
    (∀ p ∈ TT.leaves, (aOf C τ H m lb p).length ≠ 65) ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isNone)).length ≤ 2 ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isSome)).length ≤
      262142
```

After:
```lean
theorem alias_facts (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    TT.leaves.Nodup ∧
    (∀ p ∈ TT.leaves, ∀ q ∈ TT.leaves, aOf C τ H m lb p = aOf C τ H m lb q → p = q) ∧
    (∀ p ∈ TT.leaves, (aOf C τ H m lb p).length ≠ 66) ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isNone)).length ≤ 2 ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isSome)).length ≤
      262142
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206AliasL.alias_bad

Before:
```lean
theorem alias_bad (tree : Round176.HashTree) (hnd : tree.leaves.Nodup)
    (hinj : ∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q)
    (hlen : ∀ p ∈ tree.leaves, (a p).length ≠ 65) (s : PartialTree.Samples a st tree)
    (h : ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
      PartialTree.log a st tree s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst) :
    ¬ (vi a st tree).Nodup ∨ Bad a st tree s
```

After:
```lean
theorem alias_bad (tree : Round176.HashTree) (hnd : tree.leaves.Nodup)
    (hinj : ∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q)
    (hlen : ∀ p ∈ tree.leaves, (a p).length ≠ 66) (s : PartialTree.Samples a st tree)
    (h : ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
      PartialTree.log a st tree s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst) :
    ¬ (vi a st tree).Nodup ∨ Bad a st tree s
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206AliasL.dup_vall

Before:
```lean
theorem dup_vall : ∀ (tree : Round176.HashTree),
    tree.leaves.Nodup → (∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q) →
    (∀ p ∈ tree.leaves, (a p).length ≠ 65) →
    ∀ s : PartialTree.Samples a st tree,
      ¬ ((PartialTree.log a st tree s).map Prod.fst).Nodup → ¬ (vall a st tree s).Nodup
```

After:
```lean
theorem dup_vall : ∀ (tree : Round176.HashTree),
    tree.leaves.Nodup → (∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q) →
    (∀ p ∈ tree.leaves, (a p).length ≠ 66) →
    ∀ s : PartialTree.Samples a st tree,
      ¬ ((PartialTree.log a st tree s).map Prod.fst).Nodup → ¬ (vall a st tree s).Nodup
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206Node.NHm_append

Before:
```lean
theorem NHm_append (a : Nat → Bytes) (st : Table Bytes State) (A B : List Bytes)
    (hB : ∀ y ∈ B, y.length ≠ 65) : NHm a st (A ++ B) = NHm a st A
```

After:
```lean
theorem NHm_append (a : Nat → Bytes) (st : Table Bytes State) (A B : List Bytes)
    (hB : ∀ y ∈ B, y.length ≠ 66) : NHm a st (A ++ B) = NHm a st A
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206Node.nodeInputsP_len

Before:
```lean
theorem nodeInputsP_len (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a t tree),
      ∀ x ∈ nodeInputsP a t tree s, x.length = 65
```

After:
```lean
theorem nodeInputsP_len (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a t tree),
      ∀ x ∈ nodeInputsP a t tree s, x.length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR206Node.stepP_len

Before:
```lean
theorem stepP_len (tape : Nat → State) (K : Bytes → State) (a : Nat) :
    ∀ e ∈ (stepP tape K a).1, e.1.length ≠ 65
```

After:
```lean
theorem stepP_len (tape : Nat → State) (K : Bytes → State) (a : Nat) :
    ∀ e ∈ (stepP tape K a).1, e.1.length ≠ 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR209Post.indexedLog_length

Before:
```lean
theorem indexedLog_length (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ (n i : Nat), ∀ e ∈ Round163Core.indexedLog σ b K n i, e.1.length = 514 ∨ e.1.length = 65
```

After:
```lean
theorem indexedLog_length (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ (n i : Nat), ∀ e ∈ Round163Core.indexedLog σ b K n i, e.1.length = 514 ∨ e.1.length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — AspisRR211Inv.tree_log_len_staged

Before:
```lean
theorem tree_log_len_staged {n : Nat} (x : XN n TT)
    (inj : Function.Injective (tauEquiv n (tauX x)).2) (c : Fin n) (a : Nat → Bytes)
    (ha : ∀ i (hi : i < KL), a i = LA (x.2.1 (c, ⟨i, hi⟩)))
    (e : Bytes × State)
    (he : e ∈ PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c))) :
    e.1.length = 514 ∨ e.1.length = 65
```

After:
```lean
theorem tree_log_len_staged {n : Nat} (x : XN n TT)
    (inj : Function.Injective (tauEquiv n (tauX x)).2) (c : Fin n) (a : Nat → Bytes)
    (ha : ∀ i (hi : i < KL), a i = LA (x.2.1 (c, ⟨i, hi⟩)))
    (e : Bytes × State)
    (he : e ∈ PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c))) :
    e.1.length = 514 ∨ e.1.length = 66
```

## OLD-STATEMENT-RESTATED — S1,S2 — AspisRR216Node.nodeAddress_getD_right

Before:
```lean
theorem nodeAddress_getD_right (l r : State) (k : Nat) (hk : k < 32) (d : AspisV8R19.DuplexFrames.Byte) :
    (AspisRR.Fixed.nodeAddress l r).getD (33 + k) d = r ⟨k, hk⟩
```

After:
```lean
theorem nodeAddress_getD_right (l r : State) (k : Nat) (hk : k < 32) (d : AspisV8R19.DuplexFrames.Byte) :
    (AspisRR.Fixed.nodeAddress l r).getD (34 + k) d = r ⟨k, hk⟩
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — BinGrammar.nodeInput_slices

Before:
```lean
theorem nodeInput_slices (cs : Children) :
    nodeInput cs = (0x12 : Byte) :: (List.ofFn (cs 0) ++ List.ofFn (cs 1))
```

After:
```lean
theorem nodeInput_slices (cs : Children) :
    nodeInput cs = (0x12 : Byte) :: (List.ofFn (cs 0) ++ [0xFF] ++ List.ofFn (cs 1))
```

## OLD-STATEMENT-RESTATED — S1,S2,S3 — BinGrammar.node_ne_length

Before:
```lean
theorem node_ne_length (cs : Children) (record : List Byte)
    (hlen : record.length ≠ 65) : nodeInput cs ≠ record
```

After:
```lean
theorem node_ne_length (cs : Children) (record : List Byte)
    (hlen : record.length ≠ 66) : nodeInput cs ≠ record
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — AspisRR84SourceWidths.Signature

Before:
```lean
def Signature (k : Kind) (a : Bytes) : Prop :=
  match k with
  | .leaf => octet a 0 = 16 ∧ a.length % 32 = 2
  | .node => octet a 0 = 18 ∧ a.length = 65
  | .initial => octet a 0 = 85 ∧ octet a 13 = 82 ∧ octet a 32 = 84 ∧ 75 ≤ a.length
  | .reseed => octet a 0 = 85 ∧ a.length = 62
  | .semantic => octet a 32 = 0 ∧ a.length % 32 = 7
  | .opening => octet a 32 = 0 ∧ a.length % 32 = 6
  | .squeeze => octet a 32 = 1 ∧ a.length = 33
  | .advance => octet a 32 = 2 ∧ a.length = 33
  | .tagged => octet a 0 = 97 ∧ 2 < octet a 32 ∧ 33 < a.length
  | .publicDigest => (octet a 0 = 0 ∨ octet a 0 = 1) ∧ a.length % 4 = 0
  | .binding => octet a 0 = 85 ∧ octet a 13 = 51 ∧ a.length % 4 = 0
```

After:
```lean
def Signature (k : Kind) (a : Bytes) : Prop :=
  match k with
  | .leaf => octet a 0 = 16 ∧ a.length % 32 = 2
  | .node => octet a 0 = 18 ∧ a.length = 66
  | .initial => octet a 0 = 85 ∧ octet a 13 = 82 ∧ octet a 32 = 84 ∧ 75 ≤ a.length
  | .reseed => octet a 0 = 85 ∧ a.length = 62
  | .semantic => octet a 32 = 0 ∧ a.length % 32 = 7
  | .opening => octet a 32 = 0 ∧ a.length % 32 = 6
  | .squeeze => octet a 32 = 1 ∧ a.length = 33
  | .advance => octet a 32 = 2 ∧ a.length = 33
  | .tagged => octet a 0 = 97 ∧ 2 < octet a 32 ∧ 33 < a.length
  | .publicDigest => (octet a 0 = 0 ∨ octet a 0 = 1) ∧ a.length % 4 = 0
  | .binding => octet a 0 = 85 ∧ octet a 13 = 51 ∧ a.length % 4 = 0
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — AspisRRObligationConcreteGrammar.nodeAddress

Before:
```lean
def nodeAddress (left right : State) : Bytes := [0x12] ++ bytes left ++ bytes right
```

After:
```lean
def nodeAddress (left right : State) : Bytes := [0x12] ++ bytes left ++ [0xFF] ++ bytes right
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — BinMerkle32Path.childByte

Before:
```lean
def childByte (children : Children) (i : Fin 64) : Byte
```

After:
```lean
def childByte (children : Children) (i : Fin 65) : Byte
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — BinMerkle32Path.childByte_operand

Before:
```lean
[absent]
```

After:
```lean
theorem childByte_operand (children : Children) (child : Fin 2) (byte : Fin 32) :
    childByte children ⟨child.val * 33 + byte.val, by omega⟩ = children child byte
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — BinMerkle32Path.nodeInput_length

Before:
```lean
theorem nodeInput_length (children : Children) : (nodeInput children).length = 65
```

After:
```lean
theorem nodeInput_length (children : Children) : (nodeInput children).length = 66
```

## ROOT-LAYOUT-SWITCH — S1,S2,S3 — BinMerkleNodeCodec.readChildren

Before:
```lean
def readChildren (input : List Byte) : Children :=
  fun child byte => (input[1 + child.val * 32 + byte.val]?).getD 0
```

After:
```lean
def readChildren (input : List Byte) : Children :=
  fun child byte => (input[1 + child.val * 33 + byte.val]?).getD 0
```

## WITNESS-DIAGNOSTIC — S1 — E-WitnessAudit.node_sum_left_injective

Before:
```lean
[absent: diagnostic addition]
```

After:
```lean
theorem node_sum_left_injective (right : State) :
    Function.Injective (fun left : State => fun j => left j + right j)
```

## WITNESS-DIAGNOSTIC — S1 — E-WitnessAudit.node_sum_right_injective

Before:
```lean
[absent: diagnostic addition]
```

After:
```lean
theorem node_sum_right_injective (left : State) :
    Function.Injective (fun right : State => fun j => left j + right j)
```

## WITNESS-DIAGNOSTIC-HISTORICAL — S1 — WitnessCollision.node_forced_answer

Before:
```lean
[absent: diagnostic addition]
```

After:
```lean
theorem node_forced_answer :
    HonestCausalSchedule.H (AspisRR.Fixed.nodeAddress 0 0) = HonestOracle.code 255
```

## WITNESS-DIAGNOSTIC-HISTORICAL — S1 — WitnessCollision.node_is_absorb

Before:
```lean
[absent: diagnostic addition]
```

After:
```lean
theorem node_is_absorb : AspisRR.Fixed.nodeAddress 0 0 =
    absorb (bytes prefixState) 255 (bytes (0 : State))
```

## WITNESS-DIAGNOSTIC-HISTORICAL — S1 — WitnessCollision.node_nonzero

Before:
```lean
[absent: diagnostic addition]
```

After:
```lean
theorem node_nonzero : HonestCausalSchedule.H (AspisRR.Fixed.nodeAddress 0 0) ≠ 0
```

## WITNESS-REDESIGN — S1 — AspisHonestOracle.absorb_answer

Before:
```lean
theorem absorb_answer (blocks : Fin 8 → State) (st : State) (label : Fin 256) (payload : Bytes) :
    oracle blocks (absorb (bytes st) label payload) = absorbed label
```

After:
```lean
theorem absorb_answer (blocks : Fin 8 → State) (st : State) (label : Fin 256) (payload : Bytes)
    (hlabel : label ≠ 255) :
    oracle blocks (absorb (bytes st) label payload) = absorbed label
```

## WITNESS-REDESIGN — S1 — AspisHonestOracle.oracle

Before:
```lean
def oracle (blocks : Fin 8 → State) (a : Bytes) : State :=
  if a.length = 33 then
    if h : 240 ≤ (a.getD 0 0).val ∧ (a.getD 0 0).val < 248 then
      if a.getD 32 0 = 1 then blocks ⟨(a.getD 0 0).val-240, by omega⟩
      else if a.getD 32 0 = 2 then code ⟨(a.getD 0 0).val+1, by omega⟩ else 0
    else 0
  else if a.getD 32 1 = 0 then absorbed (a.getD 33 0) else 0
```

After:
```lean
def oracle (blocks : Fin 8 → State) (a : Bytes) : State :=
  if a.length = 66 ∧ a.getD 0 0 = 18 ∧ a.getD 33 0 = 255 then
    fun j => a.getD (1+j.val) 0 + a.getD (34+j.val) 0
  else if a.length = 33 then
    if h : 240 ≤ (a.getD 0 0).val ∧ (a.getD 0 0).val < 248 then
      if a.getD 32 0 = 1 then blocks ⟨(a.getD 0 0).val-240, by omega⟩
      else if a.getD 32 0 = 2 then code ⟨(a.getD 0 0).val+1, by omega⟩ else 0
    else 0
  else if a.getD 32 1 = 0 then absorbed (a.getD 33 0) else 0
```

