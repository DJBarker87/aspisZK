Project modules are rebuilt from committed sources; library objects (toolchain, Mathlib, Aeneas) are taken from the build host by reference and are not rebuilt by this recipe. A separate base recipe (artefact/build/base/) rebuilds the library objects from public pins; with it, 9,371 of 9,371 library objects are byte-identical to the ones used here.

certificate layer: 236 compiled / 0 failed / 0 blocked of 236; forks found: 0 new (3 inherited); headline statements changed: 0; headline axiom lists changed: 0; axiom rendering changes: 11 (whitespace only)

unified build: 3286 modules, 3286 compiled, 0 failed, 0 blocked; forks: 3; headline statements changed: 0; headline axiom lists changed: 0

Tool record, nothing proved. Final available-work record.

Source snapshot (consolidated evidence is in the recording commit): `c094df1fcf3c16207c0c2fca848cfbf5c65626d7`; branch `codex/pv-unify-20261125`. Every accepted compile has a committed LEDGER.tsv receipt before ACK. Accepted project objects are retained from this lane; no earlier project environment objects are used. All project source bytes are in this branch. No shared or emitted source is edited. No theorem statement, premise, standard-library row or axiom is added by a repair.

Forks retained for the selection owner (three codec theorem pairs remain forks under U4 even though the pinned importer accepts matching type/levels/group metadata). Full static differences and both source texts remain in UNIFY-DIFF.tsv and FORKS.tsv. Compiler dependency chains for every historical and unified root are in CODEC-IMPORTS.tsv; actual codec object metadata is in CODEC-DECLARATIONS.tsv.

The two privacy manifests yield 163 differing comparisons over 141 distinct shared modules, one more than the brief's 140. Counts: 74 DECLARATION DIFFERENCE, 2 comment or option only, 47 import-only, 40 proof-only. Every comparison is retained. STATIC-NOTES.md explains the code/composition source bindings. This is a static source comparison, distinct from an observed compile failure.

Fork 1: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.u64_emit_eq_index_encode`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
```

Fork 2: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.encode_toPublic_eq_wire_encode`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

/-- Encoding checks only the u64 index bound and (PIN2) the 32-byte lengths of
the binding fields (`WireOK`). In particular, malformed option
shapes and zero withdrawals can be emitted, although checked parsing rejects
them. The wire carrier's total encoder has a smaller input type. -/
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode
```

Fork 3: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.toPublic_wireOK`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination
```

Header metadata correction: four earlier BEFORE/AFTER source headers had been truncated by the extractor at a nested named-argument or bare-let assignment. HEADER-CORRECTIONS.tsv records every old reported header and its reconstructed full text, with unchanged original file/commit/SHA-256 pins. Both sides now use complete headers. Existing #check output was already full; no Lean compile or axiom audit was repeated for this correction.

Repairs (complete before/after text and source pins: UNIFY-REPAIRS.tsv; exact theorem statement comparison: REPAIR-INVARIANTS.tsv):

| Module | Kind | Status | Source commit | New SHA-256 | Added premises |
|---|---|---|---|---|---|
| TraceReadDecomposeP | fixture extension forced by a shared structure | compiled | 19df1f91f72301defbc199c6cf9a3253fe3ee697 | 8238d2a1c9f74cb9eb01c354aab42bded3c50e3073f625797da400bda162af01 | none |

U2 extends TraceReadDecomposeP.semanticPublic with exactly `pool := List.replicate 32 0`, `deploymentDomain := List.replicate 32 0`, and `destination := none`. These are neutral fixture fields for the selected shared structure. Dependants are compiled from their selected unchanged source unless individually listed as repaired. No fixture-dependent theorem statement is changed.

U1 failed/replacement receipts, side by side (all 5G/6G, swap 0; first calls -M5000, replacements -M5500):

| Module | Failed run: exit / wall / RSS KiB | Replacement: exit / wall / RSS KiB |
|---|---|---|
| ProverAspis.Funs | closure-00175: 134 / 129.95 s / 5122680 | emission-runner-match-1: 0 / 73.04 s / 5788484 |
| R1Line18Geometry | closure-00402: 1 / 24.07 s / 5120880 | geometry-runner-match-1: 0 / 14.89 s / 4985768 |

U1 BinHonestStartFrames one-off (identical selected x6 SHA-256 eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d): first u1-resume-01700, 5G/6G -M5500, exit 1, wall 8.63 s, RSS 5633740 KiB, swap 0; replacement bin-start-frames-oneoff-1, 7G/8G -M7000, exit 0, wall 9.59 s, RSS 5957128 KiB, swap 0. The isolated declaration was reject_row_zero at line 48. No source edit and no third attempt. The original continuation retains its in-memory failed state; a subsequent missing-target-only continuation consumes this accepted object.

The initial two-line Aeneas/Mathlib probe failed at -M5000 (exit 134, 9.17 s, RSS 6559040 KiB, swap 0); it was isolated and never repeated. It is outside the selected project-module count. No inference about the x20 Discriminant hunk is drawn from these failures. All later first-time project targets use their recorded -M5500 recipe. BinHonestStartFrames first uses 5G/6G -M5500; a named U1 one-off alone permits 7G/8G -M7000 after a memory failure. LEDGER.tsv records whether that exception was needed.

Final statuses for the 54 static candidate modules, without separate candidate compiles:

| Module | Outcome | Repairs | Failed dependants | Uncompiled dependants |
|---|---|---|---|---|
| AspisFormal.CircleFibreRoots | needed a repair | TraceReadDecomposeP | - | 0 |
| AspisRowStarts | compiled and every dependant compiled unchanged | - | - | 0 |
| AspisRowStarts40 | compiled and every dependant compiled unchanged | - | - | 0 |
| AspisRows40FinalStarts | compiled and every dependant compiled unchanged | - | - | 0 |
| AspisRows40Starts | compiled and every dependant compiled unchanged | - | - | 0 |
| BinHonestQueryBudget | compiled and every dependant compiled unchanged | - | - | 0 |
| D0InstanceAdmission | compiled and every dependant compiled unchanged | - | - | 0 |
| D0ScheduleAdmission | compiled and every dependant compiled unchanged | - | - | 0 |
| Frozen2StartChargeCompletion | compiled and every dependant compiled unchanged | - | - | 0 |
| Frozen2StartChargePrefix | compiled and every dependant compiled unchanged | - | - | 0 |
| OracleDecisionPrereqStarts | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortActualAcceptanceC6 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortCandidateChecksC4 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortDataChoiceDraft | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortExperiment | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortFrozen2Reached | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortFrozen2Roots | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortFrozenOrderChecks | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortFrozenOrderDecision | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortReachedRootsC6 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortReachedRunC6 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortRuntimeBindingC7 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortSelectedConsumerC6 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortShortCircuitDecision | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortStoredAdmissionC4 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortStoredProjectionC4 | compiled and every dependant compiled unchanged | - | - | 0 |
| OraclePortStoredReductionC7 | compiled and every dependant compiled unchanged | - | - | 0 |
| PublicCodecAgreement | compiled and every dependant compiled unchanged | - | - | 0 |
| PublicOptionShape | compiled and every dependant compiled unchanged | - | - | 0 |
| PublicRawAmountGuardAgreement | dropped from unified closure; no compile required | - | - | 0 |
| PublicRawCore | compiled and every dependant compiled unchanged | - | - | 0 |
| PublicRawCoreAgreement | dropped from unified closure; no compile required | - | - | 0 |
| R0P.CircleSampler | compiled and every dependant compiled unchanged | - | - | 0 |
| R0P.Core | needed a repair | TraceReadDecomposeP | - | 0 |
| R15WriterModel | compiled and every dependant compiled unchanged | - | - | 0 |
| R16CanonReduction | compiled and every dependant compiled unchanged | - | - | 0 |
| R16DecisionErasure | compiled and every dependant compiled unchanged | - | - | 0 |
| R19BudgetOriginalReads | compiled and every dependant compiled unchanged | - | - | 0 |
| R1PublicByteCodec | compiled and every dependant compiled unchanged | - | - | 0 |
| R1PublicByteCodecLaws | compiled and every dependant compiled unchanged | - | - | 0 |
| R1PublicCodecAgreement | compiled and every dependant compiled unchanged | - | - | 0 |
| R1PublicSourceBoundary | dropped from unified closure; no compile required | - | - | 0 |
| R1PublicSourceRaw | dropped from unified closure; no compile required | - | - | 0 |
| R1PublicSourceRawMap | dropped from unified closure; no compile required | - | - | 0 |
| R1PublicSourceRawSuccess | dropped from unified closure; no compile required | - | - | 0 |
| R1SelectedTranscriptParams | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicByteBinding | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicCodecComplete | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicWire | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicWireInjective | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicWireRoundTrip | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SemanticPublicWireSound | compiled and every dependant compiled unchanged | - | - | 0 |
| R1SpendDataMap | compiled and every dependant compiled unchanged | - | - | 0 |
| R1VerifierCallBudget | compiled and every dependant compiled unchanged | - | - | 0 |

SELECTION-UPDATES.tsv contains 84 landing actions: every accepted repaired/extended source with path, commit and SHA-256; every retained fork; and every dropped unified-closure row. A drop is from this privacy closure; global retention is LEAD TO CONFIRM. The selection owner should apply replacement rows and adjudicate fork rows, rather than silently replacing shared source. DecoderQueryAccounting and AeneasFromResidualCompat both drop out. None of the four extra query-accounting declarations is used (RESTRICTIONS.tsv), so no replacement wrapper or shim is added.

Codec reachability: historical code roots ValidJoin49ay and ComposeDegree42 reach both PublicCodecAgreement and R1PublicCodecAgreement; the other four code roots reach neither. In the unified graph, those same two code roots and all seven composition roots reach both; the four other code roots and all specification roots reach neither. Both codec modules stay selected. Dependency data comes from Lean --deps --deps-json, with 314 direct-import lists cross-checked against actual .olean data. This settles the requested overlap without a text-scan inference or renaming.

Headline comparison (full literal headers, source pins, #check output and axiom lists: HEADLINES-BEFORE.tsv and HEADLINES-AFTER.tsv; all diffs: HEADLINE-DIFF.tsv). Unknown measurements remain UNMEASURED. Each measured headline has a rejected-row constant-closure audit; no rejected row is accepted.

| Environment | Headline | Module | AFTER | Header changed | Axioms changed | Source changed |
|---|---|---|---|---|---|---|
| code | I3.validCov_join49_literal | ValidJoin49ay | measured | false | false | false |
| code | I3.composeFinalV_degree42 | ComposeDegree42 | measured | false | false | false |
| code | I3.checks_never_fire38 | Never38m | measured | false | false | false |
| code | I3.entry_sumcheck_corollary38 | Reach38k | measured | false | false | false |
| code | I3.bind_entry32 | CompilerRowBindEntry32b | measured | false | false | false |
| code | I3.hpre_join39 | ModelJoin39a | measured | false | false | false |
| compose | PTOP.ComposeReplayX.compose_finalW | ComposeFinalWr | measured | false | false | false |
| compose | PTOP.ComposeReplayX.compose_finalX | ComposeReplayXvr | measured | false | false | false |
| compose | PTOP.ComposeStop46P.total_numeric46 | ComposeStop46P | measured | false | false | false |
| compose | PVSim.Causal.class_count21 | ComposeInterface21P | measured | false | false | false |
| compose | PTOP.ComposeWidths35P.different_kinds35 | ComposeWidths35P | measured | false | false | false |
| compose | PTOP.ComposeReplayX.replayLogX_member | ComposeReplayXuo | measured | false | false | false |
| compose | FieldInstanceW.instW | FieldInstanceW | measured | false | false | false |
| spec | PTOP.SpecAttemptPivot.top_code_pivot | PivotInstanceTop | measured | false | false | false |
| spec | PTOP.SearchRank.searchColumns_rank_eq | SearchRankIsLinearRank | measured | false | false | false |
| spec | PTOP.GuardChartPivot.chart_rank | GuardChartPivot | measured | false | false | false |
| spec | PTOP.GuardChartPivot.support_transpose | GuardChartPivot | measured | false | false | false |
| spec | PTOP.GuardChartPivot.subblock_surjective | GuardChartSubblock | measured | false | false | false |
| spec | PTOP.GuardChartPivot.G4aAt_full_carrier_surjective | GuardChartSubblock | measured | false | false | false |
| spec | PTOP.GuardChartPivot.early_guard_of_full_guard | EarlyTraceGuard | measured | false | false | false |
| spec | PTOP.GuardChartPivot.lane_accept_iff_rank_eq | LaneAcceptEquality | measured | false | false | false |

I3.validCov_join49_literal
```diff

[propext, Classical.choice, Quot.sound, alloc.vec.Vec.reserve, core.array.Array.map, core.num.U16.count_ones, core.num.U16.trailing_zeros, core.slice.Slice.chunks, core.slice.iter.Chunks, core.ops.range.Range.contains, core.ops.range.RangeInclusive.contains, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt, core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -> [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.reserve,
 core.array.Array.map,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.ops.range.Range.contains,
 core.ops.range.RangeInclusive.contains,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
```

I3.composeFinalV_degree42
```diff

[propext, Classical.choice, Quot.sound, core.num.U16.count_ones, core.num.U16.trailing_zeros] -> [propext,
 Classical.choice,
 Quot.sound,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros]
```

I3.checks_never_fire38
```diff

[propext, Classical.choice, Quot.sound, zeroize.Zeroizing, alloc.collections.TryReserveError, core.mem.take, zeroize.Zeroizing.new, Array.Insts.CoreConvertTryFromVecVec.try_from, Array.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.as_slice, alloc.vec.Vec.dedup, alloc.vec.Vec.reserve, alloc.vec.Vec.try_reserve_exact, core.array.Array.map, core.num.U16.count_ones, core.num.U16.trailing_zeros, core.result.Result.unwrap_or_else, core.slice.Slice.chunks, core.slice.Slice.sort_unstable, core.slice.iter.Chunks, zeroize.Zeroize.Blanket.zeroize, core.ops.range.Range.contains, core.ops.range.RangeInclusive.contains, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt, core.ops.range.Range.Insts.CoreCloneClone.clone, core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -> [propext,
 Classical.choice,
 Quot.sound,
 zeroize.Zeroizing,
 alloc.collections.TryReserveError,
 core.mem.take,
 zeroize.Zeroizing.new,
 Array.Insts.CoreConvertTryFromVecVec.try_from,
 Array.Insts.ZeroizeZeroize.zeroize,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.reserve,
 alloc.vec.Vec.try_reserve_exact,
 core.array.Array.map,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros,
 core.result.Result.unwrap_or_else,
 core.slice.Slice.chunks,
 core.slice.Slice.sort_unstable,
 core.slice.iter.Chunks,
 zeroize.Zeroize.Blanket.zeroize,
 core.ops.range.Range.contains,
 core.ops.range.RangeInclusive.contains,
 zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
 zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
 zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
 core.ops.range.Range.Insts.CoreCloneClone.clone,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
```

I3.entry_sumcheck_corollary38
```diff

[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, core.mem.take, alloc.vec.Vec.as_slice, alloc.vec.Vec.dedup, alloc.vec.Vec.reserve, alloc.vec.Vec.try_reserve_exact, core.array.Array.map, core.num.U16.count_ones, core.num.U16.trailing_zeros, core.result.Result.unwrap_or_else, core.slice.Slice.chunks, core.slice.Slice.sort_unstable, core.slice.iter.Chunks, core.ops.range.Range.contains, core.ops.range.RangeInclusive.contains, alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt, core.ops.range.Range.Insts.CoreCloneClone.clone, core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -> [propext,
 Classical.choice,
 Quot.sound,
 alloc.collections.TryReserveError,
 core.mem.take,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.reserve,
 alloc.vec.Vec.try_reserve_exact,
 core.array.Array.map,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros,
 core.result.Result.unwrap_or_else,
 core.slice.Slice.chunks,
 core.slice.Slice.sort_unstable,
 core.slice.iter.Chunks,
 core.ops.range.Range.contains,
 core.ops.range.RangeInclusive.contains,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
 core.ops.range.Range.Insts.CoreCloneClone.clone,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
```

I3.bind_entry32
```diff

[propext, Classical.choice, Quot.sound, aspis_prover.host_hashv, prover.r1p_verdict_or_reject, zeroize.Zeroizing, alloc.collections.TryReserveError, core.mem.take, getrandom_1.error.Error, std.fs.File, std.path.Path, std.path.PathBuf, zeroize.Zeroizing.new, Array.Insts.CoreConvertTryFromVecVec.try_from, Array.Insts.ZeroizeZeroize.zeroize, BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from, Pair.Insts.CoreCmpPartialEqPair.ne, Slice.Insts.CoreCmpPartialEqArray.eq, Slice.Insts.CoreCmpPartialEqArray.ne, alloc.vec.Vec.as_slice, alloc.vec.Vec.dedup, alloc.vec.Vec.into_boxed_slice, alloc.vec.Vec.reserve, alloc.vec.Vec.try_reserve_exact, core.array.Array.map, core.io.error.Error, core.num.U16.count_ones, core.num.U16.trailing_zeros, core.num.U32.reverse_bits, core.option.Option.as_ref, core.result.Result.unwrap_or_else, core.slice.Slice.sort_unstable, zeroize.Zeroize.Blanket.zeroize, aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.create, aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.directory_status, aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.into_fs, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.CoreDefaultDefault.default, aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource.fill, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.already_exists, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.create_dir_all, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.create_new, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.error_kind, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.is_dir, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.not_a_directory, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.sync_dir, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.sync_file, aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.write_all, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitTry.branch, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref, core.io.error.ErrorKind.Insts.CoreCloneClone.clone, core.iter.traits.iterator.Iterator.any.default, core.ops.range.Range.Insts.CoreCloneClone.clone] -> [propext,
 Classical.choice,
 Quot.sound,
 aspis_prover.host_hashv,
 prover.r1p_verdict_or_reject,
 zeroize.Zeroizing,
 alloc.collections.TryReserveError,
 core.mem.take,
 getrandom_1.error.Error,
 std.fs.File,
 std.path.Path,
 std.path.PathBuf,
 zeroize.Zeroizing.new,
 Array.Insts.CoreConvertTryFromVecVec.try_from,
 Array.Insts.ZeroizeZeroize.zeroize,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Pair.Insts.CoreCmpPartialEqPair.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.into_boxed_slice,
 alloc.vec.Vec.reserve,
 alloc.vec.Vec.try_reserve_exact,
 core.array.Array.map,
 core.io.error.Error,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros,
 core.num.U32.reverse_bits,
 core.option.Option.as_ref,
 core.result.Result.unwrap_or_else,
 core.slice.Slice.sort_unstable,
 zeroize.Zeroize.Blanket.zeroize,
 aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.create,
 aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.directory_status,
 aspis_prover.state_only_entropy.NonceLedgerDirectoryPStdFsError.Blanket.into_fs,
 zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut,
 zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
 zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
 zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
 zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource.fill,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.already_exists,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.create_dir_all,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.create_new,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.error_kind,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.is_dir,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.not_a_directory,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.sync_dir,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.sync_file,
 aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind.write_all,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 core.io.error.ErrorKind.Insts.CoreCloneClone.clone,
 core.iter.traits.iterator.Iterator.any.default,
 core.ops.range.Range.Insts.CoreCloneClone.clone]
```

I3.hpre_join39
```diff

[propext, Classical.choice, Quot.sound, core.array.Array.map, core.slice.Slice.chunks, core.slice.iter.Chunks, core.ops.range.Range.contains, core.ops.range.RangeInclusive.contains, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt, core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -> [propext,
 Classical.choice,
 Quot.sound,
 core.array.Array.map,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.ops.range.Range.contains,
 core.ops.range.RangeInclusive.contains,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
```

PTOP.ComposeReplayX.compose_finalW
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.ComposeReplayX.compose_finalX
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.ComposeStop46P.total_numeric46
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PVSim.Causal.class_count21
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.ComposeWidths35P.different_kinds35
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.ComposeReplayX.replayLogX_member
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

FieldInstanceW.instW
```diff

[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

BEFORE/AFTER tables bind every headline to its file, commit and SHA-256. ROOTS.tsv lists all six code, seven composition and six specification declaring roots (21 headlines). BUILD.md gives the from-origin staging command, complete root list, ordered LEAN_PATH, toolchain/library pins, -M setting and every one-off. MANIFEST.tsv pins every staged project module. STAGING-CHECK.tsv records the git-only empty-directory preflight; LIBRARY.tsv pins x20 source/objects and Mathlib. Mathlib/packages and Aeneas are referenced by path; no earlier project objects are reused.

Final source closure check:

```
commit 9dd62e985a88b201df6ca99fccc35e0227f33406: roots 19, closure modules found 3325
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1441
```
Exit 3; wall 97.797 s; RSS 169680 KiB; swap 0. Repository-wide alternative source copies produce the reported ambiguity; the runner uses only the hash-checked single-source overlay. Exact diagnostics and checker hash: CLOSURE.tsv.

Resources: target peak RSS 6559040 KiB; swap 0; sum of target wall times 10607.721 s. Exploratory budget 18/400; unchanged-source closure builds are excluded. Controller wall overlaps child target work and is not added to the target sum. Normalized target commands, exit codes, wall times, RSS, swap, source revisions and source hashes are in LEDGER.tsv; target.sh supplies the complete timeout/timing wrapper. Raw logs/timings stay on the host. The initial read-only host path/disk preflight did not capture wall time or peak RSS; all Lean target receipts capture these metrics.

Controller controller-final: exit 0, wall 7950.0 s, RSS 6559040 KiB, swap 0.

Controller u1-resume-controller: exit 0, wall 6054.0 s, RSS 5633740 KiB, swap 0.

Controller bin-resume-controller: exit 0, wall 18817.0 s, RSS 4910712 KiB, swap 0.

Retained lane: OFFLOADS/codex-pv-unify-20261125, reached as BUILD_USER@BUILD_HOST. No cleanup, push, stash, history rewrite or unrelated-worktree edit. All sources, objects and raw host receipts remain retained. All independently available work is recorded; failed and blocked targets and unmeasured headlines remain explicit.

## CERTIFICATE LAYER

certificate layer: 236 compiled / 0 failed / 0 blocked of 236; forks found: 0 new (3 inherited); headline statements changed: 0; headline axiom lists changed: 0; axiom rendering changes: 11 (whitespace only)

Tool record, nothing proved. The certificate walk and all eleven headline audits are complete. The 3286 accepted first-walk modules, manifest, order and ledger remain
byte-identical. Their compiled objects were reused by reference. Every new
accepted receipt was committed before ACK; no accepted compile was repeated.

Selection 3812eb406d8 was read from git objects, without checkout or merge.
It contains 12182 distinct module names across 12184 rows (two pre-existing
emission alternatives). All 236 new privacy-only blobs match their selected
commit:path SHA-256 at 931f76314fe. The 37 relabelled rows keep the same source.
MANIFEST-cert.tsv and ORDER-cert.tsv extend the original walk.

Initial imports outside the 236 and first walk were AspisRR149Addressing,
AspisRR151Cells and AspisRR151Path. Their closure requires 51 additional
selected prerequisites (37 shared, 14 sound-only), pinned and hash-matched in
MANIFEST-cert-prereqs.tsv. The lead explicitly confirmed these soundness
bindings on 25 November; no privacy copy replaces them. Every import resolves
to an extension module, selected prerequisite, accepted first-walk module or
pinned library. All 236 additions are root-reachable. Keep the 14 proposed
sound-only-to-shared relabels in SELECTION-UPDATES-cert.tsv for the selection
owner; those administrative changes retain their path, commit and hash.

The seven further byte differences (AspisRR142Modes, AspisRR145Coupling,
AspisRR146Core, AspisRR148OffAlias, AspisRR149Graphs, AspisRR150Path,
AspisRR151Path) are import-only with identical nonimport code and theorem
headers, recorded in UNIFY-DIFF-cert.tsv. Earlier comparisons remain in
UNIFY-DIFF.tsv. No shared source was patched. The three inherited duplicate
codec-name forks remain under U4. No certificate proof repair, added premise,
named draft row or axiom was introduced.

HEADLINES-BEFORE-cert.tsv holds the eleven complete source declaration headers
and packaged AXIOMS.tsv records at 931f76314fe. AUDIT-TARGETS.tsv was also read;
eight headline pairs are absent from that wider inventory, so their explicit
packaged AXIOMS.tsv entries supply BEFORE. Each packaged axiom list is
propext, Classical.choice, Quot.sound. HEADLINES-AFTER-cert.tsv records actual
#check and #print axioms output from accepted unified audit receipts, with a
HEADLINE-DIFF-cert.tsv row per headline. Full statement text is in those tables.
The conditional native headline is declared in AspisPrivacyCertificate63_65r;
its audit root is AspisPrivacyCertificate63_67z.

| Headline | Declaring file | AFTER status | Axioms |
|---|---|---|---|
| privacy_final62 | `lean/AspisPrivacyCertificate62w22.lean` | measured | [propext, Classical.choice, Quot.sound] |
| privacy_final62_distinct | `lean/AspisPrivacyCertificate62w24.lean` | measured | [propext, Classical.choice, Quot.sound] |
| b1_finite62 | `lean/AspisPrivacyCertificate62t1.lean` | measured | [propext, Classical.choice, Quot.sound] |
| lawFinite62 | `lean/AspisPrivacyCertificate62t2.lean` | measured | [propext, Classical.choice, Quot.sound] |
| extended_approxW62 | `lean/AspisPrivacyCertificate62j.lean` | measured | [propext, Classical.choice, Quot.sound] |
| wholeCallCover62 | `lean/AspisPrivacyCertificate62q1.lean` | measured | [propext, Classical.choice, Quot.sound] |
| classMap_count62 | `lean/AspisPrivacyCertificate62u0.lean` | measured | [propext, Classical.choice, Quot.sound] |
| privacy_final58 | `lean/AspisPrivacyCertificate58eP.lean` | measured | [propext, Classical.choice, Quot.sound] |
| privacy_native_final65_distinct_conditional | `lean/AspisPrivacyCertificate63_65r.lean` | measured | [propext,  Classical.choice,  Quot.sound] |
| common_inventory_impossible66 | `lean/AspisPrivacyCertificate63_66l.lean` | measured | [propext,  Classical.choice,  Quot.sound] |
| wallet_numeric_charged67 | `lean/AspisPrivacyCertificate63_67v.lean` | measured | [propext, Classical.choice, Quot.sound] |

Source statement differences: 0. Measured axiom-list differences: 0. Axiom rendering differences: 11.

PTOP.AspisPrivacyCertificate62.privacy_final62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.privacy_final62_distinct:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.b1_finite62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.lawFinite62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.extended_approxW62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.wholeCallCover62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.classMap_count62:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate58eP.privacy_final58:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

PTOP.AspisPrivacyCertificate62.privacy_native_final65_distinct_conditional:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext,
 Classical.choice,
 Quot.sound]
```

PTOP.AspisPrivacyCertificate62.common_inventory_impossible66:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext,
 Classical.choice,
 Quot.sound]
```

PTOP.AspisPrivacyCertificate62.wallet_numeric_charged67:

```text
axiom rendering only (names and order unchanged)
[propext,Classical.choice,Quot.sound] -> [propext, Classical.choice, Quot.sound]
```

ROOTS.tsv retains its original prefix and adds eleven certificate headline
rows (nine roots); ROOTS-cert.tsv isolates them. BUILD.md supplies the roots,
source staging and exact ordered LEAN_PATH: certificate objects; first-walk
objects by reference; Cli, batteries, Qq, aesop, proofwidgets, importGraph,
LeanSearchClient, plausible, mathlib package objects; x20 Aeneas objects.
Library/toolchain pins are unchanged. The source-only reconstruction export
checked all 3573 selected hashes and includes both audit roots. It contains
zero project objects. Its complete fresh-build recipe was supplied without
replaying the 3286 accepted first-walk compiles.

The mandated source checker ran once on the nine certificate roots at
`a8818a56a02f48174279a2597396dbcf222b35a2`. Its three summary lines were:

```text
commit a8818a56a02f48174279a2597396dbcf222b35a2: roots 9, closure modules found 2306
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1438
```

Checker exit 3, wall 55.219 s, peak RSS 145792 KiB, swap 0.
CLOSURE.tsv retains the first-walk row and adds this extension; CLOSURE-cert.tsv
isolates it. Exit 3 reports repository-wide alternative copies. MISSING is 0;
SELECTED-CLOSURE-cert.tsv records the runner's unique selected source graph.
No root or dependency source changed after that check, so it was not repeated.
Only audit wrappers outside the checked root closure were corrected.

Selected prerequisites: 51 compiled / 0 failed / 0 blocked of 51.
Certificate targets use the packaged -M5000 recipe; selected prerequisites
use -M5500. Each passed turn.sh in its own MemoryHigh=5G, MemoryMax=6G,
MemorySwapMax=0 scope, one target at a time. LEDGER-cert.tsv records exact
normalized commands, source revisions/hashes, exits, wall, RSS and swap.
Accepted source/audit targets: 289; target wall sum 1081.68 s; peak target RSS 4717112 KiB; swap 0.

| Controller | Exit | Wall s | Peak RSS KiB | Swap |
|---|---:|---:|---:|---:|
| cert-controller | 1 | 140.66 | 4369920 | 0 |
| cert-resume1-controller | 0 | 3200.82 | 4717112 | 0 |

The initial controller paused at U5's disk guard before cert-0008 invoked Lean;
that was no compiler failure or memory kill. The lead restored capacity by
hard-linking identical snapshot sources, with nothing deleted. Resume preflight
reported 73467796 KiB free, above the unchanged 65011712 KiB floor. The resumed
controller reused all seven accepted receipts/objects and scheduled only
unattempted modules. No host file was deleted and no cap or threshold changed.
Final free space: 74700451840 bytes.
Short capped status/transfer calls did not capture individual wall/RSS;
that historical metadata limitation is retained in RESOURCE-cert.json.

The first joint and nine per-root audit wrappers failed only on an unsupported
pp.width option. FAILURES-cert.tsv retains their exact diagnostics; the raw
outputs remain on the host. The option was removed from all ten wrappers and
the generator. A smallest per-root audit then passed before the corrected joint
audit. No successful project compile was repeated; these changed audit sources
are the only Lean edits in this continuation. All eleven final measurements
come from the accepted corrected joint audit.

All sources, compiled objects and raw host receipts remain retained in
OFFLOADS/codex-pv-unify-cert-20261125. The detached walk is DONE-cert and all receipt ACKs are complete.

## FRESH-CLONE PREPARATION

Preflight found / missing / different: 3,573 / 0 / 0; non-selected landing-tree input files: 14; tested runner commit: e8c613c20c0.

The plain-tree source check covered 3,286 main modules, 51 certificate
prerequisites and 236 certificate modules. The tree was assembled in scratch
space from committed source objects using tip paths from the selection table at
49c0432bbb5; no Git repository was present in that tree. Separate deliberate
missing-file and changed-file checks each stopped with exit 1 and the requested
module, tip_path, expected and found columns. The source order has 3,573 unique
entries, no import-order violations and no missing root. Duplicate selection
module names are resolved by the manifest source path and hash; ambiguous
matching paths stop the run. The non-selected landing-tree input inventory is
FRESH-READS.tsv. External runtime tools and library objects are described in
BUILD.md. The complete plain-tree build, headline audits and library hash check
have not run; no Lean compilation was performed in this preparation job.

Cli imports: no module in the three manifests directly imports `Cli` or a
`Cli.*` module. This is a manifest import-field scan, not a statement about
transitive library dependencies.

The closure checker on the source snapshot used for the runner gave exit 3:

```
commit HEAD: roots 28, closure modules found 3612
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1441
```

The checker scans repository copies; the tree runner selects one hash-checked
source per manifest module. The source snapshot checked was e8c613c20c0; the
subsequent changes record the recipe and this report only. The historical
headline roots and path orders remain in BUILD.md and the existing closure
records. No headline result was remeasured in this job.
