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
