# Round 11 full statements and axioms audit

Exact stdout from `CAMPAIGN-r11-audit-1`, exit 0 in X20.

These are local source-helper/replay results. The final campaign statement is
reused MODEL ONLY. No joined pinned observed-campaign theorem was established.

```lean
AspisCampaign.SemanticCode.beginTail12_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript13 : AspisRefine.SemanticTranscript.T)
  (val val1 val2 val11 val12 : AspisX1.aspis_core.field.QM31)
  (index_mut_back8 : AspisX1.aspis_core.field.QM31 → Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 10#usize),
  Eq.{1}
    (AspisRefine.DigCode.run D
      (AspisCampaign.SemanticCode.beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8))
    (AspisCampaign.SemanticCode.beginTail12Source D «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8)
'AspisCampaign.SemanticCode.beginTail12_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.beginTail3_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript3 : AspisRefine.SemanticTranscript.T)
  (val val1 val2 : AspisX1.aspis_core.field.QM31),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.beginTail3 «prefix» transcript3 val val1 val2))
    (AspisCampaign.SemanticCode.beginTail3Source D «prefix» transcript3 val val1 val2)
'AspisCampaign.SemanticCode.beginTail3_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.beginTail6_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript7 : AspisRefine.SemanticTranscript.T)
  (val val1 val2 val5 val6 : AspisX1.aspis_core.field.QM31)
  (index_mut_back2 : AspisX1.aspis_core.field.QM31 → Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 10#usize),
  Eq.{1}
    (AspisRefine.DigCode.run D
      (AspisCampaign.SemanticCode.beginTail6 «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2))
    (AspisCampaign.SemanticCode.beginTail6Source D «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2)
'AspisCampaign.SemanticCode.beginTail6_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.beginTail9_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript10 : AspisRefine.SemanticTranscript.T)
  (val val1 val2 val8 val9 : AspisX1.aspis_core.field.QM31)
  (index_mut_back5 : AspisX1.aspis_core.field.QM31 → Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 10#usize),
  Eq.{1}
    (AspisRefine.DigCode.run D
      (AspisCampaign.SemanticCode.beginTail9 «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5))
    (AspisCampaign.SemanticCode.beginTail9Source D «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5)
'AspisCampaign.SemanticCode.beginTail9_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.circleValidated_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (self : AspisRefine.SemanticTranscript.T) (record : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.circleValidated self record))
    (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated.{0} D self record)
'AspisCampaign.SemanticCode.circleValidated_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3}]
@AspisCampaign.SemanticCode.recorded_answers : ∀ {α : Type}
  (p : AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State α)
  (H : AspisRefine.Oracle) (pair : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
  Membership.mem.{0, 0} (AspisV8R19.MemoizedProgramLaw.eval H p).1 pair → Eq.{1} (H pair.1) pair.2
'AspisCampaign.SemanticCode.recorded_answers' depends on axioms: [propext]
@AspisCampaign.SemanticCode.program_replay : ∀ {α : Type}
  (p : AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State α)
  (H : AspisRefine.Oracle),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval
      (AspisCampaign.SemanticCode.replayOracle (AspisV8R19.MemoizedProgramLaw.eval H p).1) p)
    (AspisV8R19.MemoizedProgramLaw.eval H p)
'AspisCampaign.SemanticCode.program_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisCampaign.SemanticCode.code_replay : ∀ {α : Type} (p : AspisRefine.DigCode α) (H : AspisRefine.Oracle),
  Eq.{1} (AspisRefine.DigCode.run (AspisRefine.dig H) p)
    (AspisCampaign.SemanticCode.observeCode p (AspisV8R19.MemoizedProgramLaw.eval H p.program).1)
'AspisCampaign.SemanticCode.code_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semantic_source_replay : ∀
  (pub : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (H : AspisRefine.Oracle),
  Eq.{1} (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved (AspisRefine.dig H) pub proof ())
    (AspisCampaign.SemanticCode.observeCode (AspisCampaign.SemanticCode.semanticVerify pub proof ())
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.SemanticCode.semanticVerify pub proof ()).program).1)
'AspisCampaign.SemanticCode.semantic_source_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.prepared_source_replay : ∀ (sem : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified.{0} Unit)
  (v : AspisX1.aspis_r1_cost_probe.verifier.View)
  (g : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize) (H : AspisRefine.Oracle),
  Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.Prepared.new.{0} (AspisRefine.dig H) sem v () g)
    (AspisCampaign.SemanticCode.observeCode (AspisCampaign.SemanticCode.preparedNew sem v () g)
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.SemanticCode.preparedNew sem v () g).program).1)
'AspisCampaign.SemanticCode.prepared_source_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3}]
AspisCampaign.SemanticCode.afterPrefixCode_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (hash : Unit) (p : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.afterPrefixCode pub hash p))
    (AspisRefine.Parser.semanticAfterPrefix D pub hash p)
'AspisCampaign.SemanticCode.afterPrefixCode_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.prepareAfterPrefixCode_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (hash : Unit)
  (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook)
  (g : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize)
  (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.prepareAfterPrefixCode pub hash hook g source))
    (AspisRefine.Parser.preparePackedAfterPrefix D pub hash hook g source)
'AspisCampaign.SemanticCode.prepareAfterPrefixCode_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.prepare_packed_model_code : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (hash : Unit)
    (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook)
    (g : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
    Eq.{1} (AspisX1.aspis_core.r0.heap.filled Aeneas.Std.core.marker.CopyU8 14759#usize 0#u8)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} scratch)) →
      Eq.{1} (AspisOneTx.parseSummed (AspisRefine.Parser.modelBytes proof)) (Option.some.{0} parsed) →
        ∃ source,
          AspisRefine.Parser.packedAllocatedParsePath proof scratch source ∧
            Eq.{1} (AspisRefine.Parser.abstractPackedParsed proof source) parsed ∧
              Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed D pub proof hash hook g)
                (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.prepareAfterPrefixCode pub hash hook g source))
'AspisCampaign.SemanticCode.prepare_packed_model_code' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.prepare_after_prefix_source_replay : ∀ (pub : AspisCampaign.SemanticCode.SourcePublic)
  (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook)
  (g : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize)
  (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix)
  (H : AspisRefine.Oracle),
  Eq.{1} (AspisRefine.Parser.preparePackedAfterPrefix (AspisRefine.dig H) pub () hook g source)
    (AspisCampaign.SemanticCode.observeCode (AspisCampaign.SemanticCode.prepareAfterPrefixCode pub () hook g source)
      (AspisV8R19.MemoizedProgramLaw.eval H
          (AspisCampaign.SemanticCode.prepareAfterPrefixCode pub () hook g source).program).1)
'AspisCampaign.SemanticCode.prepare_after_prefix_source_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.preparedNew_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (sem : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified.{0} Unit) (v : AspisX1.aspis_r1_cost_probe.verifier.View)
  (hash : Unit) (g : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.preparedNew sem v hash g))
    (AspisX1.aspis_r1_cost_probe.verifier.Prepared.new.{0} D sem v hash g)
'AspisCampaign.SemanticCode.preparedNew_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3}]
AspisCampaign.SemanticCode.secondAlpha_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (t : AspisRefine.Transcript.T) (v : AspisX1.aspis_r1_cost_probe.verifier.View),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.secondAlpha t v))
    (AspisX1.aspis_r1_cost_probe.verifier.second_alpha.{0} D t v)
'AspisCampaign.SemanticCode.secondAlpha_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.begin_head_exact : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript : AspisRefine.SemanticTranscript.T),
  Eq.{1} (AspisCampaign.SemanticCode.beginHeadSource D «prefix» transcript)
    (AspisX1.aspis_r1_cost_probe.r1_wire.begin.{0} D «prefix» transcript)
'AspisCampaign.SemanticCode.begin_head_exact' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.beginSemantic_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript : AspisRefine.SemanticTranscript.T),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.beginSemantic «prefix» transcript))
    (AspisX1.aspis_r1_cost_probe.r1_wire.begin.{0} D «prefix» transcript)
'AspisCampaign.SemanticCode.beginSemantic_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semanticFinish_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («public» : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript : AspisRefine.SemanticTranscript.T)
  (challenges : AspisX1.aspis_core.state_only_prefix.r0.Challenges),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticFinish «public» «prefix» transcript challenges))
    (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved D «public» «prefix» transcript challenges)
'AspisCampaign.SemanticCode.semanticFinish_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.semanticInit_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit) (hash : Unit)
  (pub : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (root : AspisRefine.DigestBytes),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticInit hash pub root))
    (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new D hash pub root)
'AspisCampaign.SemanticCode.semanticInit_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.publicTranscript_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («public» : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : Unit)
  (root : AspisRefine.DigestBytes),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.publicTranscript «public» hash root))
    (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript D «public» hash root)
'AspisCampaign.SemanticCode.publicTranscript_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semanticRound_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript : AspisRefine.SemanticTranscript.T)
  (alpha : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 10#usize) (running : AspisX1.aspis_core.field.QM31)
  (round : Aeneas.Std.Usize),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticRound «prefix» transcript alpha running round))
    (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round D «prefix» transcript alpha running round)
'AspisCampaign.SemanticCode.semanticRound_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semanticRounds_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («prefix» : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix) (transcript : AspisRefine.SemanticTranscript.T),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticRounds «prefix» transcript))
    (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds D «prefix» transcript)
'AspisCampaign.SemanticCode.semanticRounds_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisCampaign.SemanticCode.run_ite : ∀ {α : Type} (D : AspisX1.aspis_core.digest.Digest32.{0} Unit) (p : Prop)
  [inst : Decidable p] (x y : AspisRefine.DigCode α),
  Eq.{1} (AspisRefine.DigCode.run D (ite.{1} p x y))
    (ite.{1} p (AspisRefine.DigCode.run D x) (AspisRefine.DigCode.run D y))
'AspisCampaign.SemanticCode.run_ite' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisCampaign.SemanticCode.run_controlFlow : ∀ {α β γ : Type} (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (c : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} α β) (f : β → AspisRefine.DigCode γ)
  (g : α → AspisRefine.DigCode γ),
  Eq.{1}
    (AspisRefine.DigCode.run D
      (match c with
      | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} x => f x
      | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} e => g e))
    (match c with
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} x => AspisRefine.DigCode.run D (f x)
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} e => AspisRefine.DigCode.run D (g e))
'AspisCampaign.SemanticCode.run_controlFlow' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisCampaign.SemanticCode.run_pair : ∀ {α β γ : Type} (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (p : Prod.{0, 0} α β) (f : α → β → AspisRefine.DigCode γ),
  Eq.{1}
    (AspisRefine.DigCode.run D
      (match p with
      | Prod.mk.{0, 0} a b => f a b))
    (match p with
    | Prod.mk.{0, 0} a b => AspisRefine.DigCode.run D (f a b))
'AspisCampaign.SemanticCode.run_pair' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semanticValidated_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (self : AspisRefine.SemanticTranscript.T) (record : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticValidated self record))
    (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated.{0} D self record)
'AspisCampaign.SemanticCode.semanticValidated_source' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.semanticVerify_source : ∀ (D : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  («public» : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  (bytes : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (hash : Unit),
  Eq.{1} (AspisRefine.DigCode.run D (AspisCampaign.SemanticCode.semanticVerify «public» bytes hash))
    (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved D «public» bytes hash)
'AspisCampaign.SemanticCode.semanticVerify_source' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
def AspisCampaign.SourceObservations.VerifierResultFactorisation : AspisR1.LiteralByteProtocol.Decoder → Prop :=
fun D =>
  ∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input),
    AspisRefine.Stage2.InputImage pub proof input →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
def AspisCampaign.SourceObservations.EntryResultFactorisation : AspisR1.LiteralByteProtocol.Decoder →
  AspisRefine.Stage2.EntryContext → AspisR1.OraclePortStoredExperimentC4.Input → Prop :=
fun D c input =>
  ∃ observe,
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      Eq.{1}
        (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data
          c.current_slot)
        (observe (AspisCampaign.SourceObservations.modelRun D input H))
def AspisRefine.Stage2.InputImage : AspisRefine.Join.Public →
  Aeneas.Std.Slice.{0} Aeneas.Std.U8 → AspisR1.OraclePortStoredExperimentC4.Input → Prop :=
fun pub proof input =>
  ∃ mpub parsed,
    Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
      Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
        Eq.{1} input.stored (AspisRefine.codecModelBytes proof) ∧
          Eq.{1} input.statement mpub ∧
            ∀ (j : ℕ),
              Ne.{1} j 33 →
                Eq.{1} (AspisR1.LiteralTranscript.erase (input.proof j))
                  (AspisR1.LiteralTranscript.erase
                    (AspisRefine.Messages.baseMsgs (AspisRefine.codecModelBytes proof) parsed j))
def AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
∀ {n : Aeneas.Std.Usize} (s : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (a : Aeneas.Std.Array.{0} Aeneas.Std.U8 n),
  Eq.{1} (AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{0, 0} Aeneas.Std.core.cmp.PartialEqU8 s a)
    (Aeneas.Std.Result.ok.{0} (Decidable.decide (Ne.{1} ↑s ↑a)))
def AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
∀ {T F U : Type} {N : Aeneas.Std.Usize} (inst : Aeneas.Std.core.ops.function.FnMut.{0, 0, 0} F T U)
  (a : Aeneas.Std.Array.{0} T N) (f : F),
  Eq.{1}
    (do
      let b ← AspisX1.core.array.Array.map.{0, 0, 0} inst a f
      Aeneas.Std.Result.ok.{0} ↑b)
    do
    let (ys, _) ← AspisContracts.CoreArraySliceOps.mapList inst (↑a) f
    Aeneas.Std.Result.ok.{0} ys
def AspisContracts.CoreIteratorAny.chunksExactU8 : Prop :=
∀ (ops : Aeneas.Std.core.ops.function.FnMut.{0, 0, 0} Unit (Aeneas.Std.Slice.{0} Aeneas.Std.U8) Bool)
  (source : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (iter : Aeneas.Std.core.slice.iter.ChunksExact.{0} Aeneas.Std.U8)
  (predicate : Aeneas.Std.Slice.{0} Aeneas.Std.U8 → Bool),
  Eq.{1} (Aeneas.Std.core.slice.Slice.chunks_exact.{0} source 8#usize) (Aeneas.Std.Result.ok.{0} iter) →
    (∀ (chunk : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
        Membership.mem.{0, 0} (Aeneas.Std.core.slice.iter.ChunksExact.chunks.{0} iter) chunk →
          Eq.{1} (Aeneas.Std.core.ops.function.FnMut.call_mut.{0, 0, 0} ops () chunk)
            (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (predicate chunk) ()))) →
      ∃ next,
        Eq.{1}
          (AspisX1.core.iter.traits.iterator.Iterator.any.default.{0, 0, 0}
            (Aeneas.Std.core.iter.traits.iterator.IteratorChunksExact.{0} Aeneas.Std.U8) ops iter ())
          (Aeneas.Std.Result.ok.{0}
            (Prod.mk.{0, 0} (List.any.{0} (Aeneas.Std.core.slice.iter.ChunksExact.chunks.{0} iter) predicate) next))
def AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
∀ {T E F : Type} (inst : Aeneas.Std.core.ops.function.FnOnce.{0, 0, 0} F E T)
  (r : Aeneas.Std.core.result.Result.{0, 0} T E) (f : F),
  Eq.{1} (AspisX1.core.result.Result.unwrap_or_else.{0, 0, 0} inst r f)
    (match r with
    | Aeneas.Std.core.result.Result.Ok.{0, 0} x => Aeneas.Std.Result.ok.{0} x
    | Aeneas.Std.core.result.Result.Err.{0, 0} e => Aeneas.Std.core.ops.function.FnOnce.call_once.{0, 0, 0} inst f e)
def AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
∀ {T : Type} (A : Type) (v : Aeneas.Std.alloc.vec.Vec.{0} T) (n : Aeneas.Std.Usize)
  (r : Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.alloc.collections.TryReserveError)
  (out : Aeneas.Std.alloc.vec.Vec.{0} T),
  Eq.{1} (AspisX1.alloc.vec.Vec.try_reserve_exact.{0, 0} A v n) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} r out)) →
    Eq.{1} out v
def AspisContracts.TrustedStd.rangeClone : Prop :=
∀ (r : Aeneas.Std.core.ops.range.Range.{0} Aeneas.Std.Usize),
  Eq.{1} (AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{0} Aeneas.Std.core.clone.CloneUsize r)
    (Aeneas.Std.Result.ok.{0} r)
AspisCampaign.Observed.campaign : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy)
  (Q_tot k : ℕ),
  AspisCampaign.Observed.Budget D s Q_tot k →
    LE.le.{0} (AspisCampaign.Observed.failureProbability D s k)
        (Min.min.{0} 1
          (HAdd.hAdd.{0, 0, 0}
            (HAdd.hAdd.{0, 0, 0}
              (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
              (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
            (HMul.hMul.{0, 0, 0} (↑k)
              (HAdd.hAdd.{0, 0, 0}
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                    (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))))) ∧
      LE.le.{0}
          (Min.min.{0} 1
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0}
                (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
                (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
              (HMul.hMul.{0, 0, 0} (↑k)
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0}
                    (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                      (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                    (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454))))))
          (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} ↑Q_tot ↑k) (HPow.hPow.{0, 0, 0} 2 100)) ∧
        LE.le.{0} (AspisCampaign.Observed.failureProbability D s k) 1
'AspisCampaign.Observed.campaign' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```
