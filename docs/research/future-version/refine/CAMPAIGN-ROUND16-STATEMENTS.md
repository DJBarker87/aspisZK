# Round 16 statements and audited interfaces

Requested full replay is NOT established. The suffix retains the original oracle H.

```text
AspisCampaign.SemanticCode.admitted_decision_cut : ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook),
  AspisRefine.Parser.PackedCallerAdmitted proof →
    Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked inst pub proof () hook)
      (Bind.bind.{0, 0}
        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed inst pub proof () hook
          (Aeneas.Std.Array.repeat.{0} 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO))
        (AspisCampaign.SemanticCode.finishPrepare inst pub proof hook))
'AspisCampaign.SemanticCode.admitted_decision_cut' depends on axioms: [propext,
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
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.verifier_query_final_decision_cut : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
    AspisRefine.Parser.PackedCallerAdmitted proof →
      AspisRefine.Stage2.InputImage pub proof input →
        ∀ (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook),
          Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked inst pub proof () hook)
            (Bind.bind.{0, 0} (AspisCampaign.SemanticCode.callerQueryPrefix inst pub proof hook)
              (AspisCampaign.SemanticCode.afterQueryDecision inst pub proof hook))
'AspisCampaign.SemanticCode.verifier_query_final_decision_cut' depends on axioms: [propext,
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
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.decision_cut_at_model_prefix : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
      (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
      AspisRefine.Parser.PackedCallerAdmitted proof →
        AspisRefine.Stage2.InputImage pub proof input →
          ∀ (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook) (H : AspisRefine.Oracle),
            have J := AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
            Eq.{1}
              (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof ()
                hook)
              (Bind.bind.{0, 0} (AspisCampaign.SemanticCode.callerQueryPrefix (AspisRefine.dig J) pub proof hook)
                (AspisCampaign.SemanticCode.afterQueryDecision (AspisRefine.dig H) pub proof hook))
'AspisCampaign.SemanticCode.decision_cut_at_model_prefix' depends on axioms: [propext,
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
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
@AspisRefine.Parser.verify_hooked_stages : ∀ {H : Type} (inst : AspisX1.aspis_core.digest.Digest32.{0} H)
  («public» : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (hash : H)
  (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook),
  Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked inst «public» proof hash hook)
    (AspisRefine.Parser.verifyHookedStages inst «public» proof hash hook)
'AspisRefine.Parser.verify_hooked_stages' depends on axioms: [propext,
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
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
@AspisRefine.Parser.final_sumcheck_stages : ∀ {H : Type} (inst : AspisX1.aspis_core.digest.Digest32.{0} H)
  (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (final_message certificate : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (claim rhs2 : AspisX1.aspis_core.field.wide_exact.WideExact)
  (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry) (hash : H)
  (hook : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook),
  Eq.{1}
    (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks.{0} inst p final_message claim rhs2
      geometry certificate hash hook)
    (AspisRefine.Parser.finalSumcheckStages.{0} inst p final_message claim rhs2 geometry certificate hash hook)
'AspisRefine.Parser.final_sumcheck_stages' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.Join.hsecond_oca_proved : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor)
        (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
        (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
        (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
        (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
        (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
        AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
          ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
            (openings : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
            AspisRefine.Join.FoldContext proof p geometry openings →
              AspisRefine.Join.SecondFoldEndpointOCA H parsed openings p.queries p.rho p.alpha g geometry
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE i.data q
                (AspisR1.SelectedChallengeMap.rhoOf i.rho)
'AspisRefine.Join.hsecond_oca_proved' depends on axioms: [propext,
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
def AspisRefine.Join.SecondFoldEndpointOCA : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
  AspisR1.OraclePortCompactDraft.Parsed →
    Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
      Aeneas.Std.Array.{0} Aeneas.Std.U32 22#usize →
        AspisX1.aspis_core.field.QM31 →
          Aeneas.Std.Array.{0} AspisRefine.Join.E 2#usize →
            AspisRefine.Join.G →
              AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry →
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
                  AspisRefine.Relation.ModelData → (Fin 22 → Fin 262144) → AspisAcceptance.KQ → Prop :=
fun H parsed openings queries rho alpha g geometry hook d q modelRho =>
  Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 Bool.true →
    ¬AspisRefine.Collision.LeafDupColl H parsed q →
      AspisRefine.Join.SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho
def AspisRefine.Messages.GeomFact_rhs2 : Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
  Aeneas.Std.Array.{0} Aeneas.Std.U32 22#usize →
    AspisX1.aspis_core.field.QM31 →
      Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 2#usize →
        Aeneas.Std.Array.{0} AspisX1.aspis_core.field.wide_exact.WideExact 29#usize →
          AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry →
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
              AspisRefine.Relation.ModelData → (Fin 22 → Fin 262144) → AspisAcceptance.KQ → Prop :=
fun openings queries rho alpha g geometry hook d q modelRho =>
  ∀ (sums : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.FoldSums),
    Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} sums)) →
      AspisRefine.CanonE sums.rhs2 ∧
        Eq.{1} (AspisRefine.absE sums.rhs2)
          (AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK modelRho (AspisR1.QueryResidualBridge.values d q))
def AspisRefine.Join.Context : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.LiteralByteProtocol.Extractor →
    AspisRefine.Join.Public →
      Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
        (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
          AspisRefine.Semantic.ModelPublic →
            AspisR1.OraclePortCompactDraft.Parsed →
              AspisX1.aspis_r1_cost_probe.verifier.Prepared →
                AspisRefine.Join.G → (Fin 22 → Fin 262144) → AspisR1.RecordedBinaryExperimentBin.SourceInputs → Prop :=
fun D X pub proof H mpub parsed p g q i =>
  Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
    Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
      Eq.{1}
          (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed (AspisRefine.dig H) pub proof ()
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
            (Aeneas.Std.Array.repeat.{0} 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO))
          (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} p) g)) ∧
        Eq.{1}
            (AspisR1.OraclePortSelectedDraft.queries
              (AspisOneTx.take33
                (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40)))
            (Option.some.{0} q) ∧
          Eq.{1}
            (AspisR1.OraclePortStoredDecisionDraftC4.input parsed q
              (AspisOneTx.take33
                (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40)))
            (Option.some.{0} i)
def AspisCampaign.SemanticCode.afterQueryDecision : AspisX1.aspis_core.digest.Digest32.{0} Unit →
  AspisCampaign.SemanticCode.SourcePublic →
    Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
        AspisCampaign.SemanticCode.CallerQueryOut → Aeneas.Std.Result.{0} AspisCampaign.SemanticCode.DecisionOut :=
fun inst pub proof hook r => do
  let out ←
    AspisCampaign.SemanticCode.afterCallerQuery inst
        (Aeneas.Std.Array.repeat.{0} 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) r
  AspisCampaign.SemanticCode.finishPrepare inst pub proof hook out
def AspisRefine.Parser.joinFinal : {H : Type} →
  AspisX1.aspis_core.digest.Digest32.{0} H →
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public →
      Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
        H →
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
            AspisX1.aspis_r1_cost_probe.verifier.Prepared →
              AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry →
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.FoldSums →
                  AspisX1.aspis_r1_cost_probe.verifier.View →
                    AspisX1.aspis_core.field.wide_exact.WideExact →
                      Aeneas.Std.Result.{0}
                        (Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.aspis_r1_cost_probe.verifier.Error) :=
fun {H} inst «public» proof hash hook val val1 val2 v val4 => do
  hook.note (AspisX1.aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 0#u8)
  let i2 ← AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.OFF_CERTIFICATE
  let s ←
    Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.{0} Aeneas.Std.U8) proof
        (Aeneas.Std.core.ops.range.RangeFrom.mk.{0} i2)
  let r8 ←
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks.{0} inst val v.final_message val4
        val2.rhs2 val1 s hash hook
  let cf8 ← Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch.{0, 0} r8
  match cf8 with
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a =>
      AspisRefine.Parser.joinMerkle inst «public» proof hash hook val
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual =>
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual.{0, 0, 0} Unit
        (Aeneas.Std.core.convert.FromSame.{0} AspisX1.aspis_r1_cost_probe.verifier.Error) residual
def AspisRefine.Parser.joinMerkle : {H : Type} →
  AspisX1.aspis_core.digest.Digest32.{0} H →
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public →
      Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
        H →
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
            AspisX1.aspis_r1_cost_probe.verifier.Prepared →
              Aeneas.Std.Result.{0}
                (Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.aspis_r1_cost_probe.verifier.Error) :=
fun {H} inst «public» proof hash hook val => do
  hook.note AspisX1.aspis_r1_cost_probe.verifier.Phase.Final
  let i3 ← AspisX1.aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT
  let i4 ← AspisX1.aspis_r1_cost_probe.compact.OFF_ROUND1
  let s1 ←
    Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0} Aeneas.Std.U8) proof
        (Aeneas.Std.core.ops.range.Range.mk.{0} i3 i4)
  let r9 ← Aeneas.Std.core.array.TryFromArrayCopySlice.try_from.{0} 32#usize Aeneas.Std.core.marker.CopyU8 s1
  let folded_root ← Aeneas.Std.core.result.Result.unwrap.{0, 0} Aeneas.Std.core.fmt.DebugTryFromSliceError r9
  let r10 ← AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle.{0} inst proof val folded_root hash
  let cf9 ← Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch.{0, 0} r10
  match cf9 with
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a => do
      hook.note (AspisX1.aspis_r1_cost_probe.verifier.Phase.Merkle 0#usize)
      Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())
    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual =>
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual.{0, 0, 0} Unit
        (Aeneas.Std.core.convert.FromSame.{0} AspisX1.aspis_r1_cost_probe.verifier.Error) residual

```
