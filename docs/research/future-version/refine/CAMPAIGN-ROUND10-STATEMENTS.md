# Round 10 full statements and axioms audit

Exact stdout from `CAMPAIGN-r10-audit-1` (exit 0, X20).
This is a partial source boundary replay, not a joined pinned campaign theorem.

```lean
AspisCampaign.InputBoundary.verifier_front_gate : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
    Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ())
      (ite.{1} (Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.true)
        (AspisCampaign.InputBoundary.continueVerifier
          (AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof)
          (AspisRefine.Parser.joinPrepare inst pub proof ()
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE))
        (Aeneas.Std.Result.ok.{0}
          (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Parse)))
'AspisCampaign.InputBoundary.verifier_front_gate' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.verifier_wrong_length : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
    Ne.{1} (List.length.{0} ↑proof) 55815 →
      Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ())
        (Aeneas.Std.Result.ok.{0}
          (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Parse))
'AspisCampaign.InputBoundary.verifier_wrong_length' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.header_rejection_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
    Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.false →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
'AspisCampaign.InputBoundary.header_rejection_replay' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.finish_result_exact : ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (s : AspisRefine.Stage2.Statement) (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  Eq.{1} (AspisRefine.Stage2.finish inst s pub proof)
    (AspisCampaign.InputBoundary.finishResult s
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ()))
'AspisCampaign.InputBoundary.finish_result_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.solana_msg.sol_log,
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
AspisCampaign.InputBoundary.finish_header_rejection : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (s : AspisRefine.Stage2.Statement)
    (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
    Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.false →
      Eq.{1} (AspisRefine.Stage2.finish inst s pub proof) do
        AspisX1.solana_msg.sol_log
            (AspisCampaign.SourceObservations.errorText AspisX1.aspis_r1_cost_probe.verifier.Error.Parse)
        Aeneas.Std.Result.ok.{0}
            (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.solana_program_error.ProgramError.InvalidInstructionData)
'AspisCampaign.InputBoundary.finish_header_rejection' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.solana_msg.sol_log,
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
AspisCampaign.InputBoundary.inputImage_exists_iff : ∀ (pub : AspisRefine.Join.Public)
  (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  (∃ input, AspisRefine.Stage2.InputImage pub proof input) ↔
    (∃ mpub, Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub))) ∧
      ∃ parsed, Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed)
'AspisCampaign.InputBoundary.inputImage_exists_iff' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.InputBoundary.continueVerifier_non_success : ∀
  (r next :
    Aeneas.Std.Result.{0} (Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.aspis_r1_cost_probe.verifier.Error)),
  Ne.{1} r (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
    Eq.{1} (AspisCampaign.InputBoundary.continueVerifier r next) r
'AspisCampaign.InputBoundary.continueVerifier_non_success' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisCampaign.InputBoundary.verifier_domain_split : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
    Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ())
      (ite.{1} (Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.true)
        (ite.{1}
          (Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof)
            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())))
          (AspisRefine.Parser.joinPrepare inst pub proof ()
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
          (AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof))
        (Aeneas.Std.Result.ok.{0}
          (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Parse)))
'AspisCampaign.InputBoundary.verifier_domain_split' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.scan_rejection_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
    Ne.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
'AspisCampaign.InputBoundary.scan_rejection_replay' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.outside_inputImage_iff : ∀ (pub : AspisRefine.Join.Public)
  (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  (¬∃ input, AspisRefine.Stage2.InputImage pub proof input) ↔
    (¬∃ mpub, Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub))) ∨
      Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) Option.none.{0}
'AspisCampaign.InputBoundary.outside_inputImage_iff' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.InputBoundary.verifier_outside_admission : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
    ¬AspisRefine.Parser.PackedCallerAdmitted proof →
      Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ())
        (AspisCampaign.InputBoundary.frontResult proof)
'AspisCampaign.InputBoundary.verifier_outside_admission' depends on axioms: [propext,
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
AspisCampaign.InputBoundary.boundary_result_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisRefine.Stage2.Statement) (pub : AspisRefine.Join.Public)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
    ¬AspisRefine.Parser.PackedCallerAdmitted proof →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (Prod.mk.{0, 0}
              (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
              (AspisRefine.Stage2.finish (AspisRefine.dig H) s pub proof))
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
'AspisCampaign.InputBoundary.boundary_result_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.solana_msg.sol_log,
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
AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop
def AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
∀ {n : Aeneas.Std.Usize} (s : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (a : Aeneas.Std.Array.{0} Aeneas.Std.U8 n),
  Eq.{1} (AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{0, 0} Aeneas.Std.core.cmp.PartialEqU8 s a)
    (Aeneas.Std.Result.ok.{0} (Decidable.decide (Ne.{1} ↑s ↑a)))
AspisContracts.CoreArraySliceOps.arrayMap : Prop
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
AspisContracts.CoreIteratorAny.chunksExactU8 : Prop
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
AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop
def AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
∀ {T E F : Type} (inst : Aeneas.Std.core.ops.function.FnOnce.{0, 0, 0} F E T)
  (r : Aeneas.Std.core.result.Result.{0, 0} T E) (f : F),
  Eq.{1} (AspisX1.core.result.Result.unwrap_or_else.{0, 0, 0} inst r f)
    (match r with
    | Aeneas.Std.core.result.Result.Ok.{0, 0} x => Aeneas.Std.Result.ok.{0} x
    | Aeneas.Std.core.result.Result.Err.{0, 0} e => Aeneas.Std.core.ops.function.FnOnce.call_once.{0, 0, 0} inst f e)
AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop
def AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
∀ {T : Type} (A : Type) (v : Aeneas.Std.alloc.vec.Vec.{0} T) (n : Aeneas.Std.Usize)
  (r : Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.alloc.collections.TryReserveError)
  (out : Aeneas.Std.alloc.vec.Vec.{0} T),
  Eq.{1} (AspisX1.alloc.vec.Vec.try_reserve_exact.{0, 0} A v n) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} r out)) →
    Eq.{1} out v
AspisContracts.TrustedStd.rangeClone : Prop
def AspisContracts.TrustedStd.rangeClone : Prop :=
∀ (r : Aeneas.Std.core.ops.range.Range.{0} Aeneas.Std.Usize),
  Eq.{1} (AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{0} Aeneas.Std.core.clone.CloneUsize r)
    (Aeneas.Std.Result.ok.{0} r)
AspisRefine.Stage2.rust_failure_bound_oca_lib : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
      AspisContracts.CoreIteratorAny.chunksExactU8 →
        AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
          AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
            AspisContracts.TrustedStd.rangeClone →
              ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
                (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0} (List.length.{0} (AspisV8R19.MemoizedProgramLaw.eval H P).1) Q) →
                  ∀ (c : AspisRefine.Stage2.EntryContext)
                    (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0}
                      (HAdd.hAdd.{0, 0, 0}
                        (AspisV8R19.OracleResampling.mean.{0} fun H =>
                          AspisRefine.Transport.rustFailureMass AspisRefine.Stage2.RustAccepts c D P
                            (AspisRefine.Extension.extendWith
                              (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                        (AspisR1.QueryScanModelFailure.failureProbability (HPow.hPow.{0, 0, 0} 2 18)))
                      (HAdd.hAdd.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HAdd.hAdd.{0, 0, 0} (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q 1111))
                            (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑Q) AspisPerStep.RowStarts.capMax)
                              AspisRowStarts40.verifierCharge40))
                          (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                        (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))
'AspisRefine.Stage2.rust_failure_bound_oca_lib' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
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
