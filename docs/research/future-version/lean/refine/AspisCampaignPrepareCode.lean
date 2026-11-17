import AspisCampaignCodeReplay
import AspisParserPrepareComposition

/-! The semantic/Prepared source cut composed with the landed P1 parser row.
This preserves every result; it does not yet identify the source calls with
the completed model verifier's read log. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisRefine.Parser
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

abbrev SourcePublic := aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public

abbrev PrepareOut := core.result.Result verifier.Prepared verifier.Error ×
  Array aspis_core.field.wide_exact.WideExact 29#usize

def afterPrefixCode (pub : SourcePublic) (hash : Unit) (p : r1_wire.Prefix) :
    DigCode (core.result.Result (r1_semantic.Verified Unit) r1_wire.Error) := do
  let r1 ← publicTranscript pub hash p.c1_root
  let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
  match cf1 with
  | .Continue initial =>
    let (r2,t) ← beginSemantic p initial
    let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r2)
    match cf2 with
    | .Continue challenges => semanticFinish pub p t challenges
    | .Break residual => .ofResult (
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (r1_semantic.Verified Unit) (core.convert.FromSame r1_wire.Error) residual)
  | .Break residual => .ofResult (
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (r1_semantic.Verified Unit) (core.convert.FromSame r1_wire.Error) residual)

theorem afterPrefixCode_source (D : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hash : Unit) (p : r1_wire.Prefix) :
    (afterPrefixCode pub hash p).run D = semanticAfterPrefix D pub hash p := by
  unfold afterPrefixCode semanticAfterPrefix
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    uncurry, publicTranscript_source, beginSemantic_source, semanticFinish_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, uncurry, publicTranscript_source, beginSemantic_source, semanticFinish_source])

def prepareAfterPrefixCode (pub : SourcePublic) (hash : Unit)
    (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) : DigCode PrepareOut := do
  let r5 ← afterPrefixCode pub hash source.2
  let r6 ← .ofResult (core.result.Result.map_err
    (verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
      dummy) r5 ())
  let cf4 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r6)
  match cf4 with
  | .Continue sem =>
    let _ ← .ofResult (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Semantic)
    preparedNew sem source.1 hash g
  | .Break residual =>
    let r7 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      verifier.Prepared (core.convert.FromSame verifier.Error) residual)
    .done (r7,g)

theorem prepareAfterPrefixCode_source (D : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hash : Unit) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) :
    (prepareAfterPrefixCode pub hash hook g source).run D =
      preparePackedAfterPrefix D pub hash hook g source := by
  unfold prepareAfterPrefixCode preparePackedAfterPrefix
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    afterPrefixCode_source, preparedNew_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, afterPrefixCode_source, preparedNew_source])

/-- P1 supplies the actual allocated parser cut. No semantic, Prepared or
whole-verifier success is assumed. The parser refinement is reused verbatim. -/
theorem prepare_packed_model_code
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : aspis_core.digest.Digest32 Unit) (pub : SourcePublic)
    (proof : Slice U8) (hash : Unit) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (scratch : alloc.vec.Vec U8) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
    (ha : aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch))
    (hp : AspisOneTx.parseSummed (modelBytes proof) = some parsed) :
    ∃ source, packedAllocatedParsePath proof scratch source ∧
      abstractPackedParsed proof source = parsed ∧
      verifier.candidate.one_tx.prepare_packed D pub proof hash hook g =
        (prepareAfterPrefixCode pub hash hook g source).run D := by
  obtain ⟨source,hpath,hab,hr⟩ := prepare_packed_model_cut ContractNe D pub proof hash hook g
    scratch parsed ha hp
  exact ⟨source,hpath,hab,hr.trans (prepareAfterPrefixCode_source D pub hash hook g source).symm⟩

/-- The whole reached semantic/Prepared suffix is a function of its own
complete source digest log. Model-log coverage remains a separate obligation. -/
theorem prepare_after_prefix_source_replay
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) (H : Oracle) :
    preparePackedAfterPrefix (dig H) pub () hook g source =
      observeCode (prepareAfterPrefixCode pub () hook g source)
        (AspisV8R19.MemoizedProgramLaw.eval H
          (prepareAfterPrefixCode pub () hook g source).program).1 := by
  rw [← prepareAfterPrefixCode_source]
  exact code_replay _ H

set_option pp.fullNames true
#check @afterPrefixCode_source
#print axioms afterPrefixCode_source
#check @prepareAfterPrefixCode_source
#print axioms prepareAfterPrefixCode_source
#check @prepare_packed_model_code
#print axioms prepare_packed_model_code
#check @prepare_after_prefix_source_replay
#print axioms prepare_after_prefix_source_replay
end AspisCampaign.SemanticCode
end
