import AspisCampaignReachedCodeSemantic
import AspisCampaignReachedCodeOpening

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

private theorem caller_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program := rfl

abbrev SemanticOpeningOut := core.result.Result
  (r1_semantic.Verified Unit × OpeningOut) verifier.Error

/-- Literal reached caller cut, ending before queries/rho. -/
def semanticOpeningPrefix (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix) : Result SemanticOpeningOut := do
  let r ← Parser.semanticAfterPrefix inst pub () source.2
  let r ← core.result.Result.map_err
    (verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError inst) r ()
  match r with
  | .Err e => .ok (.Err e)
  | .Ok sem =>
    let _ ← verifier.candidate.one_tx.Hook.note hook verifier.Phase.Semantic
    let opening ← openingPrefix inst sem source.1
    .ok (.Ok (sem,opening))

def semanticOpeningCode (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix) : DigCode SemanticOpeningOut := do
  let r ← afterPrefixCode pub () source.2
  let r ← .ofResult (core.result.Result.map_err
    (verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError dummy) r ())
  match r with
  | .Err e => .done (.Err e)
  | .Ok sem =>
    let _ ← .ofResult (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Semantic)
    let opening ← openingCode sem source.1
    .done (.Ok (sem,opening))

theorem semanticOpeningCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix) :
    (semanticOpeningCode pub hook source).run inst = semanticOpeningPrefix inst pub hook source := by
  unfold semanticOpeningCode semanticOpeningPrefix
  simp only [Bind.bind,DigCode.run_bind,DigCode.run_ofResult,afterPrefixCode_source]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r <;> simp only [DigCode.run,DigCode.run_bind,DigCode.run_ofResult,openingCode_source]

/-- Exact cut of the emitted Prepared caller. Every rejection and abort before
the boundary is returned unchanged; the query/rho continuation is retained. -/
theorem reached_caller_cut (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Parser.preparePackedAfterPrefix inst pub () hook g source = (do
      let r ← semanticOpeningPrefix inst pub hook source
      match r with
      | .Err e => .ok (.Err e,g)
      | .Ok (sem,opening) => afterOpening inst sem source.1 g opening) := by
  unfold Parser.preparePackedAfterPrefix semanticOpeningPrefix
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq,bind_ok]
    rfl
  | Ok sem =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
      Aeneas.Std.bind_assoc,prepared_opening_cut]

/-- The single round-14 composition: the literal reached semantic/opening
prefix has the same ordered log AND complete Result when replayed from the
same model run. The model run itself is also unchanged by that replay.
No semantic, sampler, opening or whole-verifier success premise occurs. -/
theorem reached_caller_model_prefix_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (semanticOpeningCode pub hook source).program =
        eval H (semanticOpeningCode pub hook source).program ∧
      semanticOpeningPrefix (dig J) pub hook source =
        semanticOpeningPrefix (dig H) pub hook source ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have he : eval J (semanticOpeningCode pub hook source).program =
      eval H (semanticOpeningCode pub hook source).program := by
    unfold semanticOpeningCode
    simp only [Bind.bind]
    apply reached_eval_bind H J
    · exact reached_code_semantic_model_replay ContractNe D pub proof input scratch source image cut H
    · intro r hsem
      rw [afterPrefixCode_source] at hsem
      apply reached_eval_pure H J
      intro r' hmap
      cases r with
      | Err e =>
        have h : r' = .Err (verifier.Error.Semantic) := by
          have hm := hmap
          simp only [core.result.Result.map_err,bind_tc_eq,bind_ok,
            verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once] at hm
          exact (Result.ok_injective hm).symm
        subst r'
        exact caller_done_replay H J _
      | Ok sem =>
        have h : r' = .Ok sem := by
          have hm := hmap
          simp only [core.result.Result.map_err,bind_tc_eq,bind_ok] at hm
          exact (Result.ok_injective hm).symm
        subst r'
        apply reached_eval_pure H J
        intro u hu
        apply reached_eval_bind H J
        · exact reached_code_opening_model_replay ContractNe D pub proof input scratch source image cut H sem hsem
        · intro opening hopen
          exact caller_done_replay H J _
  refine ⟨he,?_,model_run_replay D input H⟩
  have hv := congrArg Prod.snd he
  simpa only [DigCode.eval_value,semanticOpeningCode_source] using hv

set_option pp.fullNames true
#check @reached_caller_model_prefix_replay
#print axioms caller_done_replay
#print axioms semanticOpeningCode_source
#print axioms reached_caller_cut
#print axioms reached_caller_model_prefix_replay
end AspisCampaign.SemanticCode
end
