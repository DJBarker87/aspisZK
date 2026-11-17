import AspisCampaignQueryRows
import AspisDigQueriesModel

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

abbrev QueryRhoOut := core.result.Result
  (QueryPairs.Indices × aspis_core.field.QM31 × Transcript.T) verifier.Error

def queryRhoAt (inst : aspis_core.digest.Digest32 Unit) (v : verifier.View)
    (t : Transcript.T) (row : U8) : Result QueryRhoOut := do
  let (r,t5) ← transcript.Transcript.queries inst t row v.final_message
  match r with
  | .Err e => .ok (.Err e)
  | .Ok qs =>
    let i ← lift (U8.wrapping_add row 1#u8)
    let s ← lift (Array.to_slice (Aeneas.Std.Array.empty U8))
    let (rho,t6) ← transcript.Transcript.scalar_k inst t5 i s
    .ok (.Ok (qs,rho,t6))

def queryRhoPrefix (inst : aspis_core.digest.Digest32 Unit) (v : verifier.View)
    (o : OpeningOut) : Result QueryRhoOut := do
  let i ← transport.Variant.folds v.variant
  queryRhoAt inst v o.2.2.2.2 (if i = 2#usize then 31#u8 else 30#u8)

def queryRhoAtCode (v : verifier.View) (t : Transcript.T) (row : U8) : DigCode QueryRhoOut := do
  let (r,t5) ← Transcript.queries t row v.final_message
  match r with
  | .Err e => .done (.Err e)
  | .Ok qs =>
    let i ← .ofResult (lift (U8.wrapping_add row 1#u8))
    let s ← .ofResult (lift (Array.to_slice (Aeneas.Std.Array.empty U8)))
    let (rho,t6) ← Transcript.scalar_k t5 i s
    .done (.Ok (qs,rho,t6))

def queryRhoCode (v : verifier.View) (o : OpeningOut) : DigCode QueryRhoOut := do
  let i ← .ofResult (transport.Variant.folds v.variant)
  queryRhoAtCode v o.2.2.2.2 (if i = 2#usize then 31#u8 else 30#u8)

theorem queryRhoAtCode_source (inst : aspis_core.digest.Digest32 Unit)
    (v : verifier.View) (t : Transcript.T) (row : U8) :
    (queryRhoAtCode v t row).run inst = queryRhoAt inst v t row := by
  unfold queryRhoAtCode queryRhoAt
  simp only [Bind.bind,DigCode.run_bind,Transcript.queries_source]
  apply congrArg (Aeneas.Std.bind _)
  funext pair
  rcases pair with ⟨r,t5⟩
  cases r <;> simp only [DigCode.run,DigCode.run_bind,DigCode.run_ofResult,
    Transcript.scalar_k_source,bind_tc_eq,bind_ok,uncurry]
  apply congrArg (Aeneas.Std.bind _)
  funext i
  apply congrArg (Aeneas.Std.bind _)
  funext s
  apply congrArg (Aeneas.Std.bind _)
  funext pair
  rcases pair with ⟨rho,t6⟩
  rfl

theorem queryRhoCode_source (inst : aspis_core.digest.Digest32 Unit)
    (v : verifier.View) (o : OpeningOut) :
    (queryRhoCode v o).run inst = queryRhoPrefix inst v o := by
  simp only [queryRhoCode,queryRhoPrefix,Bind.bind,DigCode.run_bind,
    DigCode.run_ofResult,queryRhoAtCode_source]

/-- The later continuation is retained literally, with no replay claim. -/
def afterQueryRho (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (o : OpeningOut) (r : QueryRhoOut) : Result PrepareOut := do
  match r with
  | .Err e => .ok (.Err e,g)
  | .Ok (qs,rho,t6) =>
    let (gamma,kappa,alpha0,alpha1,_) := o
    let g1 ← weights.powers 29#usize gamma
    let r1 ← verifier.prepared_claim inst sem v.y1 v.inactive g1 kappa
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue claim =>
      .ok (.Ok { variant := v.variant, roots := sem.roots, gamma := gamma, kappa := kappa, alpha := Array.make 2#usize [alpha0,alpha1], rho := rho, queries := qs, semantic_alpha := sem.alpha, z := sem.z, claim := claim, state := t6.state },g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        verifier.Prepared (core.convert.FromSame verifier.Error) residual
      .ok (r2,g1)

theorem after_opening_query_rho_cut (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (o : OpeningOut) :
    afterOpening inst sem v g o =
      (queryRhoPrefix inst v o >>= afterQueryRho inst sem v g o) := by
  rcases o with ⟨gamma,kappa,alpha0,alpha1,t4⟩
  unfold afterOpening queryRhoPrefix queryRhoAt afterQueryRho
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,uncurry]
  apply congrArg (Aeneas.Std.bind _)
  funext i
  by_cases hi : i = 2#usize <;> simp only [hi,ite_true,ite_false]
  all_goals
    apply congrArg (Aeneas.Std.bind _)
    funext pair
    rcases pair with ⟨r,t5⟩
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq,bind_ok,Aeneas.Std.bind_assoc,uncurry] <;> try rfl

#print axioms queryRhoAtCode_source
#print axioms queryRhoCode_source
#print axioms after_opening_query_rho_cut
end AspisCampaign.SemanticCode
end
