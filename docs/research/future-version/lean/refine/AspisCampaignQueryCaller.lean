import AspisCampaignQueryRhoReplay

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

/-- Recover the actual parse, semantic and opening intermediates from a
successful prefix outcome, rather than adding them to the caller theorem. -/
theorem caller_prefix_reached
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (pub : SourcePublic) (proof : Slice U8) (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (hook : verifier.candidate.one_tx.Hook)
    (H : Oracle) (v : verifier.View) (sem : r1_semantic.Verified Unit) (o : OpeningOut)
    (h : callerPrefix (dig H) pub proof hook = .ok (.Ok (v,sem,o))) :
    ∃ scratch source, Parser.packedAllocatedParsePath proof scratch source ∧
      source.1 = v ∧
      Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem) ∧
      openingPrefix (dig H) sem source.1 = .ok o := by
  unfold callerPrefix at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    have he := Result.ok_injective h
    cases he
  | Ok source =>
    obtain ⟨scratch,cut⟩ := caller_front_success_cut ContractNe pub proof input image source hr
    obtain ⟨r,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      have he := Result.ok_injective h
      cases he
    | Ok pair =>
      rcases pair with ⟨sem',o'⟩
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      change (source.1,sem',o') = (v,sem,o) at he
      obtain ⟨hv,he⟩ := Prod.mk.inj he
      obtain ⟨hsem,ho⟩ := Prod.mk.inj he
      subst sem'
      subst o'
      unfold semanticOpeningPrefix at hs
      obtain ⟨r,hs,rest⟩ := Relation.bind_ok_inv _ _ _ hs
      obtain ⟨r',hm,rest⟩ := Relation.bind_ok_inv _ _ _ rest
      cases r with
      | Err e =>
        simp only [core.result.Result.map_err,bind_tc_eq,bind_ok,
          verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once] at hm
        have he := Result.ok_injective hm
        subst r'
        have he := Result.ok_injective rest
        cases he
      | Ok sem' =>
        simp only [core.result.Result.map_err,bind_tc_eq,bind_ok] at hm
        have he := Result.ok_injective hm
        subst r'
        obtain ⟨u,hu,rest⟩ := Relation.bind_ok_inv _ _ _ rest
        obtain ⟨opening,hopen,rest⟩ := Relation.bind_ok_inv _ _ _ rest
        have he := core.result.Result.Ok.inj (Result.ok_injective rest)
        obtain ⟨he,ho⟩ := Prod.mk.inj he
        subst sem'
        subst opening
        exact ⟨scratch,source,cut,hv,hs,hopen⟩

abbrev CallerQueryOut := core.result.Result
  (verifier.View × r1_semantic.Verified Unit × OpeningOut ×
    (QueryPairs.Indices × aspis_core.field.QM31 × Transcript.T)) verifier.Error

def attachQuery (v : verifier.View) (sem : r1_semantic.Verified Unit)
    (o : OpeningOut) (r : QueryRhoOut) : CallerQueryOut :=
  match r with | .Err e => .Err e | .Ok q => .Ok (v,sem,o,q)

def callerQueryPrefix (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) : Result CallerQueryOut := do
  let r ← callerPrefix inst pub proof hook
  match r with
  | .Err e => .ok (.Err e)
  | .Ok (v,sem,o) =>
    let q ← queryRhoPrefix inst v o
    .ok (attachQuery v sem o q)

def callerQueryCode (pub : SourcePublic) (proof : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) : DigCode CallerQueryOut := do
  let r ← callerCode pub proof hook
  match r with
  | .Err e => .done (.Err e)
  | .Ok (v,sem,o) =>
    let q ← queryRhoCode v o
    .done (attachQuery v sem o q)

theorem callerQueryCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    (callerQueryCode pub proof hook).run inst = callerQueryPrefix inst pub proof hook := by
  unfold callerQueryCode callerQueryPrefix
  simp only [Bind.bind,DigCode.run_bind,callerCode_source]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r <;> simp only [DigCode.run,DigCode.run_bind,queryRhoCode_source]

/-- Exact native continuation after this round's boundary. -/
def afterCallerQuery (inst : aspis_core.digest.Digest32 Unit)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (r : CallerQueryOut) : Result PrepareOut :=
  match r with
  | .Err e => .ok (.Err e,g)
  | .Ok (v,sem,o,q) => afterQueryRho inst sem v g o (.Ok q)

theorem caller_query_source_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst pub proof () hook g =
      (callerQueryPrefix inst pub proof hook >>= afterCallerQuery inst g) := by
  rw [caller_prefix_source_cut ContractNe inst pub proof input image hook g]
  unfold callerQueryPrefix
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r with
  | Err e => simp only [bind_ok,afterCallerQuery]
  | Ok pair =>
    rcases pair with ⟨v,sem,o⟩
    dsimp only
    rw [after_opening_query_rho_cut]
    simp only [bind_ok,Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind _)
    funext q
    cases q <;> rfl

#print axioms caller_prefix_reached
#print axioms callerQueryCode_source
#print axioms caller_query_source_cut
end AspisCampaign.SemanticCode
end
