import CallSplit
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

variable {H : Bytes → Block} {α β : Type}
abbrev StageResult (α : Type) := core.result.Result α verifier.Error
abbrev StageBranch (α : Type) := core.ops.control_flow.ControlFlow (StageResult Never) α

def propagate (e : StageResult Never) : Plan (StageResult Unit) :=
  monadLift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    Unit (core.convert.FromSame verifier.Error) e)

theorem pass {r : StageResult α} {k : StageBranch α → Plan (StageResult Unit)} {ks}
    (ev : Returns H ((monadLift (core.result.Result.Insts.CoreOpsTry.branch r) : Plan _) >>= k)
      (.Ok ()) ks)
    (err : ∀ e, k (.Break (.Err e)) = propagate (.Err e)) :
    ∃ x, r = .Ok x ∧ Returns H (k (.Continue x)) (.Ok ()) ks := by
  cases r with
  | Ok a =>
    exact ⟨a,rfl,(returns_ok _ k _ _).mp ev⟩
  | Err e =>
    have no : Returns H (k (.Break (.Err e))) (.Ok ()) ks := (returns_ok _ k _ _).mp ev
    rw [err] at no
    have bad := no.1
    simp [propagate,erase_local,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at bad

#print axioms pass
end
end V2.Refine
