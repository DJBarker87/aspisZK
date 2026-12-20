import Erase
namespace V2.Refine
open Aeneas Aeneas.Std
noncomputable section
variable {α β γ : Type}

theorem erase_option (o : Option α) (a : Plan β) (b : α → Plan β) :
    (Option.casesOn (motive := fun _ => Plan β) o a b).erase =
    match o with | none => a.erase | some x => (b x).erase := by cases o <;> rfl

theorem erase_result (o : core.result.Result α β) (a : α → Plan γ) (b : β → Plan γ) :
    (core.result.Result.casesOn (motive := fun _ => Plan γ) o a b).erase =
    match o with | .Ok x => (a x).erase | .Err y => (b y).erase := by cases o <;> rfl

theorem erase_branch (o : core.ops.control_flow.ControlFlow α β)
    (a : β → Plan γ) (b : α → Plan γ) :
    (core.ops.control_flow.ControlFlow.casesOn (motive := fun _ => Plan γ) o a b).erase =
    match o with | .Continue x => (a x).erase | .Break y => (b y).erase := by cases o <;> rfl

theorem erase_tuple (p : α × β) (f : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) p f = f p.1 p.2 := by cases p; rfl

open Lean Elab Tactic Meta in
elab "expandBranches" : tactic => do
  let g ← getMainGoal
  let target ← deltaExpand (← g.getType) (fun n => n.toString.contains ".match_")
  replaceMainGoal [← g.replaceTargetDefEq target]

theorem erase_uncurry (f : α → β → γ) :
    Aeneas.Std.uncurry f = fun p => f p.1 p.2 := by funext p; cases p; rfl

#print axioms erase_uncurry
#print axioms erase_tuple
#print axioms erase_option
#print axioms erase_result
#print axioms erase_branch
end
end V2.Refine
