import Reify
import VerifierHistory
namespace V2.Refine
open Aeneas Aeneas.Std
noncomputable section
variable {α β γ : Type}

theorem observe_if (p : Prop) [Decidable p] (x y : Program α) :
    (if p then x else y).observe = if p then x.observe else y.observe := by split <;> rfl

theorem observe_dite (p : Prop) [Decidable p] (x : p → Program α) (y : ¬p → Program α) :
    (dite p x y).observe = dite p (fun h => (x h).observe) (fun h => (y h).observe) := by
  split <;> rfl

theorem observe_option (o : Option α) (a : Program β) (b : α → Program β) :
    (Option.casesOn (motive := fun _ => Program β) o a b).observe =
    Option.casesOn (motive := fun _ => Plan β) o a.observe (fun x => (b x).observe) := by
  cases o <;> rfl

theorem observe_result (o : core.result.Result α β) (a : α → Program γ) (b : β → Program γ) :
    (core.result.Result.casesOn (motive := fun _ => Program γ) o a b).observe =
    core.result.Result.casesOn (motive := fun _ => Plan γ) o
      (fun x => (a x).observe) (fun x => (b x).observe) := by cases o <;> rfl

theorem observe_branch (o : core.ops.control_flow.ControlFlow α β)
    (a : β → Program γ) (b : α → Program γ) :
    (core.ops.control_flow.ControlFlow.casesOn (motive := fun _ => Program γ) o a b).observe =
    core.ops.control_flow.ControlFlow.casesOn (motive := fun _ => Plan γ) o
      (fun x => (a x).observe) (fun x => (b x).observe) := by cases o <;> rfl

theorem observe_tuple {δ : Type 1} (p : α × β) (f : α → β → δ) :
    Prod.casesOn (motive := fun _ => δ) p f = f p.1 p.2 := by cases p; rfl

#print axioms observe_if
#print axioms observe_dite
#print axioms observe_option
#print axioms observe_result
#print axioms observe_branch
#print axioms observe_tuple
end
end V2.Refine
