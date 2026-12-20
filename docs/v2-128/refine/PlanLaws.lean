import ObserveRules
import TraceRules
namespace V2.Refine
open Aeneas Aeneas.Std
noncomputable section
variable {α β γ : Type}

theorem dialogue_assoc (t : Dialogue α) (f : α → Dialogue β) (g : β → Dialogue γ) :
    (t.seq f).seq g = t.seq (fun a => (f a).seq g) := by
  induction t with
  | cut => rfl
  | stop r =>
    rcases outcome r with e | ⟨err,e⟩ | ⟨a,e⟩ <;> subst r <;>
      simp only [Dialogue.seq,Result.match.div,Result.match.ok,Result.match.fail]
  | ask k q ih =>
    simp only [Dialogue.seq,ih]

theorem plan_eq {p q : Plan α} (e : p.erase = q.erase) (v : ∀ n, p.view n = q.view n) :
    p = q := by
  cases p
  cases q
  cases e
  cases funext v
  rfl

theorem plan_assoc (x : Plan α) (f : α → Plan β) (g : β → Plan γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  apply plan_eq
  · simp only [erase_seq,Aeneas.Std.bind_assoc]
  intro n
  exact dialogue_assoc (x.view n) (fun a => (f a).view n) (fun b => (g b).view n)

theorem plan_if (p : Prop) [Decidable p] (a b : Plan α) (f : α → Plan β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl

theorem plan_return (a : α) (f : α → Plan β) : ((pure a : Plan α) >>= f) = f a := by
  apply plan_eq
  · rw [erase_seq,erase_pure,bind_ok]
  · exact local_ok a f

theorem plan_ok (a : α) : Plan.localCall (Result.ok a) = (pure a : Plan α) := rfl

#print axioms dialogue_assoc
#print axioms plan_eq
#print axioms plan_assoc
#print axioms plan_if
#print axioms plan_return
#print axioms plan_ok
end
end V2.Refine
