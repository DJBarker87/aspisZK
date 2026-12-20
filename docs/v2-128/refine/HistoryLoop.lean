import History
namespace V2.Refine
open Aeneas Aeneas.Std Aeneas.Data.Coinductive Lean.Order
noncomputable section
variable {α β : Type}

def views (f : α → Plan (ControlFlow α β)) : ℕ → α → Dialogue β
  | 0, _ => .cut
  | n+1, a => ((f a).view n).seq fun
    | .done b => .stop (.ok b)
    | .cont a' => views f n a'

unseal Result in
theorem captures_adm (t : ℕ → Dialogue α) : admissible (fun r => Captures r t) := by
  intro c hc all H h live
  generalize eq : CCPO.csup hc = r at live ⊢
  cases r with
  | div => contradiction
  | ret a => exact all _ (ITree.csup_ret_mem (E := RustEffect) (R := α) (c := c) (value := a) hc eq) H h live
  | vis i k =>
    obtain ⟨k',hk'⟩ := ITree.csup_vis_mem (E := RustEffect) (R := α) (c := c) (i := i) (k := k) hc eq
    have same : k' = k := by cases i; funext x; exact x.elim
    subst k'
    exact all _ hk' H h live

theorem captured_loop (f : α → Plan (ControlFlow α β)) :
    ∀ a, Captures (loop (fun x => (f x).erase) a) (fun n => views f n a) := by
  refine loop.fixpoint_induct (fun x => (f x).erase)
    (fun recFun => ∀ a, Captures (recFun a) (fun n => views f n a)) ?_ ?_
  · apply admissible_pi
    intro a
    exact admissible_apply (fun a r => Captures r (fun n => views f n a)) a (captures_adm _)
  intro recFun ih a H h live
  let next : ControlFlow α β → Plan β := fun
    | .done b => Plan.localCall (.ok b)
    | .cont a' => ⟨recFun a',fun n => views f n a',ih a'⟩
  have er : (fun x => (next x).erase) = fun x => match x with
      | .cont a' => recFun a'
      | .done b => Result.ok b := by funext x; cases x <;> rfl
  have seen (n : ℕ) : (fun x => (next x).view n) = fun x => match x with
      | .done b => Dialogue.stop (.ok b)
      | .cont a' => views f n a' := by funext x; cases x <;> rfl
  have step := captured_bind _ _ next (f a).valid
  rw [er] at step
  obtain ⟨ks,n,hn⟩ := step H h live
  refine ⟨ks,n+1,?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    have u := hn m (by omega)
    dsimp only at u
    rw [seen m] at u
    exact u

def Plan.repeatLoop (f : α → Plan (ControlFlow α β)) (a : α) : Plan β :=
  ⟨loop (fun x => (f x).erase) a,fun n => views f n a,captured_loop f a⟩

#print axioms captures_adm
#print axioms captured_loop
end
end V2.Refine
