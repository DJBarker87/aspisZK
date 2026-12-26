import DispatchVerifier
namespace V2.Refine
open Aeneas Aeneas.Std Aeneas.Data.Coinductive Lean.Order AspisV2 V2.Sound.RO.Exchange
noncomputable section

def oracle (H : Bytes → Block) : Handler := fun p => .ok (H (keyBytes p))

variable {α β : Type} {H : Bytes → Block}

/-- A finite run for any total answer function, independent of the host syscall. -/
inductive Visits (H : Bytes → Block) : {α : Type} → Program α → List Bytes → Result α → Prop where
  | silent {α : Type} {r : Result α} (live : r ≠ .div) : Visits H (.silent r) [] r
  | digest (p : Parts) : Visits H (.digest p) [keyBytes p] (.ok (H (keyBytes p)))
  | seq {α β : Type} {x : Program α} {f : α → Program β} {a : α} {p q r}
      (first : Visits H x p (.ok a)) (next : Visits H (f a) q r) :
      Visits H (.seq x f) (p ++ q) r
  | abort {α β : Type} {x : Program α} {f : α → Program β} {p e}
      (first : Visits H x p (.fail e)) : Visits H (.seq x f) p (.fail e)
  | done {α β : Type} {f : α → Program (ControlFlow α β)} {a b p}
      (step : Visits H (f a) p (.ok (.done b))) : Visits H (.iter f a) p (.ok b)
  | cont {α β : Type} {f : α → Program (ControlFlow α β)} {a a' p q r}
      (step : Visits H (f a) p (.ok (.cont a'))) (rest : Visits H (.iter f a') q r) :
      Visits H (.iter f a) (p ++ q) r
  | error {α β : Type} {f : α → Program (ControlFlow α β)} {a e p}
      (step : Visits H (f a) p (.fail e)) : Visits H (.iter f a) p (.fail e)

def FiniteVisit (H : Bytes → Block) (x : Program α) (r : Result α) :=
  r ≠ .div → ∃ ks, Visits H x ks r

unseal Result in
theorem visit_adm (H : Bytes → Block) (x : Program α) : admissible (FiniteVisit H x) := by
  intro c hc all live
  generalize eq : CCPO.csup hc = r at live ⊢
  cases r with
  | div => contradiction
  | ret a => exact all _ (ITree.csup_ret_mem (E := RustEffect) (R := α) (c := c) (value := a) hc eq) live
  | vis i k =>
    obtain ⟨k',hk'⟩ := ITree.csup_vis_mem (E := RustEffect) (R := α) (c := c) (i := i) (k := k) hc eq
    have same : k' = k := by cases i; funext y; exact y.elim
    subst k'
    exact all _ hk' live

theorem visit_loop (f : α → Program (ControlFlow α β))
    (body : ∀ a, FiniteVisit H (f a) ((f a).run (oracle H))) :
    ∀ a, FiniteVisit H (.iter f a) (loop (fun x => (f x).run (oracle H)) a) := by
  refine loop.fixpoint_induct (fun x => (f x).run (oracle H))
    (fun recFun => ∀ a, FiniteVisit H (.iter f a) (recFun a)) ?_ ?_
  · apply admissible_pi
    intro a
    exact admissible_apply (fun a r => FiniteVisit H (.iter f a) r) a (visit_adm H _)
  intro recFun ih a live
  dsimp only at live ⊢
  have run := body a
  rcases outcome ((f a).run (oracle H)) with e | ⟨err,e⟩ | ⟨b,e⟩
  · exact (live (by rw [e,bind_div])).elim
  · rw [e] at run
    rw [e,bind_fail]
    obtain ⟨ps,step⟩ := run fail_not_div
    exact ⟨ps,.error step⟩
  · rw [e] at run
    rw [e,bind_ok] at live ⊢
    obtain ⟨ps,step⟩ := run ok_not_div
    cases b with
    | done b => exact ⟨ps,.done step⟩
    | cont a' =>
      obtain ⟨qs,rest⟩ := ih a' live
      exact ⟨_,.cont step rest⟩

theorem visit (x : Program α) (H : Bytes → Block) :
    FiniteVisit H x (x.run (oracle H)) := by
  induction x with
  | silent r =>
    rw [Program.run]
    exact fun live => ⟨[],.silent live⟩
  | digest p =>
    rw [Program.run]
    exact fun _ => ⟨_,.digest p⟩
  | seq x f ih jh =>
    rw [Program.run]
    intro live
    rcases outcome (x.run (oracle H)) with e | ⟨err,e⟩ | ⟨b,e⟩
    · exact (live (by rw [e,bind_div])).elim
    · rw [e] at ih
      rw [e,bind_fail]
      obtain ⟨ps,step⟩ := ih fail_not_div
      exact ⟨ps,.abort step⟩
    · rw [e] at ih
      rw [e,bind_ok] at live ⊢
      obtain ⟨ps,step⟩ := ih ok_not_div
      obtain ⟨qs,rest⟩ := jh b live
      exact ⟨_,.seq step rest⟩
  | iter f a ih =>
    rw [Program.run]
    exact visit_loop f ih a

#print axioms visit_adm
#print axioms visit_loop
#print axioms visit
end
end V2.Refine
