import Execution
namespace V2.Refine
open Aeneas Aeneas.Std Aeneas.Data.Coinductive Lean.Order AspisV2 V2.Sound.RO.Exchange
noncomputable section
variable {α β : Type}

def Realised (x : Program α) (r : Result α) :=
  r ≠ .div → ∃ ps, Executes x ps r

unseal Result in
theorem realised_adm (x : Program α) : admissible (Realised x) := by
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

theorem outcome (r : Result α) : r = .div ∨ (∃ e, r = .fail e) ∨ ∃ a, r = .ok a := by
  cases r with
  | div => exact .inl rfl
  | ret a => exact .inr (.inr ⟨a,rfl⟩)
  | vis i k =>
    cases i with
    | fail e =>
      refine .inr (.inl ⟨e,?_⟩)
      rw [Result.fail_eq_vis]
      congr 1
      funext x
      exact x.elim

theorem realised_loop (f : α → Program (ControlFlow α β))
    (body : ∀ a, Realised (f a) (f a).observe.erase) :
    ∀ a, Realised (.iter f a) (loop (fun x => (f x).observe.erase) a) := by
  refine loop.fixpoint_induct (fun x => (f x).observe.erase)
    (fun recFun => ∀ a, Realised (.iter f a) (recFun a)) ?_ ?_
  · apply admissible_pi
    intro a
    exact admissible_apply (fun a r => Realised (.iter f a) r) a (realised_adm _)
  intro recFun ih a live
  dsimp only at live ⊢
  have run := body a
  rcases outcome (f a).observe.erase with e | ⟨err,e⟩ | ⟨b,e⟩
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

theorem realised (x : Program α) (H : Bytes → Block) (h : SHA H) :
    Realised x x.observe.erase := by
  induction x with
  | silent r =>
    rw [Program.observe]
    exact fun live => ⟨[],.silent live⟩
  | digest p =>
    rw [Program.observe]
    have e := h p
    change Realised _ (Aeneas.Std.bind (solana_sha256_hasher.hashv p) solana_hash.Hash.to_bytes)
    rcases outcome (solana_sha256_hasher.hashv p) with v | ⟨err,v⟩ | ⟨d,v⟩
    · rw [v,bind_div] at e
      simp at e
    · rw [v,bind_fail] at e
      simp at e
    · rw [v,bind_ok] at e ⊢
      rw [e]
      exact fun _ => ⟨[p],.digest v e⟩
  | seq x f ih jh =>
    rw [Program.observe,erase_seq]
    intro live
    rcases outcome x.observe.erase with e | ⟨err,e⟩ | ⟨b,e⟩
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
    rw [Program.observe,erase_loop]
    exact realised_loop f ih a

theorem operational (x : Program α) (H : Bytes → Block) (h : SHA H)
    (ks : List Bytes) (r : Result α) :
    (∃ ps, Executes x ps r ∧ ps.map keyBytes = ks) ↔
      x.observe.erase = r ∧ r ≠ .div ∧ callsOf x.observe H = ks := by
  constructor
  · rintro ⟨ps,run,rfl⟩
    obtain ⟨eq,live,n,hn⟩ := run.matches_run H h
    refine ⟨eq,live,settled_eq n ?_⟩
    intro m hm
    simp only [hn m hm,Option.map_some,Option.getD_some]
  · rintro ⟨rfl,live,rfl⟩
    obtain ⟨ps,run⟩ := realised x H h live
    obtain ⟨_,_,n,hn⟩ := run.matches_run H h
    refine ⟨ps,run,(settled_eq n ?_).symm⟩
    intro m hm
    simp only [hn m hm,Option.map_some,Option.getD_some]

#print axioms realised_adm
#print axioms outcome
#print axioms realised_loop
#print axioms realised
#print axioms operational
end
end V2.Refine
