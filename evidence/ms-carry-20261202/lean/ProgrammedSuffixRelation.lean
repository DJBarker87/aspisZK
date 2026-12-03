import ProgrammedStoreContinuation

/-! Full continuation coupling from the actual reached-call log. Native stores
are ignored, simulator stores remain related, and all oracle activity survives. -/
set_option autoImplicit false
namespace ManySpend.StoreRelation
open HonestCall HonestCall.Rev2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem simulated_suffix (R : SimStore → SimStore → Prop)
    (read : ∀ q a ss tt, R ss tt → R (RP.base.simObserveRead q a ss) (RP.base.simObserveRead q a tt))
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (lo : Nat) (H : Q → A)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (phase : ∀ i c r ss tt state, lo ≤ i →
      Entry.event (.request i r (RP.base.publicOf d.family c r)) ∈ log → R ss tt →
      let a := (simPhaseCall RP i c r (RP.base.publicOf d.family c r) ss
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H state
      let b := (simPhaseCall RP i c r (RP.base.publicOf d.family c r) tt
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H state
      a.result.1 = b.result.1 ∧ a.journal = b.journal ∧ a.final = b.final ∧ R a.result.2 b.result.2)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st st' ss tt i j o state, lo ≤ i → R ss tt →
      (∀ e ∈ entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H state).journal, e ∈ log) →
      Agree R ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H state)
        ((pscheduled RP E (fun _ => .simulated) d C c st' tt i j o).runFrom H state) := by
  induction C with
  | stop b => intro c st st' ss tt i j o state hi h incl; exact ⟨rfl,rfl,rfl,h⟩
  | ask q next ih =>
    intro c st st' ss tt i j o state hi h incl
    have hin : ∀ e ∈ entries ((pscheduled RP E (fun _ => .simulated) d
        (next (effective state.patches H q)) c (RP.base.observeRead q (effective state.patches H q) st)
        (RP.base.simObserveRead q (effective state.patches H q) ss) i j o).runFrom H
        {state with reads := (q,.requester)::state.reads}).journal, e ∈ log := by
      intro e he
      apply incl e
      simp only [pscheduled,PTrace.runFrom,entries_inl,entries_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
    obtain ⟨ho,hj,hs,hr⟩ := ih _ c _ _ _ _ i j o _ hi (read q _ ss tt h) hin
    exact ⟨ho,by simp only [pscheduled,PTrace.runFrom]; rw [hj],hs,hr⟩
  | call r deliver next ih =>
    intro c st st' ss tt i j o state hi h incl
    have req : Entry.event (.request i r (RP.base.publicOf d.family c r)) ∈ log := by
      apply incl
      simp only [pscheduled,runFrom_bind,entries_append]
      exact List.mem_append_left _ (ManySpend.PrefixRequests.checked_request RP .simulated d i c r st ss H state)
    have hc := checked RP R d i c r st st' ss tt H state h (phase i c r ss tt state hi req h)
    simp only [pscheduled] at incl ⊢
    apply bind_continue R H state log _ _ _ _ hc incl
    intro x st st' ss tt state h incl
    apply mark_continue R H state log _ _ _ incl
    intro incl
    exact ih _ c st st' ss tt (i+1) j o state (by omega) h incl
  | prove x w next ih =>
    intro c st st' ss tt i j o state hi h incl
    simp only [pscheduled] at incl ⊢
    apply bind_continue R H state log _ _ _ _ (external RP R read _ _ H st st' ss tt state h) incl
    intro x st st' ss tt state h incl
    apply mark_continue R H state log _ _ _ incl
    intro incl
    exact ih _ c st st' ss tt i j (o+1) state hi h incl
  | submit code next ih =>
    intro c st st' ss tt i j o state hi h incl
    simp only [pscheduled] at incl ⊢
    apply bind_continue R H state log _ _ _ _ (external RP R read _ _ H st st' ss tt state h) incl
    intro x st st' ss tt state h incl
    apply bind_continue R H state log _ _ _ _ (external RP R read _ _ H st st' ss tt state h) incl
    intro v st st' ss tt state h incl
    apply mark_continue R H state log _ _ _ incl
    intro incl
    exact ih _ c st st' ss tt i (j+1) o state hi h incl
  | advance proposed next ih =>
    intro c st st' ss tt i j o state hi h incl
    simp only [pscheduled] at incl ⊢
    apply mark_continue R H state log _ _ _ incl
    intro incl
    exact ih _ st st' ss tt i j o state hi h incl
end ManySpend.StoreRelation
#print axioms ManySpend.StoreRelation.simulated_suffix
