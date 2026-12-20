import PlanLaws

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section
variable {α β : Type} {H : Bytes → Block}

/-- The successful result and chronological keys of a particular computation. -/
def Returns (H : Bytes → Block) (p : Plan α) (a : α) (ks : List Bytes) :=
  p.erase = Result.ok a ∧ callsOf p H = ks

theorem calls_bind (h : SHA H) (p : Plan α) (f : α → Plan β) {a : α} {b : β}
    (e : p.erase = Result.ok a) (d : (f a).erase = Result.ok b) :
    callsOf (p >>= f) H = callsOf p H ++ callsOf (f a) H := by
  obtain ⟨n,u⟩ := stable_calls p H h (by rw [e]; exact ok_not_div)
  obtain ⟨l,v⟩ := stable_calls (f a) H h (by rw [d]; exact ok_not_div)
  rw [e] at u
  rw [d] at v
  apply identify_calls _ _ _ (.ok b) (max n l)
  intro m hm
  exact read_seq H _ _ _ _ _ _ (u m (le_of_max_le_left hm)) (v m (le_of_max_le_right hm))

theorem returns_bind (h : SHA H) {p : Plan α} {f : α → Plan β} {b ks} :
    Returns H (p >>= f) b ks ↔
      ∃ a ts, p.erase = Result.ok a ∧ Returns H (f a) b ts ∧ ks = callsOf p H ++ ts := by
  constructor
  · rintro ⟨run,rfl⟩
    rw [erase_seq] at run
    rcases outcome p.erase with e | ⟨err,e⟩ | ⟨a,e⟩
    · simp [e] at run
    · simp [e] at run
    · rw [e,bind_ok] at run
      exact ⟨a,_,e,⟨run,rfl⟩,calls_bind h p f e run⟩
  · rintro ⟨a,_,e,⟨d,rfl⟩,rfl⟩
    exact ⟨by rw [erase_seq,e,bind_ok]; exact d,calls_bind h p f e d⟩

theorem silent_calls (x : Result α) (H : Bytes → Block) :
    callsOf (monadLift x : Plan α) H = [] := identify_calls _ _ [] x 0 (fun _ _ => rfl)

theorem returns_local (h : SHA H) {x : Result α} {f : α → Plan β} {b ks} :
    Returns H ((monadLift x : Plan α) >>= f) b ks ↔
      ∃ a, x = Result.ok a ∧ Returns H (f a) b ks := by
  rw [returns_bind h]
  simp only [erase_local,silent_calls,List.nil_append]
  constructor
  · rintro ⟨a,_,e,t,rfl⟩
    exact ⟨a,e,t⟩
  · rintro ⟨a,e,t⟩
    exact ⟨a,_,e,t,rfl⟩

theorem returns_pure {x y : α} {ks} :
    Returns H (pure x) y ks ↔ x = y ∧ ks = [] := by
  change Result.ok x = Result.ok y ∧ callsOf (monadLift (Result.ok x) : Plan α) H = ks ↔ _
  rw [silent_calls]
  simp [eq_comm]

theorem returns_ok (x : α) (f : α → Plan β) (b ks) :
    Returns H ((monadLift (Result.ok x) : Plan α) >>= f) b ks ↔ Returns H (f x) b ks := by
  change Returns H ((pure x : Plan α) >>= f) b ks ↔ _
  rw [plan_return]

#print axioms calls_bind
#print axioms returns_bind
#print axioms silent_calls
#print axioms returns_local
#print axioms returns_pure
#print axioms returns_ok
end
end V2.Refine
