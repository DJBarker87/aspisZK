import Visits
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section

variable {α β : Type} {x : Program α} {H : Bytes → Block} {ks : List Bytes} {r : Result α}

theorem Visits.read (ev : Visits H x ks r) :
    ∃ n, ∀ m ≥ n, (x.observe.view m).read H = some (ks,r) := by
  induction ev with
  | silent => exact ⟨0,fun _ _ => by rw [Program.observe]; rfl⟩
  | digest => exact ⟨0,fun _ _ => by rw [Program.observe]; rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨n,s⟩ := ih
    obtain ⟨l,t⟩ := jh
    rw [Program.observe]
    exact ⟨max n l,fun m hm =>
      read_seq H _ _ _ _ _ _ (s m (le_of_max_le_left hm)) (t m (le_of_max_le_right hm))⟩
  | abort _ ih =>
    obtain ⟨n,s⟩ := ih
    rw [Program.observe]
    exact ⟨n,fun m hm => read_fail H _ _ _ _ (s m hm)⟩
  | @done _ _ _ _ _ p _ ih =>
    obtain ⟨n,s⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|m) hm
    · omega
    rw [← List.append_nil p]
    simp only [Program.observe,Plan.repeatLoop,views]
    exact read_seq H _ _ _ _ [] _ (s m (by omega)) rfl
  | cont _ _ ih jh =>
    obtain ⟨n,s⟩ := ih
    obtain ⟨l,t⟩ := jh
    rw [Program.observe] at t ⊢
    refine ⟨max n l + 1,?_⟩
    rintro (_|m) hm
    · omega
    simp only [Plan.repeatLoop,views]
    exact read_seq H _ _ _ _ _ _ (s m (by omega)) (t m (by omega))
  | error _ ih =>
    obtain ⟨n,s⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|m) hm
    · omega
    simp only [Program.observe,Plan.repeatLoop,views]
    exact read_fail H _ _ _ _ (s m (by omega))

theorem Visits.calls (ev : Visits H x ks r) : callsOf x.observe H = ks := by
  obtain ⟨n,h⟩ := ev.read
  exact identify_calls _ _ _ _ n h

abbrev Trap := Bytes → Option Error

def marked (H : Bytes → Block) (t : Trap) : Handler := fun p =>
  match t (keyBytes p) with
  | none => .ok (H (keyBytes p))
  | some e => .fail e

def firstFailure (t : Trap) (ks : List Bytes) (r : Result α) : Result α :=
  match ks.findSome? t with
  | none => r
  | some e => .fail e

theorem failure_seq (t : Trap) (p q : List Bytes) (a : α) (f : α → Result β)
    (r : Result β) (step : f a = firstFailure t q r) :
    Aeneas.Std.bind (firstFailure t p (.ok a)) f = firstFailure t (p ++ q) r := by
  unfold firstFailure at *
  rw [List.findSome?_append]
  cases h : p.findSome? t <;> simp only [Option.none_or,Option.some_or,bind_fail,
    bind_ok,step]

theorem Visits.intercept (ev : Visits H x ks r) (t : Trap) :
    x.run (marked H t) = firstFailure t ks r := by
  induction ev with
  | silent => rw [Program.run]; rfl
  | digest p =>
    rw [Program.run]
    simp only [marked,firstFailure,List.findSome?_cons,List.findSome?_nil]
    cases t (keyBytes p) <;> rfl
  | seq _ _ ih jh =>
    rw [Program.run,ih]
    exact failure_seq _ _ _ _ _ _ jh
  | @abort _ _ _ _ p _ _ ih =>
    rw [Program.run,ih]
    unfold firstFailure
    cases p.findSome? t <;> exact bind_fail _ _
  | @done _ _ _ _ _ p _ ih =>
    rw [Program.run,loop,ih]
    unfold firstFailure
    cases p.findSome? t
    · rw [bind_ok]
    · exact bind_fail _ _
  | cont _ _ ih jh =>
    rw [Program.run,loop,ih]
    rw [Program.run] at jh
    exact failure_seq _ _ _ _ _ _ jh
  | @error _ _ _ _ _ p _ ih =>
    rw [Program.run,loop,ih]
    unfold firstFailure
    cases p.findSome? t <;> exact bind_fail _ _

#print axioms Visits.read
#print axioms Visits.calls
#print axioms failure_seq
#print axioms Visits.intercept
end
end V2.Refine
