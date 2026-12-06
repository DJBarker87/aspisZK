import ReservationLocalCore

noncomputable section
namespace ManySpend.LocalReservation
open AspisV8R19.SourceDuplexStep PVSim.Prelude ManySpend2.Reservation
set_option autoImplicit false

theorem sameAt_mono {small big : State → Prop} {s t : Store}
    (same : SameAt big s t) (subset : ∀ n, small n → big n) : SameAt small s t :=
  fun n hn => same n (subset n hn)

/-- Append the same arbitrary reservation suffix without changing duplicate
agreement. No uniqueness, freshness, length or digest premise is necessary. -/
theorem sameAt_append_common (keys : State → Prop) (s t extra : Store)
    (same : SameAt keys s t) : SameAt keys (s ++ extra) (t ++ extra) := by
  intro n hn
  have hs : Duplicate n (s ++ extra) ↔ Duplicate n s ∨ Duplicate n extra := by
    simp only [Duplicate,List.mem_append,exists_or,or_and_right]
  have ht : Duplicate n (t ++ extra) ↔ Duplicate n t ∨ Duplicate n extra := by
    simp only [Duplicate,List.mem_append,exists_or,or_and_right]
  rw [hs,ht,same n hn]

end ManySpend.LocalReservation
end
#print axioms ManySpend.LocalReservation.sameAt_append_common
