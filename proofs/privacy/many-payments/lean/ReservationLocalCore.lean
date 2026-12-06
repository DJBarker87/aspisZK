import ReservationOnlyByDuplicate

/-! Local reservation agreement: only keys that this call can test matter.
The old all-key relation and its theorem remain unchanged. -/
noncomputable section
namespace ManySpend.LocalReservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend2.Reservation
set_option autoImplicit false

def SameAt (keys : State → Prop) (s t : Store) : Prop :=
  ∀ n, keys n → (Duplicate n s ↔ Duplicate n t)

theorem sameAt_append (keys : State → Prop) (s t : Store) (h : SameAt keys s t) (d n : State) :
    SameAt keys (s ++ [(d,n)]) (t ++ [(d,n)]) := by
  intro a ha
  rw [duplicate_append,duplicate_append,h a ha]

/-- Foreign reservations may be removed, retaining the selected call's own
store, when no selected coordinate equals a foreign key. -/
theorem sameAt_remove_foreign (keys : State → Prop) (own foreign : Store)
    (apart : ∀ e ∈ foreign, ¬ keys e.2) : SameAt keys (own ++ foreign) own := by
  intro n hn
  simp only [Duplicate,List.mem_append]
  constructor
  · rintro ⟨e,he,eq⟩
    rcases he with he | he
    · exact ⟨e,he,eq⟩
    · exact False.elim (apart e he (eq ▸ hn))
  · rintro ⟨e,he,eq⟩
    exact ⟨e,Or.inl he,eq⟩

end ManySpend.LocalReservation
#print axioms ManySpend.LocalReservation.sameAt_append
#print axioms ManySpend.LocalReservation.sameAt_remove_foreign
