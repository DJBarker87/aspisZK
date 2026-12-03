import NativeCallReservationProvenance
import ReservationLocalForeign

noncomputable section
set_option autoImplicit false
namespace ManySpend.NativeProvenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P ManySpend.LocalReservation

/-- The actual guarded native call can retain only its incoming store and
keys from this call's selected PC50 coordinates, on every exit. -/
theorem guarded_extension {C D : Type} (s : CallInputs21 C D) (pc : PC50)
    (store : Store) (H : Bytes → State) :
    OwnedExtension (SelectedKeys pc) store
      (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2.store := by
  rw [honestCallGuarded_eval21]
  split
  · apply call_extension
    intro a _ ha
    exact installed_key s pc a ha
  · exact extension_refl _ _

/-- Membership form consumed by campaign reached-store provenance. Digests and
store order are retained by guarded_extension; this projection only classifies
where an entry came from. -/
theorem guarded_entry {C D : Type} (s : CallInputs21 C D) (pc : PC50)
    (store : Store) (H : Bytes → State) (e : State × State)
    (he : e ∈ (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2.store) :
    e ∈ store ∨ SelectedKeys pc e.2 := by
  obtain ⟨extra,eq,owned⟩ := guarded_extension s pc store H
  rw [eq] at he
  rcases List.mem_append.mp he with old | fresh
  · exact Or.inl old
  · exact Or.inr (owned e fresh)

end ManySpend.NativeProvenance
end
#print axioms ManySpend.NativeProvenance.guarded_extension
#print axioms ManySpend.NativeProvenance.guarded_entry
