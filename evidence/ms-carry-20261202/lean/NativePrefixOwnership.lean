import NativeCallReservationProvenance
import ReservationLocalForeign

noncomputable section
namespace ManySpend.NativeProvenance
open PVSim.Prelude PTOP.AspisPrivacyCertificate50P
open ManySpend.LocalReservation
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false

def EarlierKeys (coins : Nat → PC50) (i : Nat) (key : State) : Prop :=
  ∃ j, j < i ∧ SelectedKeys (coins j) key

theorem extension_mono {keys more : State → Prop} {s t : Store}
    (h : OwnedExtension keys s t) (incl : ∀ n, keys n → more n) : OwnedExtension more s t := by
  obtain ⟨extra,eq,own⟩ := h
  exact ⟨extra,eq,fun e he => incl e.2 (own e he)⟩

/-- Every appended reservation belongs to an earlier actual ordinal. Digests,
order, duplicates and refused-attempt extensions are retained unchanged. -/
theorem earlier_extension_step (coins : Nat → PC50) (i : Nat) (initial st next : Store)
    (old : OwnedExtension (EarlierKeys coins i) initial st)
    (step : OwnedExtension (SelectedKeys (coins i)) st next) :
    OwnedExtension (EarlierKeys coins (i+1)) initial next := by
  apply extension_trans (t := st)
  · exact extension_mono old (by rintro n ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩)
  · exact extension_mono step (by intro n h; exact ⟨i,by omega,h⟩)

end ManySpend.NativeProvenance
end
#print axioms ManySpend.NativeProvenance.earlier_extension_step
