import AspisPrivacyCertificate63_64t2
import AspisPrivacyCertificate63_64j

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Input-level first-attempt reservation test. This construction predicate is
not a protocol row and does not include a simulator equality. -/
def FirstReservation64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (u : J57 → State) : Prop :=
  ∃ sec : Secrets, getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec ∧
    ∃ old ∈ store, old.2 = sec.nonce

/-- Intermediate refinement: use literal source provenance on the tested
reservation branch and retain the old candidate elsewhere. No global stable
extension or AddressOnly claim is made for this intermediate inventory. -/
def reservationPrunedInventory64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  if FirstReservation64 s0 store u then reservationInventory64 s0 store x u
  else consumedInventory64 s0 store publish0 x u

/-- Global selected cover after replacing this branch's accidental matches
by its single source nonce. ADDED guard/c2width/admission are input validity. -/
theorem selectedCover_reservationPruned64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (precheck_added : publicPrecheck21 s0 = true) :
    SelectedCoverRemaining62 s0 store publish0 (reservationPrunedInventory64 s0 store publish0) := by
  intro x u a hs hc ho
  by_cases branch : FirstReservation64 s0 store u
  · have hb := branch
    obtain ⟨sec,entropy_added,reserved_added⟩ := branch
    have hidden : hiddenRead64 s0.publicInput.pubBytes
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a := by
      refine ⟨hs,hc,?_⟩
      cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
      | none => trivial
      | some o => simp only [hr] at ho ⊢; exact ho
    have selected := cover_reservationInventory64 s0 store publish0 x u sec precheck_added guard_added
      entropy_added reserved_added a hidden
    simpa only [reservationPrunedInventory64,if_pos hb] using selected
  · simpa only [reservationPrunedInventory64,if_neg branch] using
      selectedCover_consumed64 s0 store publish0 guard_added c2width_added x u a hs hc ho

/-- The refined inventory still selects only actually consumed tape cells. -/
theorem reservationPruned_consumed64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Nat)
    (selected_added : i ∈ selectedSlots63 (reservationPrunedInventory64 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u i := by
  by_cases branch : FirstReservation64 s0 store u
  · simp only [selectedSlots63,reservationPrunedInventory64,if_pos branch,reservationInventory64,
      Finset.mem_singleton] at selected_added
    obtain ⟨_,impossible⟩ := selected_added
    cases impossible
  · apply consumedInventory_consumed64 s0 store publish0 x u i
    simpa only [selectedSlots63,reservationPrunedInventory64,if_neg branch] using selected_added

#print axioms selectedCover_reservationPruned64
#print axioms reservationPruned_consumed64
end PTOP.AspisPrivacyCertificate62
