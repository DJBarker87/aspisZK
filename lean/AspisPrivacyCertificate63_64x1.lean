import AspisPrivacyCertificate63_64x
import AspisPrivacyCertificate63_64u2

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

/-- AddressOnly preserves the full physical read count. The ADDED hypotheses
name AddressOnly, same guard class and complementary-coordinate agreement. -/
theorem addressOnly_length64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual))
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (rest_added : ∀ j, j ∉ actual x u → v j = u j) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.length =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1.length := by
  have path := (address_only_added.1 x u v class_added
    (sameRest63 s0 store actual x u v rest_added)
    (hitCode_noalias63 s0 store publish0 x u)
    (hitCode_noalias63 s0 store publish0 x v)).2.1
  have length := congrArg Prod.fst path
  simpa only [AspisRR.Round150.pathShape,hitCode_run62] using length

/-- Finite witness criterion refuting EVERY covered AddressOnly inventory.
The ADDED witness conditions must be supplied for a concrete actual tape;
this theorem alone asserts no real-call counterexample. Stability is not used. -/
theorem cover_addressOnly_obstruction64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a)
    (changes_added : ∀ j, u j ∈ windows57 s0.publicInput.pubBytes.length j a →
      ∃ z : State,
        classMap62 s0 store x u = classMap62 s0 store x (Function.update u j z) ∧
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.length ≠
          (sim62 s0 store publish0 (sharedHash62 s0 store x) (Function.update u j z)).1.length) :
    ¬∃ actual,
      SelectedCoverRemaining62 s0 store publish0 actual ∧
      AddressOnlyRemaining62 s0 store publish0 (selectedCoins63 actual) (selectedSlots63 actual) := by
  rintro ⟨actual,cover_added,address_only_added⟩
  obtain ⟨j,member,window⟩ := selectedCover_hidden64 s0 store publish0 actual cover_added x u a hidden_added
  obtain ⟨z,same,changed⟩ := changes_added j window
  exact changed (addressOnly_length64 s0 store publish0 actual address_only_added x u
    (Function.update u j z) same (update_rest64 u (actual x u) j z member))

#print axioms addressOnly_length64
#print axioms cover_addressOnly_obstruction64
end PTOP.AspisPrivacyCertificate62
