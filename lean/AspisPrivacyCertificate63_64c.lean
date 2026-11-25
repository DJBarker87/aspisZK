import AspisPrivacyCertificate63s
import AspisPrivacyCertificate63t2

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

/-- Isolated output obligation, with both no-alias inputs supplied by code.
ADDED local hypotheses name AddressOnly, the class equality and equal rest. -/
theorem addressOnly_output64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual))
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (rest_added : ∀ j, j ∉ actual x u → v j = u j) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 := by
  exact (address_only_added.1 x u v class_added
    (sameRest63 s0 store actual x u v rest_added)
    (hitCode_noalias63 s0 store publish0 x u)
    (hitCode_noalias63 s0 store publish0 x v)).1

/-- Pure one-coordinate rest lemma. ADDED member_added is inventory membership. -/
theorem update_rest64 {J A : Type} [DecidableEq J]
    (u : J → A) (s : Finset J) (j : J) (a : A) (member_added : j ∈ s) :
    ∀ k, k ∉ s → Function.update u j a k = u k := by
  intro k hk
  have ne : k ≠ j := by
    intro h
    subst k
    exact hk member_added
  exact Function.update_of_ne ne a u

/-- A selected coordinate cannot alter output while remaining in the class. -/
theorem addressOnly_update_output64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual))
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : J57) (a : State)
    (member_added : j ∈ actual x u)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x (Function.update u j a)) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) (Function.update u j a)).2 :=
  addressOnly_output64 s0 store publish0 actual address_only_added x u _ class_added
    (update_rest64 u (actual x u) j a member_added)

/-- Necessary same-class stability. A concrete counterexample to this equation
would refute the candidate's stable extension. All local premises are ADDED. -/
theorem stable_update64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (stable_added : StableRemaining62 s0 store actual ext)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : J57) (a : State)
    (member_added : j ∈ actual x u)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x (Function.update u j a)) :
    actual x (Function.update u j a) = actual x u := by
  rw [← stable_added.2 x (Function.update u j a), ← class_added,
    stable_added.1 x (classMap62 s0 store x u) u j (by simpa only [stable_added.2] using member_added) a,
    stable_added.2]

#print axioms addressOnly_output64
#print axioms update_rest64
#print axioms addressOnly_update_output64
#print axioms stable_update64
end PTOP.AspisPrivacyCertificate62
