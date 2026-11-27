import AspisPrivacyCertificate62u2
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The coin coordinates selected by a joint-coordinate inventory. -/
def selectedCoins63 {X : Type} (actual : X → (J57 → State) → Finset J57)
    (x : X) (u : J57 → State) : Set CoinCoord50 := {cn | Sum.inr cn ∈ actual x u}

/-- The bounded tape positions selected by that same inventory. -/
def selectedSlots63 {X : Type} (actual : X → (J57 → State) → Finset J57)
    (x : X) (u : J57 → State) : Set Nat :=
  {j | ∃ hj : j < 28427056, Sum.inl ⟨j,hj⟩ ∈ actual x u}

/-- Equal rest in the joint vector supplies exactly Round141's equal rest.
No stability, coverage, or output-blindness premise is added here. -/
theorem sameRest63 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) :
    SameRestRemaining62 s0 store actual (selectedCoins63 actual) (selectedSlots63 actual) := by
  intro x u v rest
  constructor
  · intro cn hn
    exact (rest (.inr cn) hn).symm
  · intro j hn
    by_cases hj : j < 28427056
    · have hidden : Sum.inl (⟨j,hj⟩ : Fin 28427056) ∉ actual x u := by
        intro hm
        exact hn ⟨hj,hm⟩
      simpa only [tapeOf58,dif_pos hj] using (rest (.inl ⟨j,hj⟩) hidden).symm
    · simp only [tapeOf58,dif_neg hj]

#print axioms sameRest63
end PTOP.AspisPrivacyCertificate62
