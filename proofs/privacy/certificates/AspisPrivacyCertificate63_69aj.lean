import AspisPrivacyCertificate63_69ai
import AspisPrivacyCertificate63_69n

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- Nonpublication leaves every actual non-shared read hidden. The ADDED
nonpublication fact is the native outcome branch, not output equality. -/
theorem nonpublished_read_hidden69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (a : Bytes) (b : State)
    (nonshared_added : a ≠ s0.publicInput.pubBytes)
    (read_added : (a,b) ∈ (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a := by
  refine ⟨nonshared_added,?_,?_⟩
  · simp only [AspisRR.Round139.freshCache,if_neg nonshared_added]
    exact (AspisRR.Round147.cache_domain _ _).mpr ⟨b,read_added⟩
  · rw [native_nonpublished_sim69 s0 store publish0 x u nonpublished_added]
    cases outcome_added : (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome <;>
      simp only [nonpublishedView69,outputReads62,List.not_mem_nil,false_implies,implies_true]

#print axioms nonpublished_read_hidden69
end PTOP.AspisPrivacyCertificate62
