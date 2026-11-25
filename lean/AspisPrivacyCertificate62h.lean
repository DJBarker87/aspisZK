import AspisPrivacyCertificate62g
import AspisPrivacyCertificate62h0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate58cP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate50P PTOP.ComposeFactor38P PTOP.ComposeTerminal31P
open PTOP.ComposeReplayX PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local irreducible] PTOP.ComposeFactor33P.role_split33 PTOP.ComposeFactor33P.guarded33

section Model
variable {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
  (publish0 : Publication → Pi)

/-- The extended model on exactly the existing common dependent-sum carrier.
The X output is attached inside each attempt, with the same shared answer. -/
def gm62 (pc : (↥(AD57 s0 store) → State) × PC50) (y : Y58 s0 store) :
    Observation31 (Pi × List (Bytes × State)) :=
  let s := withCoins50 s0 y.1
  let sigma : ↥(sourceShared35 s store) → State := fun _ => pc.1 (anchor57 s0 store)
  modelOutput31 (call31 (attemptFX s store sigma publish0 (dig38 s store sigma) ())
    retry31 CallLawPivot.K 0 y.2)

/-- Exact fibre identification for the extended model's killed observation
mass, the left-hand quantity in compose_finalW. No added premise. -/
theorem extended_model_mass62 (pc : (↥(AD57 s0 store) → State) × PC50)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop) :
    mass (v58 s0 store pc) (fun y => observe (gm62 s0 store publish0 pc y) ∧ ¬badI58 s0 store pc y) =
      let s := withCoins50 s0 pc.2
      let sigma : ↥(sourceShared35 s store) → State := fun _ => pc.1 (anchor57 s0 store)
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (call31
          (attemptFX s store sigma publish0 (dig38 s store sigma) ()) retry31 8 0 t)) ∧
          ¬BadT38 s store sigma t) := by
  rw [mass_v58,mass_uniform_average]
  rfl

/-- Exact fibre identification of the unchanged ideal bad-event charge. -/
theorem extended_bad_mass62 (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (v58 s0 store pc) (badI58 s0 store pc) =
      let s := withCoins50 s0 pc.2
      let sigma : ↥(sourceShared35 s store) → State := fun _ => pc.1 (anchor57 s0 store)
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) := by
  rw [mass_v58]
  exact average_indicator_eq_mass62 (BadT38 (withCoins50 s0 pc.2) store
    (fun _ => pc.1 (anchor57 s0 store)))
end Model

#print axioms extended_model_mass62
#print axioms extended_bad_mass62
end PTOP.AspisPrivacyCertificate62
