import AspisPrivacyCertificate63_65x
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeCollision30P PTOP.ComposeMemo29P
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Actual producer eligibility is exactly a classified first touch, with
its original tape value. No Good or cross-run hypothesis is needed. -/
theorem source_producer_classifier69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (w : State) (i : Fin 28423216) :
    SourceProducerValue65 s store cut u sigma w i ↔
      u i = w ∧ ∃ k, wholeClassifier35 s.publicInput.pubBytes.length Subtype.val
        (sourceShared35 s store)
        (observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
          id cut 28423216 (honestCallGuarded21 s store)) sigma u i = some k := by
  constructor
  · rintro ⟨a,k,touch_added,kind_added,value_added⟩
    exact ⟨value_added,k,kind_added⟩
  · rintro ⟨value_added,k,kind_added⟩
    unfold wholeClassifier35 at kind_added
    cases touch_added : firstTouches30 (sourceShared35 s store)
        (observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
          id cut 28423216 (honestCallGuarded21 s store))
        (fun _ => none) u sigma i with
    | none => rw [touch_added,Option.bind_none] at kind_added; cases kind_added
    | some a => exact ⟨a,k,touch_added,kind_added,value_added⟩
#print axioms source_producer_classifier69
end PTOP.AspisPrivacyCertificate62
