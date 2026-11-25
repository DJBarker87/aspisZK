import AspisPrivacyCertificate62t1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeCollision30P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate58cP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] gameTree62

/-- Mapping a killed output retains exactly its none atom. -/
theorem kill_map62 {X O P : Type} (bad : X → Prop) (output : X → O) (f : O → P) (x : X) :
    kill30 bad (fun x => f (output x)) x = (kill30 bad output x).map f := by
  unfold kill30
  by_cases hb : bad x <;> simp only [hb,ite_true,ite_false,Option.map_none,Option.map_some]

/-- Pure event extensionality keeps the finite domain symbolic. -/
theorem mass_event_congr62 {X : Type} [Fintype X] (w : X → ℚ) (e f : X → Prop)
    (events_added : ∀ x, e x ↔ f x) : mass w e = mass w f := by
  have equal : e = f := funext (fun x => propext (events_added x))
  rw [equal]

#print axioms kill_map62
#print axioms mass_event_congr62
end PTOP.AspisPrivacyCertificate62
