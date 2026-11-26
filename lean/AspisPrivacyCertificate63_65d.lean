import AspisPrivacyCertificate63_64j
import AspisPrivacyCertificate63_65a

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

/-- Restriction of an existing cover; ADDED cover_added is local, and is
supplied concretely by selectedCover_consumed64 in the next theorem. -/
theorem selectedCover_toGood65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (cover_added : SelectedCoverRemaining62 s0 store publish0 actual) :
    SelectedCoverGood65 s0 store publish0 Dc actual := by
  intro x u _ i hs hc ho
  apply cover_added x u i hs hc
  cases out : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 <;>
    simpa only [out] using ho

/-- Step 3 at the actual-consumption-filtered candidate. ADDED guard_added
and c2width_added retain exactly the original input-validity conditions. -/
theorem selectedCoverGood_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc (consumedInventory64 s0 store publish0) :=
  selectedCover_toGood65 s0 store publish0 Dc _
    (selectedCover_consumed64 s0 store publish0 guard_added c2width_added)

/-- The collision witness is outside every choice of G, by the exact
charged-event lemma, regardless of its additional nonce degeneracy. -/
theorem collisionTape_outside_G65 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    ¬Good65 s0 [] publish0 Dc (fun _ => PTOP.ComposeSeparation36sP.word36s 7) collisionTape64 := by
  exact fun h => h.1 (collisionTape_charged65 s0 publish0 precheck_added available0_added available1_added)

#print axioms selectedCover_toGood65
#print axioms selectedCoverGood_consumed65
#print axioms collisionTape_outside_G65
end PTOP.AspisPrivacyCertificate62
