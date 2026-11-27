import AspisPrivacyCertificate63_66l

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Both old endpoints fail the named nonce event. The final65 parameter Dc
itself is arbitrary; nonceDistinct_binding65 is its available intended binding. -/
theorem retryPoint_outside_Dc67 (changed : Bool) :
    ¬NonceDistinct65 (jointCoins62 (retryPoint66 changed)) := by
  intro distinct_added
  apply distinct_added 2 3 (by decide)
  cases changed <;>
    simp [jointCoins62,retryPoint66,retryBase66,retryBaseCoins66]

#print axioms retryPoint_outside_Dc67
end PTOP.AspisPrivacyCertificate62
