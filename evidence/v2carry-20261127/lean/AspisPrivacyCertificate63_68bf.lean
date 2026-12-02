import AspisPrivacyCertificate63_68be
import AspisPrivacyCertificate63_68au

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] sim62

/-- Native late reads of the publication fixture have exactly the scanner's
wide-word values. The Good event, nonce distinction and C2-width premises
are discharged internally; only the local indexed-read antecedents remain. -/
theorem publication_late_value68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (i : Nat) (range_added : i < 28423216) (late_added : 2200000 ≤ i)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 (publicationFixture68 s0 enabled) [] (fun _ => zero)
      (switchedPoint68 changed))[i]? = some a)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (nonbinding_added : (callSite36s a.1.1).2 ≠ .poolBinding) :
    a.2 = wideIndex68 i := by
  let t := publicationFixture68 s0 enabled
  have good_added := switchedPoint_good68 t [] (fun _ => ()) (fun _ => zero) changed
  have value_added := native_nonbinding_value68 t [] (fun _ => ()) (fun _ => zero)
    (switchedPoint68 changed) guard_added (publicationFixture_precheck68 s0 enabled guard_added)
    (publicationFixture_width68 s0 enabled) good_added i range_added a read_added nonshared_added nonbinding_added
  change a.2 = switchedTape68 ⟨i,range_added⟩ at value_added
  simpa only [switchedTape68,if_neg (by omega : ¬i < 2200000)] using value_added

#print axioms publication_late_value68
end PTOP.AspisPrivacyCertificate62
