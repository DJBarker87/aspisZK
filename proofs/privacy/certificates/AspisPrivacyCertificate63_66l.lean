import AspisPrivacyCertificate63_66k

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Native witness refuting EVERY common inventory on the unconditioned good
set. The only ADDED hypotheses are input admission and the first fill's OS
availability at attempts zero and one. Both Good endpoints, their equal
class, hidden read, unique cover coordinate and changed discarded answer
are supplied internally. No construction premise or new charged event.

The initial store contains nonce 2. Attempt zero uses nonce 1 and its mask
sampler exhausts. At the unchanged point attempt one reuses nonce 1; at the
changed point it uses the already stored nonce 2. Both stop on reservation,
but the last read is cached only at the unchanged point. -/
theorem common_inventory_impossible66 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    ¬∃ actual ext,
      StableGood65 s0 retryStore66 publish0 (fun _ => True) actual ext ∧
      SelectedCoverGood65 s0 retryStore66 publish0 (fun _ => True) actual ∧
      AddressOnlyGood65 s0 retryStore66 publish0 (fun _ => True)
        (selectedCoins63 actual) (selectedSlots63 actual) := by
  exact common_inventory_obstruction66 s0 retryStore66 publish0 (fun _ => True)
    (fun _ => word36s 7) (retryPoint66 false) (retryPoint66 true) (.inr (1,.nonce))
    (retryFrame66 s0.publicInput s0.variant 5).address 6
    (retryPoint_good66 s0 retryStore66 publish0 (fun _ => word36s 7) false)
    (retryPoint_good66 s0 retryStore66 publish0 (fun _ => word36s 7) true)
    (retry_same_class66 s0 precheck_added available0_added available1_added)
    retryPoint_outside66
    (retry_hidden66 s0 publish0 precheck_added available0_added available1_added)
    (retry_hidden_unique66 s0 (Bool.and_eq_true_iff.mp precheck_added).2)
    (retry_discarded66 s0 publish0 precheck_added available0_added available1_added)
    (retry_answer_changed66 s0 publish0 precheck_added available0_added available1_added)

#print axioms common_inventory_impossible66
end PTOP.AspisPrivacyCertificate62
