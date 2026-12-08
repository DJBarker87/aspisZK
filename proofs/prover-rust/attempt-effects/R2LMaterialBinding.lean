import R2LMaterialActiveMasksLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Exact ordered binding frame. Context encoding runs before the one digest
invocation, and its failure/effects are retained. No oracle law is assumed. -/
theorem private_binding {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (precommit : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    pool_v1_private_attempt_binding_with_digest dg hash precommit context = (do
      let encoded ← aspis_core.state_only_hiding.StateOnlyHidingContext.encode context
      dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
        [POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,
         Aeneas.Std.Array.to_slice precommit,
         Aeneas.Std.Array.to_slice encoded, POOL_V1_PRIVATE_WIRE_DESCRIPTOR]))) := by
  unfold pool_v1_private_attempt_binding_with_digest
  simp only [lift, bind_tc_eq, bind_ok]

#print axioms private_binding
end PTOP.R2L.Material
end
