import AspisHonestCopyZero
import AspisHonestPlacedScheduleG
import AspisHonestPlacedRegistryG

/-! W1 step 10: all eight production families and the 136-link copy balance on one placed trace of
a general withdrawal (`HonestSpend.DataG`). The copy family here is the chi = 0 instance
(`HonestCopyZero`, which holds for any trace); `AspisHonestCopyHelperG` replaces it by the copy
family at the run's own lam and chi and uses only the seven other families and the balance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedClosure
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem productionG (g : HonestSpend.DataG) (lam : K) :
    ProductionHolds (HonestSpend.statementG g) lam 0 (traceG g) :=
  ⟨HonestPlacedFamilies.value_holdsG g, HonestPlacedCopies.occupancy_holdsG g,
    HonestPlacedFamilies.asset_holdsG g, HonestPlacedSchedule.schedule_holdsG g,
    HonestPlacedFamilies.path_holdsG g, HonestDigestBindings.digest_holdsG g,
    HonestDigestPlacement.poseidon_holdsG g, HonestCopyZero.copy_holds _ _ lam⟩

theorem production_balanceG (g : HonestSpend.DataG) (lam : K) :
    ProductionHolds (HonestSpend.statementG g) lam 0 (traceG g) ∧
      CopyLinkBalance (HonestSpend.statementG g) (traceG g) :=
  ⟨productionG g lam, HonestPlacedRegistry.balanceG g⟩

#print axioms productionG
#print axioms production_balanceG
end AspisRefine.HonestPlacedClosure
