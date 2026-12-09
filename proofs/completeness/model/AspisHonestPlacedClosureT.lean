import AspisHonestCopyZero
import AspisHonestPlacedScheduleT
import AspisHonestPlacedRegistryT

/-! W1 for private transfers, step 10: all eight production families and the 136-link copy
balance on one placed trace of a general transfer (`HonestSpend.DataT`). The copy family here is
the chi = 0 instance (`HonestCopyZero`, which holds for any trace); `AspisHonestCopyHelperT`
replaces it by the copy family at the run's own lam and chi. The occupancy family needs the
change sentinel `changeF .. 7 ≠ 0` (the output pair is occupied with expected value 1). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedClosure
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem productionT (g : HonestSpend.DataT) (hc : HonestSpend.changeF g.d g.f g.v 7 ≠ 0) (lam : K) :
    ProductionHolds (HonestSpend.statementT g) lam 0 (traceT g) :=
  ⟨HonestPlacedFamilies.value_holdsT g, HonestPlacedCopies.occupancy_holdsT g hc,
    HonestPlacedFamilies.asset_holdsT g, HonestPlacedSchedule.schedule_holdsT g,
    HonestPlacedFamilies.path_holdsT g, HonestDigestBindings.digest_holdsT g,
    HonestDigestPlacement.poseidon_holdsT g, HonestCopyZero.copy_holds _ _ lam⟩

theorem production_balanceT (g : HonestSpend.DataT) (hc : HonestSpend.changeF g.d g.f g.v 7 ≠ 0)
    (lam : K) :
    ProductionHolds (HonestSpend.statementT g) lam 0 (traceT g) ∧
      CopyLinkBalance (HonestSpend.statementT g) (traceT g) :=
  ⟨productionT g hc lam, HonestPlacedRegistry.balanceT g⟩

#print axioms productionT
#print axioms production_balanceT
end AspisRefine.HonestPlacedClosure
