import AspisHonestCopyZero
import AspisHonestPlacedSchedule
import AspisHonestPlacedSerialization

/-! All production families, direct registry balance, and zero helper sums
on one trace. chi zero is a selected transcript value, not an assumed check. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedClosure
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem high_zero (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hc : 16 ≤ c.val) :
    trace d c b = 0 := by
  simp [HonestDigestPlacement.trace, HonestBlockPlacement.trace, HonestBlockPlacement.seed,
    HonestPoseidonTrace.fill, HonestLinkedTrace.trace, HonestMembershipTrace.trace,
    HonestNodeTrace.trace, HonestNodeTrace.seed, HonestScheduleTrace.trace,
    HonestScheduleTrace.seed, HonestPathTrace.fill, HonestValueTrace.putValues,
    HonestAssetTrace.seed, show ¬ c.val < 16 by omega, show ¬ c.val < 11 by omega,
    show c.val ≠ 0 by omega, show c.val ≠ 1 by omega, show ¬ c.val ≤ 8 by omega]

theorem production (d : HonestSpend.Data) (lam : K) :
    ProductionHolds (HonestSpend.statement d) lam 0 (trace d) :=
  ⟨HonestPlacedFamilies.value_holds d, HonestPlacedCopies.occupancy_holds d,
    HonestPlacedFamilies.asset_holds d, HonestPlacedSchedule.schedule_holds d,
    HonestPlacedFamilies.path_holds d, HonestDigestBindings.digest_holds d,
    HonestDigestPlacement.poseidon_holds d, HonestCopyZero.copy_holds _ _ lam⟩

theorem production_balance (d : HonestSpend.Data) (lam : K) :
    ProductionHolds (HonestSpend.statement d) lam 0 (trace d) ∧
      CopyLinkBalance (HonestSpend.statement d) (trace d) :=
  ⟨production d lam, HonestPlacedRegistry.balance d⟩

theorem helper_sums (d : HonestSpend.Data) :
    (∑ b : Fin 1024, trace d 26 b) = 0 ∧
      (∑ b ∈ copyInactiveRows, trace d 26 b) = 0 := by
  simp only [high_zero d 26 _ (by decide), Finset.sum_const_zero, and_self]

theorem boolean_helper_sums (d : HonestSpend.Data) :
    Sumcheck.bsumB 10 (fun b => trace d 26 (rowOf b)) = 0 ∧
      Sumcheck.bsumB 10 (fun b =>
        (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
          trace d 26 (rowOf b)) = 0 := by
  rw [lane_h1_sum, lane_inactive_sum]
  exact helper_sums d

#print axioms high_zero
#print axioms production
#print axioms production_balance
#print axioms helper_sums
#print axioms boolean_helper_sums
end AspisRefine.HonestPlacedClosure
