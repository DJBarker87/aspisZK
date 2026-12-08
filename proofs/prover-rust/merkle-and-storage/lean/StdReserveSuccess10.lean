import StdReserveRow
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding

/-- Standalone allocation-success hypothesis for `try_reserve_exact` of 72 on the
64-element vector of `PoolV1PairCopyRowLinkV1` returning `ok (.Ok (), out)`. -/
def StdVecTryReserveExactRows72Success
    (tryReserve : Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
      Result (core.result.Result Unit alloc.collections.TryReserveError ×
        alloc.vec.Vec PoolV1PairCopyRowLinkV1) := @alloc.vec.Vec.try_reserve_exact _) : Prop :=
  ∀ v : alloc.vec.Vec PoolV1PairCopyRowLinkV1, v.val.length = 64 →
    ∃ out, tryReserve alloc.alloc.Global v 72#usize = ok (.Ok (), out)

theorem stdVecTryReserveExactRows72Success_model :
    StdVecTryReserveExactRows72Success (@vecTryReserveExactModel PoolV1PairCopyRowLinkV1) := by
  intro v _
  exact ⟨v, rfl⟩

/-- The same function model satisfies both rows jointly. -/
theorem stdReserveDrafts_joint_model10 :
    StdVecTryReserveExactContents @vecTryReserveExactModel ∧
    StdVecTryReserveExactRows72Success (@vecTryReserveExactModel PoolV1PairCopyRowLinkV1) :=
  ⟨stdVecTryReserveExactContents_model, stdVecTryReserveExactRows72Success_model⟩

#print axioms stdVecTryReserveExactRows72Success_model
#print axioms stdReserveDrafts_joint_model10
end I2
