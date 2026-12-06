import StdReserveRow
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding

/-- Additional DRAFT returningness, restricted to the reached 64-row / 72-extra
reserve shape. The contents-only draft deliberately permits failure. -/
def StdVecReserveRows72Success
    (reserve : Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
      Result (alloc.vec.Vec PoolV1PairCopyRowLinkV1) := @alloc.vec.Vec.reserve _) : Prop :=
  ∀ v : alloc.vec.Vec PoolV1PairCopyRowLinkV1, v.val.length = 64 →
    ∃ out, reserve alloc.alloc.Global v 72#usize = ok out

theorem stdVecReserveRows72Success_model :
    StdVecReserveRows72Success (@vecReserveModel PoolV1PairCopyRowLinkV1) := by
  intro v _
  exact ⟨v,rfl⟩

/-- The same function model satisfies both drafts jointly. -/
theorem stdReserveDrafts_joint_model10 :
    StdVecReserveContents @vecReserveModel ∧
    StdVecReserveRows72Success (@vecReserveModel PoolV1PairCopyRowLinkV1) :=
  ⟨stdVecReserveContents_model,stdVecReserveRows72Success_model⟩

#print axioms stdVecReserveRows72Success_model
#print axioms stdReserveDrafts_joint_model10
end I2
