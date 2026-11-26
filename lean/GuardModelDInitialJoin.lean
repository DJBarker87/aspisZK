import GuardModelDSourceCore
import GuardModelPackProjection

/-! Isolated G2 residual: zero coordinate of the actual packed D producer.
The producer's row14 identity is already accepted gm182. -/
noncomputable section
namespace PTOP.GuardModel

 theorem source_d_initial_join {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    sourceUnitSemantic (installSourceLayout c) 28 row 0=
      semantics (installSourceLayout c) 28 row.val 0 := by
  unfold sourceUnitSemantic
  rw [pack_initial]
  dsimp only [Prod.fst]
  exact source_layout_d_initial c row

#print axioms source_d_initial_join
end PTOP.GuardModel
