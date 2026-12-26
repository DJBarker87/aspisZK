import Guard12
import Decision11
noncomputable section
namespace V2.Coupling.R3
open Sound Sound.RO ZK3 ZK3.Honest ZK3.Concrete
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 310000
attribute [local irreducible] Trial.pointsOf Concrete.full Concrete.blocks freeMap
variable (e : Fin orderF ≃ F) (z : Trial.Pool)
local notation "node" => Trial.Domain.node

theorem exactColumns :
    StrictRank.rank12 e node z ↔ Lower7.passes (Trial.pointsOf e node (Trial.remaining z)) := by
  let p := Trial.pointsOf e node (Trial.remaining z)
  change (Lower7.strict p ∨ Lower7.passes p) ↔ Lower7.passes p
  rw [Lower7.exactTest]
  exact or_iff_right_of_imp And.left

theorem exactGuard : StrictRank.check12 e node z = Balanced.test e z := by
  unfold StrictRank.check12 Balanced.test
  rw [propext (exactColumns e z)]
  rfl

#print axioms exactColumns
#print axioms exactGuard
end V2.Coupling.R3
