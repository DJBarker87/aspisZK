import CompilerRowMapRow35a
import I3MapOwnerBatch
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The six ADOPTED argument-determined Array::map rows (owner decisions of 19 November 2026, item 16 and the
std-rows batch): extension limbs, add-sum, the internal maps, prepare-three, the value-selector map and the digest
U32-to-M31 identity.  This conjunction REPLACES the generic row `StdArrayMapPointwise19` (not adopted) in the
re-threaded I3 chain.  Each field is a named adopted row; nothing else is bundled. -/
structure MapRows35 : Prop where
  extensionLimbs : StdArrayMapExtensionLimbs19
  addSum : StdArrayMapAddSum19
  internal : StdArrayMapInternal19
  prepareThree : StdArrayMapPrepareThree19
  valueSelectors : StdArrayMapValueSelectors19
  identity : I2.StdArrayMapIdentityM31

/-- Consistency: the bundle is implied by the generic row, so any model satisfying the old premise satisfies the new one. -/
theorem MapRows35.of_generic (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) : MapRows35 :=
  let h := map_pointwise_owner_batch platform row
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

/-- The empty-root site needs only the digest identity row (R2). -/
theorem MapRows35.empty_root (rows : MapRows35) : StdArrayMapEmptyRoot34 :=
  empty_root_row_of_identity35 rows.identity

#print axioms MapRows35.of_generic
#print axioms MapRows35.empty_root
end I3
