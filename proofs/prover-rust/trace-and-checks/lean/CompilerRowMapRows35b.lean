import CompilerRowMapRow35a
import I3MapOwnerBatch
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The six shared argument-determined Array::map rows for the re-threaded I3 chain. -/
structure MapRows35 : Prop where
  extensionLimbs : StdArrayMapExtensionLimbs19
  addSum : StdArrayMapAddSum19
  internal : StdArrayMapInternal19
  prepareThree : StdArrayMapPrepareThree19
  valueSelectors : StdArrayMapValueSelectors19
  emptyRoot : StdArrayMapEmptyRoot34

/-- Consistency: the bundle is implied by the generic row. -/
theorem MapRows35.of_generic (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) : MapRows35 :=
  let h := map_pointwise_owner_batch platform row
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,empty_root_row_of_generic34 row⟩

/-- The empty-root site uses `emptyRoot` directly. -/
theorem MapRows35.empty_root (rows : MapRows35) : StdArrayMapEmptyRoot34 :=
  rows.emptyRoot

#print axioms MapRows35.of_generic
#print axioms MapRows35.empty_root
end I3
