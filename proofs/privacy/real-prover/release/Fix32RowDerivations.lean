import I3ArrayMapLawS7
import R2LGuards2Transcript
import R2LFacts2Queries
import Pin3ConFieldTotal
import R2LInhab2Std
import I3StdMapPointwise

/-!
# Fix32RowDerivations

All array-map and `Option::branch` rows previously derived here (`StdArrayMapTotal`,
`StdArrayMapPointwise19`, `StdArrayMapPure`, `ArrayMapQueryWords8`,
`OptionTryBranchSome`) are eliminated in the next pin because `core::array::Array::map`
and `Option::branch` are no longer emitted.
-/

set_option autoImplicit false

noncomputable section
namespace PTOP.R2L.Fix32

end PTOP.R2L.Fix32
end
