import R2LRepairJoinInput
import R2LGlueStage5Entry
import R2LGlueQuickTarget
import R2LS57CleanFinal
import R2LRepairStage8Opening
import R2LRepairMaskFrames

/-!
# Named library-contract bundle for the join (`R2LRepairJoinRows`)

`JoinRows` is only a package of the NAMED library/platform/allocation rows already used (as
separate hypotheses) by the compiled predecessors `stage5_entry_relation_of_payment`,
`attempt_outcome_target_r8_generic`, `stages5to7_to_stage8_values_clean`,
`prove_from_semantics_eq_closedOpening6_sameRun` and `maskFramePartial_of_witness`.
No field mentions the attempt, the model, or any result of this job.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Model

structure JoinRows where
  platform : I1.PlatformWord64
  -- Rust std rows (`I1`/`I2`/`I3`)
  mapRow : I3.StdArrayMapPointwise19
  contents_exact : PTOP.R2L.StdTryReserveExactContents
  reserve72 : I2.StdVecTryReserveExactRows72Success
  hco : I3.StdU16CountOnesAdopted16Nov
  htz : I3.StdU16TrailingZerosAdopted16Nov
  hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver
  hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver
  -- named monomorphic std contracts
  sortTotal : GlueSortUnstableU16Total
  sortAdopted : I3.StdSortUnstableU16Adopted16Nov
  dedupTotal : GlueVecDedupU16Total
  dedupAdopted : I3.StdVecDedupU16Adopted16Nov
  intoIter : StdVecIntoIterU16
  mt1 : StdMemTakeVecM31Total
  mt2 : StdMemTakeArrVecM31Total
  mt3 : StdMemTakeVecQM31Total
  zRow : ZeroizingArray32Row
  hrev : StdU32ReverseBitsRow
  htry_arr : StdTryFromSliceArrayRow
  hmap : Pin3Con.StdArrayMapTotal
  hclone : Pin3Con.StdRangeCloneUsizeTotal
  hopt64 : StdOptionEqU64
  hunwrap : StdResultUnwrapOrElseCircle
  guard2 : GuardLibraryRows2
  -- Stage 8 rows
  hmapQ : ArrayMapQueryWords8
  hRevSpec : PTOP.QuickPin3.StdU32ReverseBits
  hRevTotal : ReverseBitsTotal
  hres : StdTryReserveExactContents
  -- finite allocation facts
  hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements
  halloc : Stage4AllocSuccess
  havail8 : NativeAllocationSuccess Stage8AllocationRequirements
  hactive_masks : ActiveRowMasksReturned

/-- The permutation / membership contracts are derived from the adopted std rows. -/
theorem JoinRows.sortPerm (L : JoinRows) : GlueSortUnstableU16Perm := sortPerm_of_adopted L.sortAdopted
theorem JoinRows.dedupMem (L : JoinRows) : GlueVecDedupU16Mem := dedupMem_of_adopted L.dedupAdopted

end PTOP.R2L.Repair
end
