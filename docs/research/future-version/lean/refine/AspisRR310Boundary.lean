import AspisRR308Entry

/-! The aggregate block equations do not determine a submission boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round310
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- Moving an adversary block across an empty-log submission preserves the total
log and submission records, while changing the selected submission boundary. -/
theorem aggregate_boundary_ambiguous (x : Bytes × State) (inp : Input) (ok : Bool) :
    let before : List KBlk := [.adv [x], .sub [] inp ok []]
    let after : List KBlk := [.sub [] inp ok [], .adv [x]]
    before.flatMap KBlk.log = after.flatMap KBlk.log ∧
    before.filterMap KBlk.subRec = after.filterMap KBlk.subRec ∧
    (before.filter KBlk.isSub).length = (after.filter KBlk.isSub).length ∧
    ([KBlk.adv [x]].flatMap KBlk.log ++ ([] : List (Bytes × State)) ++ []) ≠
      (([] : List KBlk).flatMap KBlk.log ++ ([] : List (Bytes × State)) ++ []) := by
  simp [KBlk.log, KBlk.subRec, KBlk.isSub]

#print axioms aggregate_boundary_ambiguous
end AspisRR.Round310
end
