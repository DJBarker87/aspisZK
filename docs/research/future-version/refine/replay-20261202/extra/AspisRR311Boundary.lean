import AspisRR308Entry

/-! The counted boundary of a block list, independent of its execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round311
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- The log through the indexed submission, with its record. -/
def blockBoundary : List KBlk → Nat → Option (List (Bytes × State) × (Input × Bool))
  | [], _ => none
  | b :: bs, i =>
    match b with
    | .adv L => (blockBoundary bs i).map (fun r => (L ++ r.1, r.2))
    | .call S L _ => (blockBoundary bs i).map (fun r => ((S ++ L) ++ r.1, r.2))
    | .sub L inp ok V =>
      match i with
      | 0 => some (L ++ V, (inp, ok))
      | i+1 => (blockBoundary bs i).map (fun r => ((L ++ V) ++ r.1, r.2))

/-- Counting earlier submission blocks selects exactly the displayed boundary. -/
theorem blockBoundary_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    blockBoundary (pre ++ KBlk.sub L inp ok V :: post) (pre.filter KBlk.isSub).length =
      some (pre.flatMap KBlk.log ++ L ++ V, (inp, ok)) := by
  induction pre with
  | nil => simp [blockBoundary]
  | cons b pre ih =>
    cases b <;> simp [blockBoundary, KBlk.log, ih, List.append_assoc]

#print axioms blockBoundary_selected
end AspisRR.Round311
end
