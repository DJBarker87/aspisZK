import AspisRR281Fresh
import AspisRR301Prefix

/-! The selected block's failure predicate in the campaign entry's view. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round306
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.Round228

/-- For the same ordered log and submission, the selected-block event is the
campaign extractor failure and non-reuse on the selected block prefix. -/
theorem selectedFresh_entry (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (coins : HonestIdeal.Coins) :
    Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
      (view (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))).2.2 = true ∧
      RawRecordedPublicSpendExtractorBin.extract
        (view (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))) coins = none ∧
      ¬ Round243.ReusedK (pre ++ [KBlk.sub L inp ok V])
        (pre.filter KBlk.isSub).length := by
  simp only [Round281.selectedFresh, HonestIdeal.KSFailure, AspisRR.extractorView, view, and_assoc]

#print axioms selectedFresh_entry
end AspisRR.Round306
end
