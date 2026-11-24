import AspisRR272Cut

/-! The cut ends at an explicitly identified final submission block. -/
set_option autoImplicit false
namespace AspisRR.Round303
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.Round228 AspisRR.Round272

theorem cut_at_last_submission (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (h : post.filter KBlk.isSub = []) :
    cut (pre ++ KBlk.sub L inp ok V :: post) = pre ++ [KBlk.sub L inp ok V] := by
  induction pre with
  | nil => simp [cut, h]
  | cons b pre ih =>
    have hn : ((pre ++ KBlk.sub L inp ok V :: post).filter KBlk.isSub).isEmpty = false := by
      simp [List.filter_append]
    simp only [List.cons_append, cut, hn, Bool.false_eq_true, ite_false, ih]

#print axioms cut_at_last_submission
end AspisRR.Round303
