import AspisRR314Tags
import AspisRRKSC2OriginCampaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round315
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundKSC1 AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314

theorem askCount_append (xs ys : List Tagged) :
    askCount (xs ++ ys) = askCount xs + askCount ys := by
  induction xs with
  | nil => simp [askCount]
  | cons x xs ih =>
      rcases x with ⟨b, p⟩
      simp only [List.cons_append, askCount, ih, Nat.add_assoc]

theorem replayOrigin_askCount {O : Type} (H : Bytes → State) (p : OriginProgram O)
    (xs ys : List Tagged) (h : xs ++ ys = (originEval H p).1) :
    askCount (originEval H p).1 = askCount xs +
      askCount (originEval H (replayOrigin (xs.map Prod.snd) p)).1 := by
  have hr := replayOrigin_tagged_prefix H p xs ys h
  rw [hr, ← h, askCount_append]

#print axioms askCount_append
#print axioms replayOrigin_askCount
end AspisRR.Round315
end
