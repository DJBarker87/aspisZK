import AspisRR315BoundaryCount
import AspisRR314Budget

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round316
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

theorem askCount_honest (xs : List (Bytes × State)) :
    askCount (xs.map (fun x => (false,x))) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [askCount, ih]

theorem originSegment_first_ask_le {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegment sample code nc pc D C j h 0)).1 ≤
      askReads sample code nc pc D H C j h := by
  induction C generalizing j h with
  | stop => simp [originSegment, originEval, askCount, askReads]
  | ask a f ih =>
      simp only [originSegment, originEval, askCount, askReads]
      simpa using Nat.succ_le_succ (ih (H a) _ _)
  | call f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval,
        askCount_append, askCount_honest, zero_add, askReads]
      exact ih _ _ _
  | submit P f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval,
        originEval, List.append_nil, askCount_verifier, askReads]
      exact Nat.le_add_right _ _

#print axioms askCount_honest
#print axioms originSegment_first_ask_le
end AspisRR.Round316
end
