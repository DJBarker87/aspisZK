import AspisRR314Next

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round316
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round296 AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314

theorem originSegment_exhausted {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none) :
    originEval H (originSegment sample code nc pc D C j h (i+1)) =
      originEval H (originSegment sample code nc pc D C j h i) := by
  induction C generalizing j h i with
  | stop => rfl
  | ask a f ih =>
      simp only [originSegment, originEval] at hi ⊢
      rw [ih (H a) _ _ _ hi]
  | call f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval] at hi ⊢
      rw [ih _ _ _ _ hi]
  | submit P f ih =>
      cases i with
      | zero => simp [originSegment, originEval_bind, originEval_mark, track_eval, originEval] at hi
      | succ i =>
          simp only [originSegment, originEval_bind, originEval_mark, track_eval] at hi ⊢
          rw [ih _ _ _ _ hi]

#print axioms originSegment_exhausted
end AspisRR.Round316
end
