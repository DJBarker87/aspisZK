import AspisRR316Exhausted

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round296 AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round316

/-- Exhaustion persists for any number of later segment indices. -/
theorem originSegment_exhausted_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    originEval H (originSegment sample code nc pc D C j h (i+m)) =
      originEval H (originSegment sample code nc pc D C j h i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm : (originEval H (originSegment sample code nc pc D C j h (i+m))).2 = none := by
        rw [ih]; exact hi
      rw [Nat.add_succ]
      exact (originSegment_exhausted sample code nc pc D C j h (i+m) H hm).trans ih

#print axioms originSegment_exhausted_add
end AspisRR.Round317
end
