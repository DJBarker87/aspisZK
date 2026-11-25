import AspisRR317Exhausted
import AspisRR314Replay
import AspisRR315ReplayCount

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round296 AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

/-- Once exhausted, replaying the complete marked prefix emits no further reads. -/
theorem exhausted_replay_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    (originEval H (replayOrigin
      ((originEval H (originSegment sample code nc pc D C j h i)).1.map Prod.snd)
      (originSegment sample code nc pc D C j h (i+m)))).1 = [] := by
  have he := originSegment_exhausted_add sample code nc pc D C j h i H hi m
  have hr := replayOrigin_tagged_prefix H
    (originSegment sample code nc pc D C j h (i+m))
    (originEval H (originSegment sample code nc pc D C j h i)).1 [] (by simpa only [List.append_nil, he])
  exact congrArg Prod.fst hr

#print axioms exhausted_replay_add
end AspisRR.Round317
end
