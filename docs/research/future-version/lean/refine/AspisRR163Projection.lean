import AspisRR158End

set_option autoImplicit false
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance

theorem counter {Tape : Type} (H : Bytes → State) (P : Trace Tape (Outcome × Bool))
    (o : Outcome) (out : (run H P).2.1.1 = o) (cnt : o.hashCalls = 1) :
    (eval H (erase P)).2.1.hashCalls = 1 := by
  have projected := congrArg (fun r : View Bytes State (Outcome × Bool) => r.2.1.hashCalls)
    (run_projection H P)
  exact projected.symm.trans ((congrArg Outcome.hashCalls out).trans cnt)

#print axioms counter
end AspisRR.Round163
