import AspisRR73TranscriptQueries

/-! Exact local binding gap. These diagnostics are not accepted-context
counterexamples and do not refute binding of the verifier's actual transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round75.BindingAudit
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4

/-- The state operand has no syntactic relationship to the owning statement. -/
theorem challenge_input (x y : Public) (s : State) :
    frameAddress x (.challenge s) = frameAddress y (.challenge s) := rfl

theorem advance_input (x y : Public) (s : State) :
    frameAddress x (.advance s) = frameAddress y (.advance s) := rfl

/-- The chronological cut attaches an origin and input, but supplies no
producing transcript. This is an actual local trace, not a game instance. -/
theorem simulator_cut (H : Bytes → State) (x : Public) (s : State) :
    let a := frameAddress x (.challenge s)
    let T : Trace SRun Unit := .ask .simulator a (fun _ => .done ())
    Round72.cuts H T [] [] = [⟨.simulator,a,H a,[],[]⟩] := rfl

#print axioms challenge_input
#print axioms advance_input
#print axioms simulator_cut
end AspisRR.Round75.BindingAudit
end
