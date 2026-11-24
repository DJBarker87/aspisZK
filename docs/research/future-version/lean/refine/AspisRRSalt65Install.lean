import AspisRRSalt65Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt65
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61

theorem plain_campaign (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (k : Nat) (y : Yc) :
    plain node D tape x h 18 k y = RoundSalt61.chain node D tape x h k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => simp only [plain, RoundSalt61.chain, ih]

def installedCall (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (height k : Nat) (y : Yc) : Program Bytes State (JointCall SRun) :=
  bind (instrumented node D tape x h height k y []) fun out =>
    .done { out.1 with privateRun := { out.1.privateRun with events := out.2 } }

/-- Installing buffered events preserves all public call fields and oracle reads. -/
theorem installedCall_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.toCallRecord = b.2.toCallRecord := by
  have hr := instrumented_replay node D tape x h K height k y []
  dsimp only at hr ⊢
  simp only [installedCall, eval_bind, eval, List.append_nil]
  exact ⟨hr.1, congrArg JointCall.toCallRecord hr.2⟩

#print axioms plain_campaign
#print axioms installedCall_replay
end AspisRR.RoundSalt65
end
