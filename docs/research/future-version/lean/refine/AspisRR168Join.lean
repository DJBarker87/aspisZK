import AspisRR168Views

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4

/-- Assemble the unchanged reused-accept event from the (actual seedTape) outcome. -/
theorem reuse_join (P : Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (coins : HonestIdeal.Coins) (f : Input) (c : JointCall SRun) (v : State)
    (gate : v = 0) (out : (run H P).2.1.1 = outcome f c v)
    (ok : (run H P).2.1.2 = true) (new : f.statement ≠ Round155.fixedPublic)
    (p : OraclePortCompactDraft.Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (root : OraclePortBatchDraft.committedRoot p 1 ∈
      Round37.produced P Round47.drawn (eval H (erase P))) :
    Round154.reused P coins (run H P) := by
  rw [← run_projection] at root
  unfold Round154.reused
  refine ⟨ok,?_,p,?_,1,by omega,root⟩
  · change (run H P).2.1.1.forgery.statement ∉ (run H P).2.1.1.queried
    rw [out]
    simp only [outcome,gate,ite_true,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨new,new⟩
  · change AspisOneTx.parseSummed (run H P).2.1.1.forgery.stored = some p
    rw [out]
    simpa only [outcome,gate,ite_true] using parsed

#print axioms reuse_join
end AspisRR.Round168.Fixed
end
