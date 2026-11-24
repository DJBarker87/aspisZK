import AspisRRSalt83Index
import AspisRRSalt86Coverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.RoundSalt85

/-- A shifted commit retains its original leaf and all its other fields. -/
theorem unshift_commit (stage : List SEvent) (off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ stage.map (shiftEvent off)) :
    SEvent.commit t l v p c o ∈ stage := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hit
  cases e <;> simp_all [shiftEvent]

/-- Any commit at an actual visit index identifies its stage occurrence. -/
theorem visit_commit_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (idx : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt idx = some (.commit t l value p c o)) :
    ∃ i, i < 3 * nAttempts D tape v.history ∧
      l.instanceId = stageId v.history.replies.length
        (stageState D tape v.history K 18 i ⟨0,0,0,[]⟩) ∧
      SEvent.commit t l value p c o ∈
        stageEntry D tape v.history K 18 (stageState D tape v.history K 18 i ⟨0,0,0,[]⟩) := by
  have indexed : (appendShifted [] (RoundSalt82.visitStages D tape K v))[idx]? =
      some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]
    exact hit
  obtain ⟨stage, mem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) idx _ (by simp) indexed
  have commitMem : SEvent.commit t l value p c o ∈ stage :=
    unshift_commit stage before.length t l value p c o (List.mem_of_getElem? localhit)
  obtain ⟨i, bound, eq⟩ := RoundSalt86.stage_member_index D tape v.history K 18
    (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ stage mem
  rw [eq] at commitMem
  exact ⟨i, bound, RoundSalt86.stageEntry_commit_id D tape v.history K 18 _ t l value p c o commitMem, commitMem⟩

#print axioms unshift_commit
#print axioms visit_commit_stage
end AspisRR.RoundSalt87
end
