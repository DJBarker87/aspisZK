import AspisRRSalt81Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt82
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Visits of the offset-aware campaign with the separated node address. -/
def visits {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) : List (Invocation SRun) :=
  (run K (genI nodeC D tape C dec)).2.2.2

/-- The completed stages associated with an invocation. -/
def visitStages (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) : List (List SEvent) :=
  stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩

theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ visits D tape C dec K) :
    v.call.privateRun.events = appendShifted [] (visitStages D tape K v) := by
  exact RoundSalt74.visit_events D tape C dec K v hv

theorem stage_ordered_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ visits D tape C dec K) (stage : List SEvent)
    (mem : stage ∈ visitStages D tape K v) :
    ∃ (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18) (done : Nat),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t 18 b.event root) := by
  exact RoundSalt81.visit_stage_ordered_marker D tape C dec K v hv stage mem

#print axioms visit_events
#print axioms stage_ordered_marker
end AspisRR.RoundSalt82
end
