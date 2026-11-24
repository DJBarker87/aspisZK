import AspisRRSalt83Marker
import AspisRRSalt80Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt90
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- The completion-marker clause of the node-address-parameterised consumer at every visit. -/
theorem visit_marker_consumer {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    ∀ done id t height rootEvent root,
      v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root) →
      ∃ b : Round50.TreeBuild height, b.event = rootEvent ∧ b.root = root ∧
        valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧ rootEvent < done := by
  intro done id t height rootEvent root hit
  have mem : SEvent.treeBuilt id t height rootEvent root ∈ v.call.privateRun.events :=
    List.mem_of_getElem? hit
  obtain ⟨b, he, hr, good⟩ := RoundSalt80.visit_marker_rooted D tape C dec K v hv
    id t height rootEvent root mem
  exact ⟨b, he, hr, good, RoundSalt83.visit_marker_ordered D tape C dec K v hv
    done id t height rootEvent root hit⟩

#print axioms visit_marker_consumer
end AspisRR.RoundSalt90
end
