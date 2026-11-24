import AspisRRSalt72Stages
import AspisRRSalt49Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt73
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt64 AspisRR.RoundSalt65
open AspisRR.RoundSalt66 AspisRR.RoundSalt68 AspisRR.RoundSalt70

/-- Every recorded read in the flattened stage lists uses the complete oracle. -/
theorem stages_consistent (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (x : Public) :
    ∀ av ∈ (stageLists D tape h K height k y).flatten.flatMap (eventReads nodeC x),
      av.2 = K av.1 := by
  induction k generalizing y with
  | zero => simp [stageLists]
  | succ k ih =>
    intro av mem
    simp only [stageLists, List.flatten_cons, List.flatMap_append, List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [completed, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        RoundSalt46.eventReads, SEvent.erase, allReads, List.append_nil, List.mem_append, List.not_mem_nil,
        or_false] at mem
      exact stage_reads_nodeC D tape h h.replies.length y
        (eval K (Round87.capture (midC D h.replies.length y))).2.2
        (stageId h.replies.length y) _ K height 0 0 x av mem
    · exact ih _ av mem

/-- At every visit, cached or fallback answers agree with the oracle throughout
    the actual concatenated event run. -/
theorem visit_received {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (j : Nat) (a : Bytes) :
    receivedAt nodeC v.publicInput v.history v.call.privateRun j a (K a) = K a := by
  apply RoundSalt49.received nodeC K v.publicInput v.history v.call.privateRun
  · exact RoundSalt68.visit_agree nodeC D tape C dec K v hv
  · rw [RoundSalt71.visit_events D tape C dec K v hv]
    exact stages_consistent D tape v.history K 18 _ _ v.publicInput

#print axioms stages_consistent
#print axioms visit_received
end AspisRR.RoundSalt73
end
