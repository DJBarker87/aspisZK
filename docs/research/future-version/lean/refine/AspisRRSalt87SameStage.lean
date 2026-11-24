import AspisRRSalt87Visit
import AspisRRSalt83Marker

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

theorem unshift_marker (stage : List SEvent) (off : Nat)
    (id : CommitmentId) (t : Tree) (n rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t n rootEvent root ∈ stage.map (shiftEvent off)) :
    ∃ e, SEvent.treeBuilt id t n e root ∈ stage := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hit
  cases e <;> simp_all [shiftEvent]
  exact ⟨_, he⟩

/-- Indexed commits and completion markers with one identifier occur in one stage. -/
theorem visit_commit_marker_same_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ stage ∈ RoundSalt82.visitStages D tape K v, ∃ before after before' after',
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      v.call.privateRun.events = before' ++ stage.map (shiftEvent before'.length) ++ after' ∧
      (stage.map (shiftEvent before.length))[j - before.length]? = some (.commit t l value p c o) ∧
      (stage.map (shiftEvent before'.length))[done - before'.length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) := by
  have h1 : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? = some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hc
  have h2 : (appendShifted [] (RoundSalt82.visitStages D tape K v))[done]? = some (.treeBuilt l.instanceId family height rootEvent root) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hm
  obtain ⟨a, ha, before, after, ea, la, ua, ca⟩ :=
    RoundSalt83.indexed_stage [] _ j _ (by simp) h1
  obtain ⟨b, hb, before', after', eb, lb, ub, mb⟩ :=
    RoundSalt83.indexed_stage [] _ done _ (by simp) h2
  have ca' := unshift_commit a before.length t l value p c o (List.mem_of_getElem? ca)
  obtain ⟨e, mb'⟩ := unshift_marker b before'.length l.instanceId family height rootEvent root
    (List.mem_of_getElem? mb)
  have eq : a = b := RoundSalt86.same_id_stage D tape v.history K 18
    (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ a b ha hb t l value p c o family height e root ca' mb'
  subst b
  exact ⟨a, ha, before, after, before', after',
    (RoundSalt82.visit_events D tape C dec K v hv).trans ea,
    (RoundSalt82.visit_events D tape C dec K v hv).trans eb, ca, mb⟩

#print axioms unshift_marker
#print axioms visit_commit_marker_same_stage
end AspisRR.RoundSalt87
end
