import AspisRRSalt48WellFormed
import AspisRRSalt43Received
import AspisRR87ReplayGuard

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt49
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48

/-- Structured execution preserves oracle agreement, including nodeC cache hits. -/
theorem events_agree (node : NodeAddress) (K : Bytes → State) (x : Public)
    (s : Acc) (es : List SEvent) (agree : TableAgrees K s.table)
    (consistent : ∀ av ∈ es.flatMap (eventReads node x), av.2 = K av.1) :
    TableAgrees K (es.foldl (step node x) s).table := by
  induction es generalizing s with
  | nil => exact agree
  | cons e es ih =>
    have localReads : ∀ av ∈ eventReads node x e, av.2 = K av.1 := by
      intro av mem
      apply consistent av
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl mem
    have first : TableAgrees K (step node x s e).table := by
      cases e with
      | buildNode id t n i a b l r v p c o =>
        exact (Round87.reads_exact K s [(node l r,v)] agree localReads).1
      | _ => exact (Round87.events_exact K x s _ agree localReads).1
    exact ih (step node x s e) first (by
      intro av mem
      apply consistent av
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inr mem)

theorem received (node : NodeAddress) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun) (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads node x), av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt node x h r j a (K a) = K a := by
  have sub := (List.take_sublist j r.events).flatMap (eventReads node x)
  have ag := events_agree node K x ⟨h.table,[],[],[],false⟩ (r.events.take j)
    agree (fun av mem => consistent av (sub.subset mem))
  unfold receivedAt
  cases hit : (((r.events.take j).foldl (step node x) ⟨h.table,[],[],[],false⟩).table a) with
  | none => rfl
  | some v => exact ag a v hit

theorem stage_received_nodeC (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (x : Public) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads nodeC x), av.2 = K av.1)
    (j i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    receivedAt nodeC x h r j l.address (K l.address) = l.label := by
  dsimp only
  rw [(stage_leaf_metadata D tape h m y c id root K i).2.2.2]
  exact received nodeC K x h r agree consistent j _

#print axioms events_agree
#print axioms received
#print axioms stage_received_nodeC
end AspisRR.RoundSalt49
end
