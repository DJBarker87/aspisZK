import AspisRR327Item29

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Memoized reads preserve their issued occurrence count, including cache hits. -/
theorem reads_length (s : Acc) (rs : List (Bytes × State)) :
    (rs.foldl readOne s).log.length = s.log.length + rs.length := by
  induction rs generalizing s with
  | nil => simp
  | cons av rs ih =>
    simpa [readOne, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ih (readOne s av)

theorem events_length (node : NodeAddress) (x : Public) (s : Acc) (es : List Event) :
    (es.foldl (Round320.eventStep node x) s).log.length =
      s.log.length + (es.flatMap (Round320.eventReads node x)).length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have len := reads_length s (Round320.eventReads node x e)
    rw [← Round321.step_log_reads node x s e] at len
    simpa only [List.foldl_cons, List.flatMap_cons, List.length_append, len, Nat.add_assoc]
      using ih (Round320.eventStep node x s e)

/-- The exact owning-read coordinate follows from its concrete commit receipt.
This uses the supplied node grammar for both event widths and received answers. -/
theorem commit_coordinate (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : r.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node x h r event l.address fallback = l.label) :
    (Round321.sharedLog node x h r)[h.log.length +
      ((r.events.take event).flatMap SEvent.erase |>.flatMap
        (Round320.eventReads node x)).length]? = some (l.address,l.label) := by
  obtain ⟨before,after,split,len⟩ := Round50.eventAt_split r event _ atEvent
  let s : Acc := ((before.flatMap SEvent.erase).foldl (Round320.eventStep node x)
    ⟨h.table,[],[],[],false⟩)
  have width := events_length node x ⟨h.table,[],[],[],false⟩ (before.flatMap SEvent.erase)
  have width' : s.log.length = ((before.flatMap SEvent.erase).flatMap
      (Round320.eventReads node x)).length := by simpa only [List.length_nil, Nat.zero_add] using width
  have answer : (s.table l.address).getD fallback = l.label := by
    simpa [Round321.receivedAt,split,← len,s] using received
  obtain ⟨tail,extension⟩ := Round321.events_log_extends node x
    (.save l :: after.flatMap SEvent.erase)
    (Round320.eventStep node x s (.query (.leaf l.tag l.payload l.salt) fallback pole commit origin))
  have logs : Round321.sharedLog node x h r =
      h.log ++ s.log ++ (l.address,l.label) :: tail := by
    simp only [Round321.sharedLog,Round321.rawExecute,SRun.erase,split,List.flatMap_append,
      List.flatMap_cons,SEvent.erase,List.foldl_append,List.foldl_cons]
    change h.log ++ _ = _
    simp only [List.foldl_cons,List.foldl_nil] at extension
    simp only [List.foldl_nil]
    rw [extension]
    simp only [Round320.eventStep,Round320.frameAddress,← Leaf.address,readOne,answer,
      List.append_assoc,List.singleton_append]
  rw [logs,← len]
  simp only [split,List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
  rw [← width']
  simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,List.getElem?_cons_zero]

#print axioms reads_length
#print axioms events_length
#print axioms commit_coordinate
end AspisRR.Round328
end
