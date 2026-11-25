import AspisRR321Receipts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.ReadScope AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

open AspisRR.Round50 AspisRR.VisitTrace

def allReads (node : NodeAddress) (x : Public) (events : List Event) : List (Bytes × State) :=
  events.flatMap (Round320.eventReads node x)

theorem step_table_reads (node : NodeAddress) (x : Public) (s : Acc) (e : Event) :
    (Round320.eventStep node x s e).table =
      ((Round320.eventReads node x e).foldl readOne s).table := by
  cases e with
  | save l => rfl
  | «prefix» a d b => rfl
  | query f v p c o => rfl
  | opening l =>
    funext a
    cases hit : s.table l.address <;>
      simp [Round320.eventStep, Round320.eventReads, readOne, Repaired.completeEntry, hit]
    all_goals aesop

theorem step_log_reads (node : NodeAddress) (x : Public) (s : Acc) (e : Event) :
    (Round320.eventStep node x s e).log = ((Round320.eventReads node x e).foldl readOne s).log := by
  cases e with
  | save l => rfl
  | «prefix» a d b => rfl
  | query f v p c o => rfl
  | opening l =>
    cases hit : s.table l.address <;> simp [Round320.eventStep,Round320.eventReads,readOne,Repaired.completeEntry,hit]


theorem events_exact (node : NodeAddress) (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads node x es, q.2 = K q.1) :
    TableAgrees K (es.foldl (Round320.eventStep node x) s).table ∧
    (es.foldl (Round320.eventStep node x) s).log = s.log ++ allReads node x es := by
  induction es generalizing s with
  | nil => exact ⟨agree,by simp [allReads]⟩
  | cons e es ih =>
    have first := Round87.reads_exact K s (Round320.eventReads node x e) agree (fun q hq => consistent q (by
      simp only [allReads,List.flatMap_cons,List.mem_append]; exact Or.inl hq))
    have ag : TableAgrees K (Round320.eventStep node x s e).table := by
      rw [step_table_reads node]; exact first.1
    have lg : (Round320.eventStep node x s e).log = s.log ++ Round320.eventReads node x e := by
      rw [step_log_reads node]; exact first.2
    have rest := ih (Round320.eventStep node x s e) ag (fun q hq => consistent q (by
      simp only [allReads,List.flatMap_cons,List.mem_append]; exact Or.inr hq))
    exact ⟨rest.1,by simpa only [List.foldl_cons,lg,allReads,List.flatMap_cons,List.append_assoc] using rest.2⟩


theorem allReads_old (x : Public) (es : List Event) :
    allReads Fixed.nodeAddress x es = PVSim.Round23.allReads x es := by
  have he : Round320.eventReads Fixed.nodeAddress x = PVSim.Round23.eventReads x :=
    funext (Round320.eventReads_old x)
  simp only [allReads, PVSim.Round23.allReads, he]

#print axioms step_table_reads
#print axioms step_log_reads
#print axioms events_exact
#print axioms allReads_old
end AspisRR.Round321
end
