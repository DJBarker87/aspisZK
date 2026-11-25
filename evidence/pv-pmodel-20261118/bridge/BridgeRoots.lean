import HonestPreludeJoin
import AspisRR95InstancePerCall
import AspisRR87ReplayGuard

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Round50
attribute [local instance] Classical.propDecidable

/-- Sound fallback words survive the consumer's cache semantics. -/
theorem received_sound (x : Public) (h : History) (H : Prelude.Hash)
    (r : SRun) (sound : ∀ e ∈ r.events, PModel.HashSound x (complete h.table H) e)
    (j : Nat) (a : Bytes) :
    receivedAt x h r j a (complete h.table H a) = complete h.table H a := by
  let K := complete h.table H
  have agree : TableAgrees K h.table := by
    intro b v hit
    simp [K,complete,hit]
  have consistent : ∀ q ∈ allReads x ((r.events.take j).flatMap SEvent.erase), q.2 = K q.1 := by
    intro q hq
    simp only [allReads,List.mem_flatMap] at hq
    obtain ⟨er,⟨e,he,her⟩,hq⟩ := hq
    exact sound e (List.mem_of_mem_take he) q (List.mem_flatMap.mpr ⟨er,her,hq⟩)
  have ag := (AspisRR.Round87.events_exact K x ⟨h.table,[],[],[],false⟩ _ agree consistent).1
  unfold receivedAt
  cases hit : (((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
      ⟨h.table,[],[],[],false⟩).table a with
  | none => simp only [Option.getD_none]
  | some v => exact ag a v hit

/-- Direct completion event, with the computed folded root. -/
theorem model_marker (x : Public) (H : Prelude.Hash) (d : PModel.Input) (height : Nat) :
    (PModel.run x H d height).eventAt
      (PModel.closed x H d height (PModel.foldRow x H d height 0) height).length =
      some (.treeBuilt (PModel.id d) .C1 height (PModel.offset height height)
        (PModel.foldRow x H d height 0)) := by
  unfold SRun.eventAt
  rw [PModel.events_exact]
  simp [List.getElem?_append]

theorem c1_built (x : Public) (H : Prelude.Hash) (d : PModel.Input) (height : Nat) :
    AspisRR.Round54.BuiltRoot (PModel.run x H d height) (PModel.foldRow x H d height 0) :=
  ⟨_,PModel.id d,.C1,height,PModel.offset height height,model_marker x H d height⟩

/-- A built root is necessarily the unique completion's actual folded value.
No semantic-start answer is mistaken for a completed root. -/
theorem completion_fields (x : Public) (H : Prelude.Hash) (d : PModel.Input) (height : Nat)
    (done : Nat) (id : CommitmentId) (t : Tree) (n e : Nat) (root : State)
    (hit : (PModel.run x H d height).eventAt done = some (.treeBuilt id t n e root)) :
    id = PModel.id d ∧ t = .C1 ∧ n = height ∧ e = PModel.offset height height ∧
      root = PModel.foldRow x H d height 0 := by
  have mem := List.mem_of_getElem? hit
  rw [PModel.events_exact] at mem
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (⟨i,_,eq⟩ | ⟨l,_,i,_,eq⟩) | (eq | eq)
  · simp [PModel.leafEvent] at eq
  · simp [PModel.nodeEvent] at eq
  · simpa only [SEvent.treeBuilt.injEq,eq_comm] using eq
  · simp at eq

theorem c1_root_read (x : Public) (h : History) (H : Prelude.Hash) (d : PModel.Input)
    (level : Nat) :
    AspisRR.Round54.RootRead x h (PModel.run x (complete h.table H) d (level+1))
      (PModel.foldRow x (complete h.table H) d (level+1) 0) := by
  let K := complete h.table H
  refine ⟨_,PModel.id d,.C1,level+1,PModel.offset (level+1) (level+1),
    model_marker x K d (level+1),Or.inr ?_⟩
  let row := PModel.foldRow x K d level
  refine ⟨level,PModel.offset (level+1) level,PModel.offset (level+1) level+1,
    row 0,row 1,PModel.parentRow x K row 0,false,false,(row 0,[]),(by omega),?_,?_⟩
  · simpa only [PModel.nodeEvent,SRun.eventAt,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
      PModel.root_event_at x K d level
  · exact received_sound x h H _ (PModel.reads_hash x K d (level+1)) _ _

/-- This is the consumer's exact CompletedRootsBody, on the C1 projection. -/
theorem completed_roots (x : Public) (h : History) (H : Prelude.Hash) (d : PModel.Input)
    (level : Nat) :
    AspisRR.Round86.CompletedRootsBody x h (PModel.run x (complete h.table H) d (level+1)) := by
  intro root built
  obtain ⟨done,id,t,n,e,hit⟩ := built
  have eq := (completion_fields x (complete h.table H) d (level+1) done id t n e root hit).2.2.2.2
  rw [eq]
  exact c1_root_read x h H d level

theorem source_heights (x : Public) (H : Prelude.Hash) (d : PModel.Input) :
    AspisRR.Round89.SourceHeights (PModel.run x H d 18) := by
  intro done id t n e root hit
  obtain ⟨_,rfl,rfl,_,_⟩ := completion_fields x H d 18 done id t n e root hit
  exact AspisRR.Round89.height_eq .C1 |>.symm

theorem saves_structured (x : Public) (H : Prelude.Hash) (d : PModel.Input) (height : Nat) :
    AspisRR.Round68.RunSavesStructured (PModel.run x H d height) := by
  intro l mem
  rw [PModel.events_exact] at mem
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (⟨i,_,eq⟩ | ⟨lev,_,i,_,eq⟩) | (eq | eq)
  · simp [PModel.leafEvent] at eq
  · simp [PModel.nodeEvent] at eq
  · simp at eq
  · simp at eq

/-- Semantic start is a real read of the very same folded C1 root. -/
theorem semantic_start (x : Public) (H : Prelude.Hash) (d : PModel.Input) (height : Nat) :
    .ordinary (.query (.start (PModel.foldRow x H d height 0))
      (H (frameAddress x (.start (PModel.foldRow x H d height 0))))
      false true (PModel.foldRow x H d height 0,[])) ∈ (PModel.run x H d height).events := by
  rw [PModel.events_exact]
  exact List.mem_append_right _ (by simp)

#print axioms received_sound
#print axioms model_marker
#print axioms c1_built
#print axioms completion_fields
#print axioms c1_root_read
#print axioms completed_roots
#print axioms source_heights
#print axioms saves_structured
#print axioms semantic_start
end PVSim.ConsumerBridge
end
