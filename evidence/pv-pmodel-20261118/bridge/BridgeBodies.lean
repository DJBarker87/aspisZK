import BridgeTrees
import BridgeCensus

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Round50 AspisRR.Round84
attribute [local instance] Classical.propDecidable

theorem valid_events (x : Public) (h : History) (r s : SRun) (events : r.events = s.events)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    b.valid x h r id t root i ↔ b.valid x h s id t root i := by
  induction b generalizing i with
  | leaf j l => simp only [TreeBuild.valid,SRun.eventAt,receivedAt,events]
  | node j left right v a b => simp only [TreeBuild.valid,SRun.eventAt,receivedAt,events,a,b]

theorem tree_events (x : Public) (h : History) (r s : SRun) (events : r.events = s.events) :
    WellFormedTree x h r ↔ WellFormedTree x h s := by
  unfold WellFormedTree
  simp_rw [valid_events x h r s events]
  simp only [AspisRR.Round49.Saved,SRun.eventAt,events]

theorem completed_events (x : Public) (h : History) (r s : SRun) (events : r.events = s.events) :
    AspisRR.Round86.CompletedRootsBody x h r ↔ AspisRR.Round86.CompletedRootsBody x h s := by
  simp only [AspisRR.Round86.CompletedRootsBody,AspisRR.Round54.BuiltRoot,
    AspisRR.Round54.RootRead,SRun.eventAt,receivedAt,events]

/-- Exact current-run commit body on the explicit consumer object. -/
theorem joined_wellformed_commit (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    AspisRR.Round49.WellFormedCommit x h
      (toCall x h (complete h.table H) p.trace.length (join x (complete h.table H) a coins p 18)).privateRun := by
  change AspisRR.Round49.WellFormedCommit x h (projected _ _)
  have events := projection_events x (complete h.table H) a coins p
  cases hp : p.outcome with
  | Rejected why =>
    simp only [hp] at events
    simp [AspisRR.Round49.WellFormedCommit,events]
  | Accepted r =>
    simp only [hp] at events
    unfold AspisRR.Round49.WellFormedCommit
    rw [events]
    exact wellformed_commit x h H (input a r) 18

/-- All three current C1 coverage clauses transfer to the projection. -/
theorem joined_wellformed_tree (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    WellFormedTree x h
      (toCall x h (complete h.table H) p.trace.length (join x (complete h.table H) a coins p 18)).privateRun := by
  change WellFormedTree x h (projected _ _)
  have events := projection_events x (complete h.table H) a coins p
  cases hp : p.outcome with
  | Rejected why =>
    simp only [hp] at events
    simp [WellFormedTree,AspisRR.Round49.Saved,SRun.eventAt,events]
  | Accepted r =>
    simp only [hp] at events
    exact (tree_events x h _ _ events).mpr (wellformed_tree x h H (input a r) 18)

theorem joined_completed_roots (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    AspisRR.Round86.CompletedRootsBody x h
      (toCall x h (complete h.table H) p.trace.length (join x (complete h.table H) a coins p 18)).privateRun := by
  change AspisRR.Round86.CompletedRootsBody x h (projected _ _)
  have events := projection_events x (complete h.table H) a coins p
  cases hp : p.outcome with
  | Rejected why =>
    simp only [hp] at events
    simp [AspisRR.Round86.CompletedRootsBody,AspisRR.Round54.BuiltRoot,SRun.eventAt,events]
  | Accepted r =>
    simp only [hp] at events
    exact (completed_events x h _ _ events).mpr (completed_roots x h H (input a r) 17)

theorem joined_saves_structured (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    AspisRR.Round68.RunSavesStructured
      (toCall x h H p.trace.length (join x H a coins p 18)).privateRun := by
  change AspisRR.Round68.RunSavesStructured (projected _ _)
  have events := projection_events x H a coins p
  cases hp : p.outcome with
  | Rejected why => simp [AspisRR.Round68.RunSavesStructured,events,hp]
  | Accepted r =>
    simp only [hp] at events
    unfold AspisRR.Round68.RunSavesStructured
    rw [events]
    exact saves_structured x H (input a r) 18

theorem joined_source_heights (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    AspisRR.Round89.SourceHeights
      (toCall x h H p.trace.length (join x H a coins p 18)).privateRun := by
  change AspisRR.Round89.SourceHeights (projected _ _)
  have events := projection_events x H a coins p
  cases hp : p.outcome with
  | Rejected why => simp [AspisRR.Round89.SourceHeights,SRun.eventAt,events,hp]
  | Accepted r =>
    simp only [hp] at events
    unfold AspisRR.Round89.SourceHeights SRun.eventAt
    rw [events]
    exact source_heights x H (input a r)

#print axioms valid_events
#print axioms tree_events
#print axioms completed_events
#print axioms joined_wellformed_commit
#print axioms joined_wellformed_tree
#print axioms joined_completed_roots
#print axioms joined_saves_structured
#print axioms joined_source_heights
end PVSim.ConsumerBridge
end
