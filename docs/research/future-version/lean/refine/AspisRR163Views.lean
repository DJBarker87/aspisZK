import AspisRR163Budgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode


abbrev base := Round156.base
def historyFor (H : Bytes → State) (a : Nat) := if a = 0 then firstHistory H else nextHistory H
def saltAt (H : Bytes → State) (b : Leaf) := salts (historyFor H b.instanceId.attempt)
def indexedValue (b : Leaf) (H : Bytes → State) := Round163Core.indexedValue (saltAt H b) b H
def indexedLog (b : Leaf) (H : Bytes → State) := Round163Core.indexedLog (saltAt H b) b H
def indexedAddress (b : Leaf) (H : Bytes → State) := Round163Core.indexedAddress (saltAt H b) b
def indexedLeaf (b : Leaf) (H : Bytes → State) := Round163Core.indexedLeaf (saltAt H b) b
def indexedBuild (b : Leaf) (H : Bytes → State) := Round163Core.indexedBuild (saltAt H b) b H
def jointLog (b : Leaf) (n : Nat) (H : Bytes → State) (x : Public) := Round163Core.jointLog (saltAt H b) b n H x
def jointRun (b : Leaf) (n : Nat) (H : Bytes → State) (x : Public) := Round163Core.jointRun (saltAt H b) b n H x

theorem tracked_source (H : Bytes → State) :
    (firstTrack H).1 = jointLog (base 0) 18 H Round155.fixedPublic ∧
    (secondTrack H).1 = jointLog (base 1) 18 H Round155.fixedPublic ∧
    (firstTrack H).2.1 = Round47.replay Round155.fixedPublic (firstHistory H)
      {jointRun (base 0) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic (indexedValue (base 0) H 18 0))} ∧
    (secondTrack H).2.1 = Round47.replay Round155.fixedPublic (nextHistory H)
      {jointRun (base 1) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic (indexedValue (base 1) H 18 0))} := by
  have first := Round163Core.source_eval (salts (firstHistory H)) (base 0) 18 0 H Round155.fixedPublic
    Round155.fixed_public_source (firstHistory H)
  have second := Round163Core.source_eval (salts (nextHistory H)) (base 1) 18 0 H Round155.fixedPublic
    Round155.fixed_public_source (nextHistory H)
  simp only [firstTrack,secondTrack,track_eval,callCode,Round163Core.publishedCode,(ledger_lengths H).1,(ledger_lengths H).2]
  simpa only [jointLog,jointRun,indexedValue,saltAt,historyFor,base,Round156.base,
    Nat.zero_eq,ite_true,show (1:Nat) ≠ 0 from by omega,ite_false] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨congrArg Prod.fst first,congrArg Prod.fst second,
      congrArg Prod.snd first,congrArg Prod.snd second⟩)
theorem root_drawn (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    (Round163Core.indexedValue σ) b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {(Round163Core.jointRun σ) b (n+1) K x with result := result})).roots := by
  let r := {(Round163Core.jointRun σ) b (n+1) K x with result := result}
  have wf : Round50.WellFormedTree x h r := by
    apply ((Round163Core.wellformed_result σ) x h _ result).mpr
    have old := (Round163Core.joint_wellformed σ) b (n+1) x h K
    rwa [complete_agrees K h.table agree] at old
  have marker : r.eventAt (Round89.cellCount (n+1)) = some
      (.treeBuilt b.instanceId .C1 (n+1)
        ((Round163Core.indexedBuild σ) b K ((Round163Core.indexedValue σ) b K (n+1) 0) (n+1) 0 0).event
        ((Round163Core.indexedValue σ) b K (n+1) 0)) := (Round163Core.joint_marker σ) b (n+1) K x
  obtain ⟨le,re,a,c,v,p,q,o,hit,received,_⟩ :=
    Round53.completed_root_read x h r wf _ b.instanceId .C1 n _ _ marker
  rw [← received]
  exact Round157.node_drawn x h r _ b.instanceId .C1 n 0 le re a c v p q o hit


theorem joint_root_drawn (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    indexedValue b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {jointRun b (n+1) K x with result := result})).roots :=
  root_drawn (saltAt K b) b K n x h agree result

theorem joint_marker (b : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    (jointRun b n K x).eventAt (Round89.cellCount n) = some (.treeBuilt b.instanceId .C1 n
      (indexedBuild b K (indexedValue b K n 0) n 0 0).event (indexedValue b K n 0)) :=
  Round163Core.joint_marker (saltAt K b) b n K x

theorem indexed_no_challenge (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ indexedLog b K n 0 :=
  Round163Core.indexed_no_challenge (saltAt K b) b K n x s v

theorem address_length (b : Leaf) (H : Bytes → State) (i : Nat) : (indexedAddress b H i).length = 514 := by
  change ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (saltAt H b b i)).length = 514
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]

#print axioms tracked_source
#print axioms root_drawn
#print axioms joint_root_drawn
#print axioms joint_marker
#print axioms indexed_no_challenge
#print axioms address_length
end AspisRR.Round163
end
