import AspisRR321TreeValid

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

open AspisRR.Round84
open Round89 (cellCount)

open Round87 (extend extended_saved extended_structure)
theorem extended_received (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (j : Nat) (bound : j ≤ r.events.length) (a : Bytes) (v : State) :
    receivedAt node x h (extend r tail) j a v = receivedAt node x h r j a v := by
  simp [receivedAt,extend,List.take_append_of_le_length bound]


theorem extended_valid (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.validAt node x h r id t root i) :
    b.validAt node x h (extend r tail) id t root i := by
  induction b generalizing i with
  | leaf j l =>
    obtain ⟨ids,roots,pos,v,p,c,o,hit,recv⟩ := valid
    refine ⟨ids,roots,pos,v,p,c,o,?_,?_⟩
    · exact (extended_structure r tail j _ (by intro a eq; cases eq)).mpr hit
    · rw [extended_received node x h r tail j (by have := (List.getElem?_eq_some_iff.mp hit).1; omega)]
      exact recv
  | node j a b value ia ib =>
    obtain ⟨left,right,⟨v,p,c,o,hit,recv⟩,va,vb⟩ := valid
    refine ⟨left,right,⟨v,p,c,o,?_,?_⟩,ia _ va,ib _ vb⟩
    · exact (extended_structure r tail j _ (by intro a eq; cases eq)).mpr hit
    · rw [extended_received node x h r tail j (by have := (List.getElem?_eq_some_iff.mp hit).1; omega)]
      exact recv


theorem extended_wellformed (node : NodeAddress) (x : Public) (h : History) (r : SRun) (tail : List Event)
    (good : WellFormedTree node x h r) : WellFormedTree node x h (extend r tail) := by
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨n,b,done,root,valid,prior,marker,cov⟩ := good.1 t l ((extended_saved r tail t l).mp saved)
    refine ⟨n,b,done,root,extended_valid node x h r tail _ _ _ b 0 valid,prior,?_,?_⟩
    · exact (extended_structure r tail done _ (by intro a eq; cases eq)).mpr marker
    · intro j q
      have cv (v : State) (p c : Bool) (o : State × List Bytes) :
          (extend r tail).eventAt j = some (.commit t q v p c o) ↔
          r.eventAt j = some (.commit t q v p c o) :=
        extended_structure r tail j _ (by intro a eq; cases eq)
      simpa only [cv] using cov j q
  · intro j id t level index le re a b v p c o hit
    have old := (extended_structure r tail j _ (by intro a eq; cases eq)).mp hit
    obtain ⟨n,build,done,root,eq,valid,prior,marker,mem⟩ := good.2.1 j id t level index le re a b v p c o old
    exact ⟨n,build,done,root,eq,extended_valid node x h r tail _ _ _ build 0 valid,prior,
      (extended_structure r tail done _ (by intro a eq; cases eq)).mpr marker,mem⟩
  · intro done id t n e root hit
    have old := (extended_structure r tail done _ (by intro a eq; cases eq)).mp hit
    obtain ⟨b,event,eq,valid,prior⟩ := good.2.2 done id t n e root old
    exact ⟨b,event,eq,extended_valid node x h r tail _ _ _ b 0 valid,prior⟩


theorem joint_wellformed (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree node x h (jointRun node σ base n (complete h.table H) x) := by
  apply extended_wellformed
  apply indexed_run_wellformed
  intro a v hit
  simp [complete, hit]

theorem transcript_frameable (node : NodeAddress) (x : Public) (a : Bytes) (k : Kind)
    (kind : Round87.TranscriptKind k) (fr : Frame x k a) : ∃ f : OwnFrame, Round320.frameAddress node x f = a := by
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl
  · cases fr with | initial root pub => exact ⟨.start root,rfl⟩
  · cases fr with | reseed s => exact ⟨.openingStart x.tag s,rfl⟩
  · cases fr with | semantic s row n tag raw shape width => exact ⟨.semantic s row tag raw,rfl⟩
  · cases fr with | opening s row n raw shape width => exact ⟨.opening s row raw,rfl⟩
  · cases fr with | advance s => exact ⟨.advance s,rfl⟩
  · cases fr with | squeeze s => exact ⟨.challenge s,rfl⟩


theorem query_events_reads (node : NodeAddress) (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State))
    (frameable : ∀ av ∈ log, ∃ f : OwnFrame, Round320.frameAddress node x f = av.1) :
    allReads node x (log.map (Round320.queryEvent node x)) = log := by
  induction log with
  | nil => rfl
  | cons av log ih =>
    have addr := Round320.frameFor_address node x av.1 (frameable av (by simp))
    have rest := ih (fun q mem => frameable q (by simp [mem]))
    simpa only [List.map_cons,allReads,List.flatMap_cons,Round320.queryEvent,Round320.eventReads,addr,
      List.singleton_append] using congrArg (List.cons av) rest

theorem joint_raw_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads node x ((jointRun node σ) base n K x).erase.events = (jointLog node σ) base n K x := by
  have frameable : ∀ av ∈ Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71,
      ∃ f : OwnFrame, Round320.frameAddress node x f = av.1 := by
    intro av mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨le,value,addr⟩ := Round87.build_read K x ((indexedValue node σ) base K n 0) Round87.payload 71 i av.1 av.2 hit
    rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
    · exact ⟨.start _,addr.symm⟩
    · obtain ⟨k,kind,fr⟩ := Round87.producing_source x pub ((indexedValue node σ) base K n 0)
        (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload j) i le
      rw [← addr] at fr
      exact transcript_frameable node x av.1 k kind fr
  have chain := (query_events_reads node σ) x _ frameable
  have challenge := Round320.frameFor_address node x
    (Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71))
    ⟨.challenge _,rfl⟩
  have preReads := (indexed_run_reads node σ) base K n x
  simp only [allReads] at chain preReads
  simp only [SRun.erase] at preReads
  have labels (i : Nat) : ((indexedLeaf σ) base i (K ((indexedAddress σ) base i)) ((indexedValue node σ) base K n 0)).label =
      K ((indexedAddress σ) base i) := rfl
  simp only [jointRun,Round87.extend,SRun.erase,List.flatMap_append,Round87.ordinary_erasure,
    allReads,List.flatMap_append,chain,preReads,List.flatMap_cons,List.flatMap_nil,Round320.eventReads,
    Round320.queryEvent,challenge,(indexed_leaf_address σ),labels,jointLog,
    List.singleton_append,List.nil_append,List.append_assoc]

theorem joint_replay_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) ((jointCode node σ) base n () x h)).2.log =
      (eval (complete h.table H) ((jointCode node σ) base n () x h)).1 := by
  let K := complete h.table H
  have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
  have consistent : ∀ av ∈ (jointLog node σ) base n K x, av.2 = K av.1 := by
    have raw := FS.eval_consistent K ((jointProgram node σ) base n x h)
    rw [(joint_eval node σ)] at raw
    exact raw
  have raw := (joint_raw_log node σ) base n K x pub
  have exactRun := events_exact node K x ⟨h.table,[],[],[],false⟩ ((jointRun node σ) base n K x).erase.events
    agree (by rw [raw]; exact consistent)
  simp only [jointCode,if_pos pub,(joint_eval node σ),Round320.replay,execute_eq_raw,rawExecute]
  simpa only [List.nil_append,raw] using exactRun.2


/-- Every source observer answer is the actual issued log of the honest program. -/
theorem honest_observer_log (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State) :
    (source node x h (eval (complete h.table H) (jointCode node σ base n () x h)).2).answers =
      (eval (complete h.table H) (jointCode node σ base n () x h)).1 := by
  have logged := joint_replay_log node σ base n x pub h H
  rw [← logged]
  simp only [jointCode, if_pos pub, joint_eval]
  exact source_replay_log node x h _

theorem item29_honest_observer_log (σ : Leaf → Nat → State) (base : Leaf)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State) :
    (source item29Node x h (eval (complete h.table H)
      (jointCode item29Node σ base 18 () x h)).2).answers =
      (eval (complete h.table H) (jointCode item29Node σ base 18 () x h)).1 :=
  honest_observer_log item29Node σ base 18 x pub h H

#print axioms extended_received
#print axioms extended_valid
#print axioms extended_wellformed
#print axioms joint_wellformed
#print axioms transcript_frameable
#print axioms query_events_reads
#print axioms joint_raw_log
#print axioms joint_replay_log
#print axioms honest_observer_log
#print axioms item29_honest_observer_log
end AspisRR.Round321
end
