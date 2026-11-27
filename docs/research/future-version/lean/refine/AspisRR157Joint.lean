import AspisRR157Completed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

theorem indexed_recover (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ indexedLog base K n i → J a = K a) :
    indexedValue base J n i = indexedValue base K n i ∧
    ∀ root off,
      indexedBuild base J root n i off = indexedBuild base K root n i off ∧
      indexedEvents base J root n i off = indexedEvents base K root n i off := by
  induction n generalizing i with
  | zero =>
    have value := agree _ _ List.mem_cons_self
    exact ⟨value,fun root off => by simp only [indexedBuild,indexedEvents,indexedValue,value]; exact ⟨True.intro,True.intro⟩⟩
  | succ n ih =>
    have left := ih (2*i) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_left _ mem)))
    have right := ih (2*i+1) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_right _ mem)))
    have value : indexedValue base J (n+1) i = indexedValue base K (n+1) i := by
      simp only [indexedValue,left.1,right.1]
      exact agree _ _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨value,?_⟩
    intro root off
    have l := left.2 root off
    have r := right.2 root (off+cellCount n)
    simp only [indexedBuild,indexedEvents,l.1,r.1,l.2,r.2,left.1,right.1,value]
    exact ⟨True.intro,True.intro⟩

def jointLog (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  indexedLog base K n 0 ++ Round77.buildLog K x (indexedValue base K n 0) Round87.payload 71 ++
    [(Fixed.challengeInput (Round77.buildState K x (indexedValue base K n 0) Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x (indexedValue base K n 0) Round87.payload 71))),
     (indexedAddress base 0,K (indexedAddress base 0)),(indexedAddress base 1,K (indexedAddress base 1))]

def jointRun (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : SRun :=
  Round87.extend (indexedRun base K n)
    ((Round77.buildLog K x (indexedValue base K n 0) Round87.payload 71).map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput
          (Round77.buildState K x (indexedValue base K n 0) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x (indexedValue base K n 0) Round87.payload 71))),
       .opening (indexedLeaf base 0 (K (indexedAddress base 0)) (indexedValue base K n 0)),
       .opening (indexedLeaf base 1 (K (indexedAddress base 1)) (indexedValue base K n 0))])

def jointFinish (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v u w : State) : JointCall SRun :=
  let J := Round89.replayOracle tr
  Round47.replay x h (Round87.extend (indexedRun base J n)
    (chain.map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput s,v),
       .opening (indexedLeaf base 0 u (indexedValue base J n 0)),
       .opening (indexedLeaf base 1 w (indexedValue base J n 0))]))

def jointProgram (base : Leaf) (n : Nat) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  bind (Round87.capture (indexedProgram base n 0)) fun tr =>
    bind (Round87.capture (Round77.buildProgram x tr.2 Round87.payload 71)) fun chain =>
      .ask (Fixed.challengeInput chain.2) fun v =>
        .ask (indexedAddress base 0) fun u => .ask (indexedAddress base 1) fun w =>
          .done (jointFinish base n x h tr.1 chain.1 chain.2 v u w)

def jointCode (base : Leaf) (n : Nat) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => if SourcePublic x then jointProgram base n x h
    else .done (Round47.replay x h ⟨[],[],none⟩)

theorem joint_eval (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K (jointProgram base n x h) = (jointLog base n K x,Round47.replay x h (jointRun base n K x)) := by
  have agree := Round89.replayOracle_eq K (indexedLog base K n 0) (indexed_log_consistent base K n 0)
  have recovery := indexed_recover base K (Round89.replayOracle (indexedLog base K n 0)) n 0 agree
  simp only [jointProgram,eval_bind,Round87.capture_eval,indexed_eval,Round77.build_eval,eval,
    jointFinish,jointRun,jointLog,indexedRun,recovery.1,recovery.2,List.append_assoc]

#print axioms indexed_recover
#print axioms joint_eval
end AspisRR.Round157
end
