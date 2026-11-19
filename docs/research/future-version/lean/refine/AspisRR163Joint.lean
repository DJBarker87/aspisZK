import AspisRR163Completed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

theorem indexed_recover (σ : Leaf → Nat → State) (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ (indexedLog σ) base K n i → J a = K a) :
    (indexedValue σ) base J n i = (indexedValue σ) base K n i ∧
    ∀ root off,
      (indexedBuild σ) base J root n i off = (indexedBuild σ) base K root n i off ∧
      (indexedEvents σ) base J root n i off = (indexedEvents σ) base K root n i off := by
  induction n generalizing i with
  | zero =>
    have value := agree _ _ List.mem_cons_self
    exact ⟨value,fun root off => by simp only [(indexedBuild σ),(indexedEvents σ),(indexedValue σ),value]; exact ⟨True.intro,True.intro⟩⟩
  | succ n ih =>
    have left := ih (2*i) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_left _ mem)))
    have right := ih (2*i+1) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_right _ mem)))
    have value : (indexedValue σ) base J (n+1) i = (indexedValue σ) base K (n+1) i := by
      simp only [(indexedValue σ),left.1,right.1]
      exact agree _ _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨value,?_⟩
    intro root off
    have l := left.2 root off
    have r := right.2 root (off+cellCount n)
    simp only [(indexedBuild σ),(indexedEvents σ),l.1,r.1,l.2,r.2,left.1,right.1,value]
    exact ⟨True.intro,True.intro⟩

def jointLog (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  (indexedLog σ) base K n 0 ++ Round77.buildLog K x ((indexedValue σ) base K n 0) Round87.payload 71 ++
    [(Fixed.challengeInput (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71))),
     ((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)),((indexedAddress σ) base 1,K ((indexedAddress σ) base 1))]

def jointRun (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : SRun :=
  Round87.extend ((indexedRun σ) base K n)
    ((Round77.buildLog K x ((indexedValue σ) base K n 0) Round87.payload 71).map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput
          (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71))),
       .opening ((indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue σ) base K n 0)),
       .opening ((indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue σ) base K n 0))])

def jointFinish (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v u w : State) : JointCall SRun :=
  let J := Round89.replayOracle tr
  Round47.replay x h (Round87.extend ((indexedRun σ) base J n)
    (chain.map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput s,v),
       .opening ((indexedLeaf σ) base 0 u ((indexedValue σ) base J n 0)),
       .opening ((indexedLeaf σ) base 1 w ((indexedValue σ) base J n 0))]))

def jointProgram (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  bind (Round87.capture ((indexedProgram σ) base n 0)) fun tr =>
    bind (Round87.capture (Round77.buildProgram x tr.2 Round87.payload 71)) fun chain =>
      .ask (Fixed.challengeInput chain.2) fun v =>
        .ask ((indexedAddress σ) base 0) fun u => .ask ((indexedAddress σ) base 1) fun w =>
          .done ((jointFinish σ) base n x h tr.1 chain.1 chain.2 v u w)

def jointCode (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => if SourcePublic x then (jointProgram σ) base n x h
    else .done (Round47.replay x h ⟨[],[],none⟩)

theorem joint_eval (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K ((jointProgram σ) base n x h) = ((jointLog σ) base n K x,Round47.replay x h ((jointRun σ) base n K x)) := by
  have agree := Round89.replayOracle_eq K ((indexedLog σ) base K n 0) ((indexed_log_consistent σ) base K n 0)
  have recovery := (indexed_recover σ) base K (Round89.replayOracle ((indexedLog σ) base K n 0)) n 0 agree
  simp only [(jointProgram σ),eval_bind,Round87.capture_eval,(indexed_eval σ),Round77.build_eval,eval,
    (jointFinish σ),(jointRun σ),(jointLog σ),(indexedRun σ),recovery.1,recovery.2,List.append_assoc]

#print axioms indexed_recover
#print axioms joint_eval
end AspisRR.Round163Core
end
