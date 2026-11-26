import AspisRR320Replay
import AspisRR196_191Fixture

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

def indexedRun (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (n : Nat) : SRun :=
  ⟨[], indexedEvents node σ base K (indexedValue node σ base K n 0) n 0 0 ++
    [.treeBuilt base.instanceId .C1 n
      (indexedBuild node σ base K (indexedValue node σ base K n 0) n 0 0).event
      (indexedValue node σ base K n 0)], none⟩

theorem indexed_recover (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ (indexedLog node σ) base K n i → J a = K a) :
    (indexedValue node σ) base J n i = (indexedValue node σ) base K n i ∧
    ∀ root off,
      (indexedBuild node σ) base J root n i off = (indexedBuild node σ) base K root n i off ∧
      (indexedEvents node σ) base J root n i off = (indexedEvents node σ) base K root n i off := by
  induction n generalizing i with
  | zero =>
    have value := agree _ _ List.mem_cons_self
    exact ⟨value,fun root off => by simp only [indexedBuild,indexedEvents,indexedValue,value]; exact ⟨True.intro,True.intro⟩⟩
  | succ n ih =>
    have left := ih (2*i) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_left _ mem)))
    have right := ih (2*i+1) (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_right _ mem)))
    have value : (indexedValue node σ) base J (n+1) i = (indexedValue node σ) base K (n+1) i := by
      simp only [indexedValue,left.1,right.1]
      exact agree _ _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨value,?_⟩
    intro root off
    have l := left.2 root off
    have r := right.2 root (off+cellCount n)
    simp only [indexedBuild,indexedEvents,l.1,r.1,l.2,r.2,left.1,right.1,value]
    exact ⟨True.intro,True.intro⟩

def jointLog (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  (indexedLog node σ) base K n 0 ++ Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71 ++
    [(Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71))),
     ((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)),((indexedAddress σ) base 1,K ((indexedAddress σ) base 1))]

def jointRun (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : SRun :=
  Round87.extend ((indexedRun node σ) base K n)
    ((Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71).map (queryEvent node x) ++
      [queryEvent node x (Fixed.challengeInput
          (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71))),
       .opening ((indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue node σ) base K n 0)),
       .opening ((indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue node σ) base K n 0))])

def jointFinish (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v u w : State) : JointCall SRun :=
  let J := Round89.replayOracle tr
  replay node x h (Round87.extend ((indexedRun node σ) base J n)
    (chain.map (queryEvent node x) ++
      [queryEvent node x (Fixed.challengeInput s,v),
       .opening ((indexedLeaf σ) base 0 u ((indexedValue node σ) base J n 0)),
       .opening ((indexedLeaf σ) base 1 w ((indexedValue node σ) base J n 0))]))

def jointProgram (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  bind (Round87.capture ((indexedProgram node σ) base n 0)) fun tr =>
    bind (Round87.capture (Round77.buildProgram x tr.2 Round87.payload 71)) fun chain =>
      .ask (Fixed.challengeInput chain.2) fun v =>
        .ask ((indexedAddress σ) base 0) fun u => .ask ((indexedAddress σ) base 1) fun w =>
          .done ((jointFinish node σ) base n x h tr.1 chain.1 chain.2 v u w)

def jointCode (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => if SourcePublic x then (jointProgram node σ) base n x h
    else .done (replay node x h ⟨[],[],none⟩)

theorem joint_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K ((jointProgram node σ) base n x h) = ((jointLog node σ) base n K x,replay node x h ((jointRun node σ) base n K x)) := by
  have agree := Round89.replayOracle_eq K ((indexedLog node σ) base K n 0) ((indexed_log_consistent node σ) base K n 0)
  have recovery := (indexed_recover node σ) base K (Round89.replayOracle ((indexedLog node σ) base K n 0)) n 0 agree
  simp only [jointProgram,eval_bind,Round87.capture_eval,(indexed_eval node σ),Round77.build_eval,eval,
    jointFinish,jointRun,jointLog,indexedRun,recovery.1,recovery.2,List.append_assoc]

def codeAt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (_ : Fin 1) := jointCode node σ base n ()

def publishedCodeAt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (seed : Fin 1) (x : Public) (h : History) :=
  bind (codeAt node σ base n seed x h) (fun c => .done (Round163Core.publish σ n x c))

def publishedCode (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) :=
  publishedCodeAt node σ base 18

def callCodeN (node : NodeAddress) (tape : Nat → State) (seed : Fin 1) (x : Public) (h : History) :=
  publishedCode node (Round196.saltsN tape h) (Round196.baseN h.replies.length) seed x h

theorem published_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    eval H (publishedCodeAt node σ base n seed x h) =
      ((eval H (codeAt node σ base n seed x h)).1,
        Round163Core.publish σ n x (eval H (codeAt node σ base n seed x h)).2) := by
  simp only [publishedCodeAt, eval_bind, eval, List.append_nil]

theorem indexedRun_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    indexedRun Fixed.nodeAddress σ base K n = Round163Core.indexedRun σ base K n := by
  simp only [indexedRun, Round163Core.indexedRun, indexedValue_old, indexedEvents_old, indexedBuild_old]

theorem jointLog_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    jointLog Fixed.nodeAddress σ base n K x = Round163Core.jointLog σ base n K x := by
  simp only [jointLog, Round163Core.jointLog, indexedValue_old, indexedLog_old]

theorem jointRun_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    jointRun Fixed.nodeAddress σ base n K x = Round163Core.jointRun σ base n K x := by
  have hq : queryEvent Fixed.nodeAddress x = Round87.queryEvent x := funext (queryEvent_old x)
  simp only [jointRun, Round163Core.jointRun, indexedValue_old, indexedRun_old, hq]

theorem jointFinish_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v u w : State) :
    jointFinish Fixed.nodeAddress σ base n x h tr chain s v u w =
      Round163Core.jointFinish σ base n x h tr chain s v u w := by
  have hq : queryEvent Fixed.nodeAddress x = Round87.queryEvent x := funext (queryEvent_old x)
  simp only [jointFinish, Round163Core.jointFinish, indexedRun_old, indexedValue_old, replay_old, hq]

theorem jointProgram_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) :
    jointProgram Fixed.nodeAddress σ base n x h = Round163Core.jointProgram σ base n x h := by
  simp only [jointProgram, Round163Core.jointProgram, indexedProgram_old, jointFinish_old]

theorem jointCode_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    jointCode Fixed.nodeAddress σ base n = Round163Core.jointCode σ base n := by
  funext seed x h
  simp only [jointCode, Round163Core.jointCode, jointProgram_old, replay_old]

theorem codeAt_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    codeAt Fixed.nodeAddress σ base n = Round163Core.codeAt σ base n := by
  funext seed
  exact congrFun (jointCode_old σ base n) ()

theorem publishedCodeAt_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    publishedCodeAt Fixed.nodeAddress σ base n = Round163Core.publishedCodeAt σ base n := by
  funext seed x h
  simp only [publishedCodeAt, Round163Core.publishedCodeAt, codeAt_old]

theorem publishedCode_old (σ : Leaf → Nat → State) (base : Leaf) :
    publishedCode Fixed.nodeAddress σ base = Round163Core.publishedCode σ base :=
  publishedCodeAt_old σ base 18

theorem callCodeN_old (tape : Nat → State) :
    callCodeN Fixed.nodeAddress tape = Round196.callCodeN tape := by
  funext seed x h
  exact congrFun (congrFun (congrFun (publishedCode_old _ _) seed) x) h

#print axioms indexed_recover
#print axioms joint_eval
#print axioms published_eval
#print axioms indexedRun_old
#print axioms jointLog_old
#print axioms jointRun_old
#print axioms jointFinish_old
#print axioms jointProgram_old
#print axioms jointCode_old
#print axioms codeAt_old
#print axioms publishedCodeAt_old
#print axioms publishedCode_old
#print axioms callCodeN_old
end AspisRR.Round320
end
