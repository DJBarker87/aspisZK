import AspisRR89CompletedTree

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

def replayOracle (log : List (Bytes × State)) (a : Bytes) : State :=
  if h : ∃ v, (a,v) ∈ log then Classical.choose h else fun _ => 0

theorem replayOracle_eq (K : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = K av.1) (a : Bytes) (v : State)
    (mem : (a,v) ∈ log) : replayOracle log a = K a := by
  have ex : ∃ v, (a,v) ∈ log := ⟨v,mem⟩
  simp only [replayOracle,dif_pos ex]
  exact consistent _ (Classical.choose_spec ex)

theorem uniform_recover (base : Leaf) (K J : Bytes → State) (n : Nat)
    (agree : ∀ a v, (a,v) ∈ uniformLog base K n → J a = K a) :
    uniformValue base J n = uniformValue base K n ∧
    ∀ root i off,
      uniformBuild base J root n i off = uniformBuild base K root n i off ∧
      uniformEvents base J root n i off = uniformEvents base K root n i off := by
  induction n with
  | zero =>
    have value := agree _ _ List.mem_cons_self
    exact ⟨value,fun root i off => by simp only [uniformBuild,uniformEvents,uniformValue,value]; exact ⟨True.intro,True.intro⟩⟩
  | succ n ih =>
    have child := ih (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_left _ mem)))
    have value : uniformValue base J (n+1) = uniformValue base K (n+1) := by
      simp only [uniformValue,child.1]
      exact agree _ _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨value,?_⟩
    intro root i off
    have l := child.2 root (2*i) off
    have r := child.2 root (2*i+1) (off+cellCount n)
    simp only [uniformBuild,uniformEvents,l.1,r.1,l.2,r.2,child.1,value]
    exact ⟨True.intro,True.intro⟩

def jointLog (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  uniformLog base K n ++ Round77.buildLog K x (uniformValue base K n) Round87.payload 71 ++
    [(Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
     (uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))]

def jointRun (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : SRun :=
  Round87.extend (uniformRun base K n)
    ((Round77.buildLog K x (uniformValue base K n) Round87.payload 71).map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput
          (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
       .opening (uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)),
       .opening (uniformLeaf base 1 (K (uniformAddress base)) (uniformValue base K n))])

def jointFinish (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v : State) : JointCall SRun :=
  let J := replayOracle tr
  Round47.replay x h (Round87.extend (uniformRun base J n)
    (chain.map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput s,v),
       .opening (uniformLeaf base 0 (J (uniformAddress base)) (uniformValue base J n)),
       .opening (uniformLeaf base 1 (J (uniformAddress base)) (uniformValue base J n))]))

def jointProgram (base : Leaf) (n : Nat) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  bind (Round87.capture (uniformProgram base n)) fun tr =>
    bind (Round87.capture (Round77.buildProgram x tr.2 Round87.payload 71)) fun chain =>
      .ask (Fixed.challengeInput chain.2) fun v =>
        .ask (uniformAddress base) fun _ => .ask (uniformAddress base) fun _ =>
          .done (jointFinish base n x h tr.1 chain.1 chain.2 v)

def jointCode (base : Leaf) (n : Nat) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => if SourcePublic x then jointProgram base n x h
    else .done (Round47.replay x h ⟨[],[],none⟩)

theorem joint_eval (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K (jointProgram base n x h) = (jointLog base n K x,Round47.replay x h (jointRun base n K x)) := by
  have agree := replayOracle_eq K (uniformLog base K n) (uniform_log_consistent base K n)
  have recovery := uniform_recover base K (replayOracle (uniformLog base K n)) n agree
  have leafRead : (uniformAddress base,K (uniformAddress base)) ∈ uniformLog base K n := by
    clear recovery agree
    induction n with
    | zero => exact List.mem_cons_self
    | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)
  have leafEq := agree _ _ leafRead
  simp only [jointProgram,eval_bind,Round87.capture_eval,uniform_eval,Round77.build_eval,eval,
    jointFinish,jointRun,jointLog,uniformRun,recovery.1,recovery.2,leafEq,List.append_assoc]

#print axioms replayOracle_eq
#print axioms uniform_recover
#print axioms joint_eval
end AspisRR.Round89
end
