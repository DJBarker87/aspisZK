import CausalCallFacts8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- A total answer-indexed sumcheck certificate, selected from the existing
totality theorem. No accepted-path premise is introduced. -/
def sumAnswers8 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) : SumResult4 :=
  Classical.choose (sumcheckCode_total a columns sem x H 10 0 (initialCursor4 a columns sem))

theorem sumAnswers8_path {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) :
    SumPath4 a columns sem x H 10 0 (initialCursor4 a columns sem)
      (sumAnswers8 a columns sem x H) := Classical.choose_spec (sumcheckCode_total ..)

theorem suffixAnswers8_eval {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (p : JointCall SRun) :
    eval H (suffixCode4 a columns sem x p) =
      closedSuffix4 a columns x H p (sumAnswers8 a columns sem x H) := by
  have he := sumcheckCode_path a columns sem x H 10 0 (initialCursor4 a columns sem)
    (sumAnswers8 a columns sem x H) (sumAnswers8_path ..)
  simp only [suffixCode4,eval_bind,he,closedSuffix4]
  cases hc : (sumAnswers8 a columns sem x H).cut with
  | some why => simp [hc,eval]
  | none => simp [hc,eval_bind,circleCode_eval,eval,List.flatMap_append,List.append_assoc]

def threeAnswers8 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    List (Bytes × State) × JointCall SRun :=
  let p := prelude ⟨s.publicInput,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
    d.available d.store
  let v := runAttempt3R ⟨s.publicInput,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
    d.available d.store (nonceId d.coins.1) s.helper s.padding s.encodeC2 s.maskSum
  (ereads3 s.publicInput H v.events,PVSim.ConsumerBridge.toCall s.publicInput s.history H
    p.trace.length ⟨v.coins,v.store,v.events,.Rejected .entropyZero⟩)

theorem threeAnswers8_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum) = threeAnswers8 H s d := causal_eval3 ..

def fourAnswers8 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    List (Bytes × State) × Result4 :=
  let p := threeAnswers8 H s d
  match prefixMaterial4 d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum with
  | none => (p.1,⟨p.2,none,none,.prefix⟩)
  | some m =>
      let tail := closedSuffix4 s.arith4 (s.arith4.columns (restrictMaterial4 m)) s.publicInput H p.2
        (sumAnswers8 s.arith4 (s.arith4.columns (restrictMaterial4 m)) m.semantic s.publicInput H)
      (p.1 ++ tail.1,tail.2)

theorem fourAnswers8_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum s.arith4) = fourAnswers8 H s d := by
  rw [honestCode4_eval,threeAnswers8_eval]
  unfold fourAnswers8 afterPrefix4
  split
  · simp_all [eval]
  · rw [suffixAnswers8_eval]
    simp_all only

def sixAnswers8 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    List (Bytes × State) × Result6 :=
  let p := fourAnswers8 H s d
  let tail := closedAfter6 s.arith5 d s.publicInput H s.helper s.padding s.encodeC2 s.maskSum p
  (p.1 ++ tail.1,tail.2)

theorem sixAnswers8_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum s.arith4 s.arith5) = sixAnswers8 H s d := by
  rw [honestCode6_closed,fourAnswers8_eval]
  rfl

def attemptAnswers8 {C D : Type} (H : Hash) (s : CallInputs7 C D) (k : Nat) (store : Store) :
    List (Bytes × State) × AttemptResult7 :=
  let d := attemptData7 s.data k store
  let r := sixAnswers8 H s d
  (r.1,finishAttempt7 s.pass d s.publicInput s.helper s.padding s.encodeC2 s.maskSum r.1 r.2)

theorem attemptAnswers8_eq {C D : Type} (H : Hash) (s : CallInputs7 C D) (k : Nat) (store : Store) :
    closedAttempt7 H s k store = attemptAnswers8 H s k store := by
  simp only [closedAttempt7,attemptAnswers8,sixAnswers8_eval]

def callAnswers8 {C D : Type} (H : Hash) (s : CallInputs7 C D) :
    Nat → Nat → Store → List (Bytes × State) × CallResult7
  | 0,_,store => ([],⟨store,.exhausted,[]⟩)
  | n+1,k,store =>
      let r := attemptAnswers8 H s k store
      match r.2.outcome with
      | .refused _ =>
          let tail := callAnswers8 H s n (k+1) r.2.store
          (r.1 ++ tail.1,prependAttempt7 k r.1 r.2 tail.2)
      | _ => (r.1,terminalCall7 k r.1 r.2)

theorem callAnswers8_eq {C D : Type} (H : Hash) (s : CallInputs7 C D) (fuel k : Nat) (store : Store) :
    closedCall7 H s fuel k store = callAnswers8 H s fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih => simp only [closedCall7,callAnswers8,attemptAnswers8_eq]; split <;> simp_all [ih]

/-- Whole call, closed answer expression, every oracle/history and all cuts.
The only recurrence beyond symbolic arithmetic/tree folds is bounded retry. -/
theorem honestCall_full_closed {C D : Type} (H : Hash) (s : CallInputs7 C D) (store : Store) :
    eval H (honestCall s store) = callAnswers8 H s 8 0 store := by
  rw [honestCall,callCode_eval,callAnswers8_eq]

#print axioms sumAnswers8_path
#print axioms suffixAnswers8_eval
#print axioms threeAnswers8_eval
#print axioms fourAnswers8_eval
#print axioms sixAnswers8_eval
#print axioms honestCall_full_closed
end PVSim.Causal
end
