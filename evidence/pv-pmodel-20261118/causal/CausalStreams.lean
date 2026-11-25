import CausalCore

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude

def zero : State := fun _ => 0
def answerAt (vs : List State) (i : Nat) : State := vs[i]?.getD zero

def nextCode (source : Bool) (seed : State) (s : Cursor) :
    Program Bytes State (Nat × Cursor × Trace) :=
  if s.word = 8 then
    let f := ExtraFrame.expand source seed s.counter
    askAll [f.address] fun vs =>
      let block := answerAt vs 0
      .done (candidate block 0,⟨(s.counter+1) % 2^64,block,1⟩,[f])
  else .done (candidate s.block s.word,{s with word := s.word+1},[])

theorem nextCode_eval (H : Hash) (source : Bool) (seed : State) (s : Cursor) :
    eval H (nextCode source seed s) =
      (reads H (next H source seed s).2.2,next H source seed s) := by
  simp only [nextCode,next]
  split <;> simp [askAll_eval,eval,answerAt,reads,answer]

def sampleCode (source : Bool) (seed : State) : Nat → Cursor → Program Bytes State Sample
  | 0,s => .done ⟨none,s,[]⟩
  | k+1,s => bind (nextCode source seed s) fun z =>
      if z.1 < modulus then .done ⟨some z.1,z.2.1,z.2.2⟩ else
        bind (sampleCode source seed k z.2.1) fun r =>
          .done ⟨r.value,r.cursor,z.2.2 ++ r.trace⟩

theorem sampleCode_eval (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor) :
    eval H (sampleCode source seed k s) =
      (reads H (sample H source seed k s).trace,sample H source seed k s) := by
  induction k generalizing s with
  | zero => simp [sampleCode,sample,eval,reads]
  | succ k ih =>
    simp only [sampleCode,eval_bind,nextCode_eval,sample]
    split <;> simp [eval_bind,ih,eval,reads,List.map_append]

def streamCode (source : Bool) (seed : State) : Nat → Cursor → Program Bytes State StreamResult
  | 0,s => .done ⟨some [],s,[]⟩
  | n+1,s => bind (sampleCode source seed 16 s) fun a =>
      match a.value with
      | none => .done ⟨none,a.cursor,a.trace⟩
      | some v => bind (streamCode source seed n a.cursor) fun r =>
          .done ⟨r.value.map (v :: ·),r.cursor,a.trace ++ r.trace⟩

theorem streamCode_eval (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor) :
    eval H (streamCode source seed n s) =
      (reads H (stream H source seed n s).trace,stream H source seed n s) := by
  induction n generalizing s with
  | zero => simp [streamCode,stream,eval,reads]
  | succ n ih =>
    simp only [streamCode,eval_bind,sampleCode_eval,stream]
    cases hv : (sample H source seed 16 s).value <;>
      simp [hv,eval_bind,ih,eval,reads,List.map_append]

/-- Record actual answers, without changing the asks or reading a history table. -/
def record {O : Type} : Program Bytes State O → Program Bytes State (List (Bytes × State) × O)
  | .done o => .done ([],o)
  | .ask a k => .ask a fun v => bind (record (k v)) fun r => .done ((a,v)::r.1,r.2)

theorem record_eval {O : Type} (H : Hash) (p : Program Bytes State O) :
    eval H (record p) = ((eval H p).1,eval H p) := by
  induction p with
  | done o => rfl
  | ask a k ih => simp [record,eval_bind,eval,ih]

#print axioms nextCode_eval
#print axioms sampleCode_eval
#print axioms streamCode_eval
#print axioms record_eval
end PVSim.Causal
end
