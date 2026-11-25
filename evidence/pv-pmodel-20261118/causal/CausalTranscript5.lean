import CausalArith5

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude

/-- Opening frames have no semantic record tag. r1_wire.row_shape ends at
26; rows 27--32 use Transcript.absorb directly. Default features select P3.
The start is a fresh hash bound to the received semantic state, not resume. -/
inductive OpeningFrame5 where
  | start (variant : Fin 256) (semanticState : State)
  | absorb (before : State) (row : Nat) (payload : Bytes)
  | squeeze (before : State)
  | advance (before : State)

def OpeningFrame5.address : OpeningFrame5 → Bytes
  | .start v s => ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v] ++ bytes s
  | .absorb s r p => bytes s ++ [0,⟨(0xa0+r)%256,by omega⟩] ++ le p.length 4 ++ p
  | .squeeze s => bytes s ++ [1]
  | .advance s => bytes s ++ [2]

structure Block5 where
  before : State
  row : Nat
  payload : Bytes
  absorbed : State
  squeezed : State
  advanced : State

def Block5.reads (b : Block5) : List (Bytes × State) :=
  [((OpeningFrame5.absorb b.before b.row b.payload).address,b.absorbed),
   ((OpeningFrame5.squeeze b.absorbed).address,b.squeezed),
   ((OpeningFrame5.advance b.absorbed).address,b.advanced)]

def blockCode5 (s : State) (r : Nat) (p : Bytes) : Program Bytes State Block5 :=
  .ask (OpeningFrame5.absorb s r p).address fun u =>
  .ask (OpeningFrame5.squeeze u).address fun v =>
  .ask (OpeningFrame5.advance u).address fun w => .done ⟨s,r,p,u,v,w⟩

def blockAnswers5 (H : Hash) (s : State) (r : Nat) (p : Bytes) : Block5 :=
  let u := H (OpeningFrame5.absorb s r p).address
  ⟨s,r,p,u,H (OpeningFrame5.squeeze u).address,H (OpeningFrame5.advance u).address⟩

theorem blockCode5_eval (H : Hash) (s : State) (r : Nat) (p : Bytes) :
    eval H (blockCode5 s r p) = let b := blockAnswers5 H s r p; (b.reads,b) := by rfl

structure Pair5 where
  before : State
  squeezed : State
  advanced : State

def Pair5.reads (p : Pair5) : List (Bytes × State) :=
  [((OpeningFrame5.squeeze p.before).address,p.squeezed),
   ((OpeningFrame5.advance p.before).address,p.advanced)]

def pairsCode5 : Nat → State → Program Bytes State (List Pair5)
  | 0,_ => .done []
  | n+1,s => .ask (OpeningFrame5.squeeze s).address fun u =>
      .ask (OpeningFrame5.advance s).address fun v =>
      bind (pairsCode5 n v) fun ps => .done (⟨s,u,v⟩::ps)

def pairsAnswers5 (H : Hash) : Nat → State → List Pair5
  | 0,_ => []
  | n+1,s => let u := H (OpeningFrame5.squeeze s).address
             let v := H (OpeningFrame5.advance s).address
             ⟨s,u,v⟩ :: pairsAnswers5 H n v

theorem pairsCode5_eval (H : Hash) (n : Nat) (s : State) :
    eval H (pairsCode5 n s) =
      ((pairsAnswers5 H n s).flatMap Pair5.reads,pairsAnswers5 H n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [pairsCode5,pairsAnswers5,eval,eval_bind,ih,Pair5.reads]

theorem pairsAnswers5_length (H : Hash) (n : Nat) (s : State) :
    (pairsAnswers5 H n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [pairsAnswers5,ih]

theorem pairsReads5_length (ps : List Pair5) :
    (ps.flatMap Pair5.reads).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Pair5.reads,ih]; omega

/-- Eight little-endian u32 words per received answer, masked to 18 bits. -/
def queryWords5 (s : State) : List Nat := (List.range 8).map fun i =>
  (Semantic.rank s / 2^(32*i)) % 2^18

/-- The pre-word stop test matters: a 22nd distinct value at a block boundary
selects the NEXT block's advance (except at the final block). -/
def scanWords5 : List Nat → List Nat → List Nat × Bool
  | [],qs => (qs,false)
  | w::ws,qs => if qs.length = 22 then (qs,true) else
      scanWords5 ws (if w ∈ qs then qs else qs ++ [w])

inductive QueryOutcome5 where
  | accepted (positions : List Nat) (selectedState : State)
  | exhausted (positions : List Nat)

def scanPairs5 : List Pair5 → List Nat → State → QueryOutcome5
  | [],qs,last => if qs.length = 22 then .accepted qs last else .exhausted qs
  | p::ps,qs,_ =>
      let v := scanWords5 (queryWords5 p.squeezed) qs
      if v.2 then .accepted v.1 p.advanced else scanPairs5 ps v.1 p.advanced

structure QueryReceipt5 where
  before : State
  payload : Bytes
  absorbed : State
  pairs : List Pair5

def QueryReceipt5.reads (q : QueryReceipt5) : List (Bytes × State) :=
  ((OpeningFrame5.absorb q.before 31 q.payload).address,q.absorbed)::
    q.pairs.flatMap Pair5.reads

def QueryReceipt5.outcome (q : QueryReceipt5) : QueryOutcome5 :=
  scanPairs5 q.pairs [] q.absorbed

def queryCode5 (s : State) (p : Bytes) : Program Bytes State QueryReceipt5 :=
  .ask (OpeningFrame5.absorb s 31 p).address fun u =>
  bind (pairsCode5 8 u) fun ps => .done ⟨s,p,u,ps⟩

def queryAnswers5 (H : Hash) (s : State) (p : Bytes) : QueryReceipt5 :=
  let u := H (OpeningFrame5.absorb s 31 p).address
  ⟨s,p,u,pairsAnswers5 H 8 u⟩

theorem queryCode5_eval (H : Hash) (s : State) (p : Bytes) :
    eval H (queryCode5 s p) = let q := queryAnswers5 H s p; (q.reads,q) := by
  simp [queryCode5,queryAnswers5,eval,eval_bind,pairsCode5_eval,QueryReceipt5.reads]

theorem queryCode5_readback (H : Hash) (s : State) (p : Bytes) :
    let q := (eval H (queryCode5 s p)).2
    q.outcome = scanPairs5 (pairsAnswers5 H 8 q.absorbed) [] q.absorbed := by
  simp [queryCode5_eval,QueryReceipt5.outcome,queryAnswers5]

theorem queryCode5_slots (H : Hash) (s : State) (p : Bytes) :
    (eval H (queryCode5 s p)).1.length = 17 := by
  simp only [queryCode5_eval,queryAnswers5,QueryReceipt5.reads,List.length_cons,
    pairsReads5_length,pairsAnswers5_length]

#print axioms blockCode5_eval
#print axioms pairsCode5_eval
#print axioms queryCode5_eval
#print axioms queryCode5_readback
#print axioms queryCode5_slots
end PVSim.Causal
end
