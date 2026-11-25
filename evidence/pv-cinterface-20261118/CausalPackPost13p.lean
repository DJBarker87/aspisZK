import CausalPackData13p

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

/-- n answers have ALREADY been received. Boundary r is before row15+r;
terminal is before row25; equality is after row26; exhaustion after all eight
scanner pairs, before rho. Arithmetic preparation is after rho. -/
def replayError13p (a : ArithFinal13p) (x : Public) (p : Publication)
    (n : Nat) (vs : List State) : Option PackError13p :=
  if n = 0 then
    if !shape13p p then some .shape13p else
    if !canonicalPublication13p p then some .canonical13p else
    if !a.allocation13p x p then some .semanticAllocation13p else
    if !a.public13p x p then some .publicInput13p else none
  else if 46 ≤ n ∧ n ≤ 73 ∧ (n-46)%3 = 0 then
    if a.boundary13p x p vs ((n-46)/3) then none
    else some (.semanticBoundary13p ((n-46)/3))
  else if n = 76 then
    match a.terminal13p x p vs with
    | none => some .publicInput13p
    | some false => some .semanticTerminal13p
    | some true => none
  else if n = 82 then
    if circleSample4 false (vs[77]?.getD zero) =
      circleSample4 true (vs[80]?.getD zero) then some .equalCirclePoints13p else none
  else if n = 112 then
    match (scanner10 ⟨p,vs⟩).outcome with
    | .exhausted _ => some .queryExhausted13p
    | .accepted _ _ => none
  else if n = 115 then
    if !a.prepared13p x p vs then some .preparedClaim13p else
    if !a.geometry13p x p vs then some .geometry13p else
    if !a.foldSums13p x p vs then some .foldSums13p else
    if !a.relationView13p p then some .relationView13p else
    if !a.relationBoundary13p x p vs 0 then some (.relationBoundary13p 0) else
    if !a.relationBoundary13p x p vs 1 then some (.relationBoundary13p 1) else
    if !a.weights13p x p vs then some .weights13p else
    if !a.accumulator13p x p then some .accumulatorAllocation13p else
    if !a.pending13p x p then some .pendingAllocation13p else none
  else none

/-- Exactly transcriptReads10's grammar. Only already received entries are
supplied. The semantic row tags, opening start, scanner's selected advance
and rho predecessor are reconstructed by those definitions. -/
def replayAddress13p (x : Public) (p : Publication) (n : Nat) (vs : List State) : Bytes :=
  ((transcriptReads10 x ⟨p,vs⟩)[n]?).map Prod.fst |>.getD []

def replayCode13p (a : ArithFinal13p) (x : Public) (p : Publication) :
    Nat → Nat → List State → Program Bytes State (Except PackError13p (List State))
  | fuel,n,vs =>
    match replayError13p a x p n vs with
    | some why => .done (.error why)
    | none => match fuel with
      | 0 => .done (.ok vs)
      | k+1 => .ask (replayAddress13p x p n vs) fun v =>
        replayCode13p a x p k (n+1) (vs ++ [v])

def closedReplay13p (a : ArithFinal13p) (x : Public) (p : Publication) (H : Hash) :
    Nat → Nat → List State → List (Bytes × State) × Except PackError13p (List State)
  | fuel,n,vs =>
    match replayError13p a x p n vs with
    | some why => ([],.error why)
    | none => match fuel with
      | 0 => ([],.ok vs)
      | k+1 => let addr := replayAddress13p x p n vs
        let tail := closedReplay13p a x p H k (n+1) (vs ++ [H addr])
        ((addr,H addr)::tail.1,tail.2)

theorem replayCode13p_eval (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (fuel n : Nat) (vs : List State) :
    eval H (replayCode13p a x p fuel n vs) = closedReplay13p a x p H fuel n vs := by
  induction fuel generalizing n vs with
  | zero => simp only [replayCode13p,closedReplay13p]; split <;> rfl
  | succ k ih =>
    simp only [replayCode13p,closedReplay13p]
    split
    · rfl
    · simp only [eval,ih]

structure RoundsReceipt13p (n : Nat) where
  pairs13p : List Pair13p
  length13p : pairs13p.length = n
  blocks13p : List Block5

def roundCode13p (a : ArithFinal13p) : (n : Nat) → Nat → State → List E5 → List E5 →
    Program Bytes State (RoundsReceipt13p n)
  | 0,_,_,_,_ => .done ⟨[],rfl,[]⟩
  | n+1,row,s,f,u =>
    let pair := a.emit13p f u
    bind (blockCode5 s row (claimsPayload13p pair)) fun b =>
    bind (roundCode13p a n (row+1) b.advanced
      (a.fold13p f (Semantic.sample b.squeezed))
      (a.fold13p u (Semantic.sample b.squeezed))) fun tail =>
    .done ⟨pair::tail.pairs13p,by simp [tail.length13p],b::tail.blocks13p⟩

def closedRounds13p (a : ArithFinal13p) (H : Hash) :
    (n : Nat) → Nat → State → List E5 → List E5 → RoundsReceipt13p n
  | 0,_,_,_,_ => ⟨[],rfl,[]⟩
  | n+1,row,s,f,u =>
    let pair := a.emit13p f u
    let b := blockAnswers5 H s row (claimsPayload13p pair)
    let tail := closedRounds13p a H n (row+1) b.advanced
      (a.fold13p f (Semantic.sample b.squeezed))
      (a.fold13p u (Semantic.sample b.squeezed))
    ⟨pair::tail.pairs13p,by simp [tail.length13p],b::tail.blocks13p⟩

theorem roundCode13p_eval (a : ArithFinal13p) (H : Hash) (n row : Nat)
    (s : State) (f u : List E5) :
    eval H (roundCode13p a n row s f u) =
      let r := closedRounds13p a H n row s f u; (r.blocks13p.flatMap Block5.reads,r) := by
  induction n generalizing row s f u with
  | zero => rfl
  | succ n ih => simp [roundCode13p,closedRounds13p,eval_bind,blockCode5_eval,ih,eval]

theorem closedRounds13p_count (a : ArithFinal13p) (H : Hash) (n row : Nat)
    (s : State) (f u : List E5) :
    ((closedRounds13p a H n row s f u).blocks13p.flatMap Block5.reads).length = 3*n := by
  induction n generalizing row s f u with
  | zero => rfl
  | succ n ih => simp [closedRounds13p,Block5.reads,ih]; omega

def finalCode13p (a : ArithFinal13p) (x : Public) (p : Publication) (vs : List State) :
    Program Bytes State Certificate13p :=
  let v := a.vectors13p x p vs
  bind (blockCode5 (vs[114]?.getD zero) 33 (claimsPayload13p v.claims13p)) fun b =>
  bind (roundCode13p a 6 34 b.advanced (List.ofFn v.f13p)
    (a.combine13p v.W13p v.w13p (Semantic.sample b.squeezed))) fun r =>
  .done ⟨r.pairs13p,r.length13p⟩

def closedFinal13p (a : ArithFinal13p) (x : Public) (p : Publication) (vs : List State)
    (H : Hash) : List (Bytes × State) × Certificate13p :=
  let v := a.vectors13p x p vs
  let b := blockAnswers5 H (vs[114]?.getD zero) 33 (claimsPayload13p v.claims13p)
  let r := closedRounds13p a H 6 34 b.advanced (List.ofFn v.f13p)
    (a.combine13p v.W13p v.w13p (Semantic.sample b.squeezed))
  (b.reads ++ r.blocks13p.flatMap Block5.reads,⟨r.pairs13p,r.length13p⟩)

theorem finalCode13p_eval (a : ArithFinal13p) (x : Public) (p : Publication)
    (vs : List State) (H : Hash) :
    eval H (finalCode13p a x p vs) = closedFinal13p a x p vs H := by
  simp [finalCode13p,closedFinal13p,eval_bind,blockCode5_eval,roundCode13p_eval,eval]

theorem finalCode13p_count (a : ArithFinal13p) (x : Public) (p : Publication)
    (vs : List State) (H : Hash) : (closedFinal13p a x p vs H).1.length = 21 := by
  simp only [closedFinal13p,List.length_append,closedRounds13p_count,Block5.reads]
  rfl

/-- A separate PUBLIC post-processor. Fixed arithmetic parameters are the
only parameters beyond x,p; in particular no CallInputs7/material/seed/store.
Public verifier self-check is a FURTHER post-processor, outside this program. -/
def packPost13p (a : ArithFinal13p) (x : Public) (p : Publication) :
    Program Bytes State PackResult13p :=
  bind (replayCode13p a x p 115 0 []) fun replay =>
  match replay with
  | .error why => .done (.error13p why)
  | .ok vs => bind (finalCode13p a x p vs) fun cert =>
    .done (match mergedSlots13p p with
      | .error why => .error13p why
      | .ok slots => .packed13p cert slots)

def closedPack13p (a : ArithFinal13p) (x : Public) (p : Publication) (H : Hash) :
    List (Bytes × State) × PackResult13p :=
  let replay := closedReplay13p a x p H 115 0 []
  match replay.2 with
  | .error why => (replay.1,.error13p why)
  | .ok vs => let fin := closedFinal13p a x p vs H
    (replay.1 ++ fin.1,match mergedSlots13p p with
      | .error why => .error13p why
      | .ok slots => .packed13p fin.2 slots)

theorem packPost13p_eval (a : ArithFinal13p) (x : Public) (p : Publication) (H : Hash) :
    eval H (packPost13p a x p) = closedPack13p a x p H := by
  simp only [packPost13p,closedPack13p,eval_bind,replayCode13p_eval]
  cases (closedReplay13p a x p H 115 0 []).2 <;>
    simp [eval,eval_bind,finalCode13p_eval]

#print axioms replayCode13p_eval
#print axioms roundCode13p_eval
#print axioms finalCode13p_eval
#print axioms packPost13p_eval
end PVSim.Causal
end
