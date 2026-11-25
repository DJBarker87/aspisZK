import CausalSlots3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin

abbrev Q4 := Semantic.Q
abbrev FixedBytes4 (n : Nat) := {b : Bytes // b.length = n}
abbrev Values4 (n : Nat) := Fin n → Q4
abbrev Circle4 := Q4 × Q4

/-- Data owned by this attempt. No oracle or history is an operand. -/
structure Material4 where
  publicInput : Public
  variant : Fin 256
  witness : Witness
  ready : Ready
  semantic : Semantic.Success

def restrictMaterial4 (m : Material4) : Material4 :=
  {m with ready := restrictReady m.ready}

/-- Pure arithmetic interfaces, not propositions or correctness contracts.
Columns is a data type supplied by the arithmetic implementation. Prefix
challenges and the restricted material are the only inputs to its constructor.
The encoders return payloads; the five-byte record header is constructed below. -/
structure Arith4 (Columns : Type) where
  columns : Material4 → Columns
  initial : Columns → Semantic.Success → Q4
  roundValues : Columns → List Q4 → Nat → Values4 28
  interpolate : Values4 28 → Values4 28
  boundaryOk : Values4 28 → Q4 → Bool
  evalPolynomial : Values4 28 → Q4 → Q4
  terminalOk : Columns → Semantic.Success → List Q4 → Q4 → Bool
  extraMaskOk : Nat → List Q4 → Bool
  claimsRecord : Columns → List Q4 → Values4 116
  endpointRecord : Columns → Circle4 → Values4 29
  encodeRound : Values4 28 → FixedBytes4 896
  encodeClaims : Values4 116 → FixedBytes4 3712
  encodeEndpoint : Values4 29 → FixedBytes4 928

/-- Literal record header, also included by OwnFrame.semantic. -/
def framed4 (tag : Fin 256) (p : Bytes) : Bytes := tag :: le p.length 4 ++ p

/-- The field tower used by the source: i²=-1, u²=2+i. Inversion is
specified algebraically by exponentiation; no concrete field term is reduced
in the evaluation proofs. This is not an arithmetic source-refinement claim. -/
abbrev F4 := Fin 2147483647
def f4 (n : Nat) : F4 := ⟨n % 2147483647,Nat.mod_lt _ (by omega)⟩
def fa4 (a b : F4) : F4 := f4 (a.val+b.val)
def fn4 (a : F4) : F4 := f4 (2147483647-a.val)
def fm4 (a b : F4) : F4 := f4 (a.val*b.val)
def fs4 (a b : F4) : F4 := fa4 a (fn4 b)
abbrev C4 := F4 × F4
def ca4 (a b : C4) : C4 := (fa4 a.1 b.1,fa4 a.2 b.2)
def cn4 (a : C4) : C4 := (fn4 a.1,fn4 a.2)
def cm4 (a b : C4) : C4 :=
  (fs4 (fm4 a.1 b.1) (fm4 a.2 b.2),fa4 (fm4 a.1 b.2) (fm4 a.2 b.1))
def qa4 := Semantic.add
def qn4 (a : Q4) : Q4 := fun i => fn4 (a i)
def qs4 (a b : Q4) : Q4 := qa4 a (qn4 b)
def qone4 : Q4 := fun i => if i.val = 0 then 1 else 0
def qm4 (a b : Q4) : Q4 :=
  let a0 := (a 0,a 1); let a1 := (a 2,a 3)
  let b0 := (b 0,b 1); let b1 := (b 2,b 3)
  let c0 := ca4 (cm4 a0 b0) (cm4 (2,1) (cm4 a1 b1))
  let c1 := ca4 (cm4 a0 b1) (cm4 a1 b0)
  fun i => match i.val with | 0 => c0.1 | 1 => c0.2 | 2 => c1.1 | _ => c1.2

def qpow4 (q : Q4) : Nat → Q4
  | 0 => qone4
  | n+1 => qm4 (qpow4 q n) q

def circleMap4 (t : Q4) : Circle4 :=
  let sq := qm4 t t
  let inv := qpow4 (qa4 qone4 sq) (2147483647^4-2)
  (qm4 (qs4 qone4 sq) inv,qm4 (qa4 t t) inv)

def fallbackParameter4 (second : Bool) : Q4 := fun i =>
  if i.val = 2 then 1 else if i.val = 0 ∧ second = true then 1 else 0

/-- One-block reference sampler, including BOTH rejection reasons. No retry
or additional oracle read occurs. Fallback itself has the source's total
(1,0) last resort should its fixed parameter fail. -/
def circleTry4 (t : Q4) : Option Circle4 :=
  if decide (qa4 qone4 (qm4 t t) = Semantic.zero) then none else
  if decide (t 2 = 0 ∧ t 3 = 0) then none else some (circleMap4 t)

def circleSample4 (second : Bool) (answer : State) : Circle4 :=
  (circleTry4 (Semantic.sample answer)).getD
    ((circleTry4 (fallbackParameter4 second)).getD (qone4,Semantic.zero))

/-- A row receipt contains only the entry state, its published payload and
three received answers. These formulas give every address explicitly. -/
structure Row4 where
  before : State
  row : Nat
  tag : Fin 256
  payload : Bytes
  absorbed : State
  squeezed : State
  advanced : State

def Row4.reads (z : Row4) (x : Public) : List (Bytes × State) :=
  [(frameAddress x (.semantic z.before z.row z.tag z.payload),z.absorbed),
   (frameAddress x (.challenge z.absorbed),z.squeezed),
   (frameAddress x (.advance z.absorbed),z.advanced)]

def Row4.challenge (z : Row4) : Q4 := Semantic.sample z.squeezed

def rowCode4 (x : Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    Program Bytes State Row4 :=
  .ask (frameAddress x (.semantic s row tag p)) fun a =>
  .ask (frameAddress x (.challenge a)) fun b =>
  .ask (frameAddress x (.advance a)) fun c => .done ⟨s,row,tag,p,a,b,c⟩

/-- This function only names the three answers used in the eval equation;
it is not a separate execution model. -/
def rowAnswers4 (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256)
    (p : Bytes) : Row4 :=
  let a := H (frameAddress x (.semantic s row tag p))
  ⟨s,row,tag,p,a,H (frameAddress x (.challenge a)),H (frameAddress x (.advance a))⟩

theorem rowCode4_eval (x : Public) (H : Hash) (s : State) (r : Nat) (t : Fin 256)
    (p : Bytes) : eval H (rowCode4 x s r t p) =
      let z := rowAnswers4 x H s r t p
      (z.reads x,z) := by rfl

theorem rowCode4_readback (x : Public) (H : Hash) (s : State) (r : Nat)
    (t : Fin 256) (p : Bytes) :
    (eval H (rowCode4 x s r t p)).2.challenge =
      Semantic.sample (H (frameAddress x (.challenge
        (H (frameAddress x (.semantic s r t p)))))) := by rfl

#print axioms rowCode4_eval
#print axioms rowCode4_readback
end PVSim.Causal
end
