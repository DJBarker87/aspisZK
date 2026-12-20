import HostOpenings

/- P4/Oracle, P5/Grammar, Packing, Reserve and Predecessor, P6/Route,
   P7/Indices, P9/History and P10/Clock. Only the stream counts enter
   the routing computation. I use the cardinality from card_f. -/
noncomputable section
open scoped Classical
namespace V2.Sound.RO
inductive Key (P : Type)
  | leaf (data : P)
  | parent (left right : Digest)
  | ask (stage : Test) (slot : ℕ) (payload : P) (prev root : Digest)
  | other (data : P)

abbrev orderF := p^5

namespace Exchange
def row (x : Bytes) := (x[33]?.getD 0).toNat - 160

def parse (x : Bytes) : Key Bytes :=
  if x = branch (digest x 2) (digest x 34) then .parent (digest x 2) (digest x 34)
  else if leaf x then .leaf x
  else if x.length = header.length + 2037 + 32 ∧ x.take header.length = header then
    .ask .copy 0 x 0 (digest x (header.length + 2037))
  else if x.length = 66 ∧ x.take 34 = reseed then .ask .copy 5 x (digest x 34) 0
  else if framed x (row x) then
    let i := stageOf (row x)
    .ask i.1 i.2 x (digest x 0)
      (if row x = 4 then digest x 39 else if row x = 33 then digest x 38 else 0)
  else if 33 ≤ x.length ∧ x.length ≤ 36 ∧ (x[32]? = some 1 ∨ x[32]? = some 2)
    then .ask .copy 6 x (digest x 0) 0
  else .other x

def width : Test → ℕ
  | .queries => 8
  | .ood => 16
  | _ => 1

/-- Count projection of P4/Schedule.v2. -/
def streamCount : Test → ℕ
  | .copy => 4
  | .equality | .masked => 10
  | .finalRounds => 6
  | .affineBatch => 58
  | .fold₀ | .fold₁ => 2
  | .ood => 3
  | _ => 1

abbrev Slot (_e : Fin orderF ≃ F) := Σ i, Fin (streamCount i) × Fin (width i)
abbrev Reservoir (e : Fin orderF ≃ F) (Q : ℕ) := Fin Q × Slot e

def position (r : ℕ) (suffix : Bytes) (scan : ℕ) : Option (ℕ × ℕ) :=
  match suffix with
  | [1] => if r = 34 then some (0,scan)
           else if r ≤ 3 then some (r,0)
           else if 5 ≤ r ∧ r ≤ 14 then some (r-5,0)
           else if 17 ≤ r ∧ r ≤ 26 then some (r-17,0)
           else if 50 ≤ r ∧ r ≤ 55 then some (r-50,0)
           else if r = 4 ∨ r = 15 ∨ r = 16 ∨ r = 31 ∨ r = 35 ∨ r = 49 then some (0,0)
           else none
  | [1,j] => if r = 32 ∨ r = 33 then some (j.toNat,0) else none
  | [1,j,k] => if r = 27 then some (j.toNat,k.toNat)
               else if r = 30 ∧ 1 ≤ j.toNat ∧ k.toNat < 2 then some (2*(j.toNat-1)+k.toNat,0)
               else none
  | _ => none

def slot (e : Fin orderF ≃ F) (r : ℕ) (suffix : Bytes) (scan : ℕ) : Option (Slot e) := do
  let (i,j) ← position r suffix scan
  let t := (stageOf r).1
  if h : i < streamCount t ∧ j < width t then some ⟨t,⟨i,h.1⟩,⟨j,h.2⟩⟩ else none

def producer (l : Trace) (d : Digest) : Option (ℕ × Bytes) :=
  match l with
  | [] => none
  | (x,y)::xs => producer xs d <|>
    if y = d ∧ ¬(33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)
    then some (xs.length,x) else none

/-- Only the prescribed sequence of empty records and single-byte
advances may draw from the first record's group. The copy group is
registered at the initial root, before the first empty absorption. -/
def back (l : Trace) (start : ℕ) : ℕ → ℕ → Bytes → Option ℕ
  | 0,i,x => do
    if ¬framed x start then none
    else if start = 0 then
      let (j,y) ← producer l (digest x 0)
      match parse y with
      | .ask .copy 0 _ _ _ => some j
      | _ => none
    else some i
  | n+1,_,x => do
    if ¬framed x (start+n+1) then none
    else
      let (_,a) ← producer l (digest x 0)
      if a.drop 32 ≠ [2] then none
      else
        let (j,y) ← producer l (digest a 0)
        back l start n j y

/-- Follow scan advances backwards. For prescribed empty records
two edges lead to the preceding absorption. -/
def locate (l : Trace) (d : Digest) (n : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => none
  | fuel+1 => do
    let (i,x) ← producer l d
    if x.drop 32 = [2] then locate l (digest x 0) (n+1) fuel
    else
      let r := row x
      if ¬framed x r ∨ (n ≠ 0 ∧ r ≠ 34) then none
      else if r ≤ 3 then return (← back l 0 r i x,r,n)
      else if 6 ≤ r ∧ r ≤ 14 then return (← back l 5 (r-5) i x,r,n)
      else some (i,r,n)

def previousState : Key Bytes → Option Digest
  | .ask .copy 0 _ _ _ => none
  | .ask _ _ _ d _ => some d
  | _ => none

variable {Q : ℕ}
def beforeRead (t : Trace) (i : Fin Q) := t.drop (Q-i.val)

def route (e : Fin orderF ≃ F) (t : Trace) (i : Fin Q) : Option (Reservoir e Q) := do
  let (x,_) ← entry t i
  let (j,r,n) ← locate (beforeRead t i) (digest x 0) 0 8
  let k ← slot e r (x.drop 32) n
  if hj : j < i.val then some (⟨j,hj.trans i.isLt⟩,k) else none

def assignment (e : Fin orderF ≃ F) (t : Trace) (i : Fin Q) :=
  if ∃ j, j < i ∧ route e t j = route e t i then none else route e t i

namespace Strict
def output (t : Exchange.Trace) (i : Fin Q) := ((entry t i).getD ([],0)).2
def key (t : Exchange.Trace) (i : Fin Q) := parse (input t i)

/-- Indices refer to original state producers, including short advances. -/
def producerAt (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q) :=
  (∀ j, j < i → input t j ≠ input t i) ∧
  (beforeRead t i).lookup (input t i) = none ∧ assignment e t i = none

namespace Sequential
def arity : Test → ℕ
  | .masked => 10
  | .finalRounds => 6
  | _ => 1

def label (i : Test) (k : ℕ) : Key Bytes → Bool
  | .ask j n _ _ _ => decide (j = i ∧ n = k)
  | _ => false

end Sequential
namespace Run
open Sequential
variable (e : Fin orderF ≃ F) (t : Exchange.Trace)
def tick (i : Test) (k : ℕ) := 10*i.ctorIdx+k+1

inductive Steps : ℕ → List (Fin Q) → Prop where
  | nil : Steps 0 []
  | push {c d : ℕ} {l : List (Fin Q)} (a : Fin Q)
      (pre : Steps c l) (prod : producerAt e t a)
      (link : previousState (key t a) = l.head?.map (output t))
      (time : c ≤ d) (stamp : ∀ i k, k < arity i → label i k (key t a) →
        c < tick i k ∧ tick i k ≤ d) : Steps d (a::l)

variable {e} {l : List (Fin Q)}
def findSlot (i : Test) (k : ℕ) : List (Fin Q) → Option (SlotRecord Q)
  | [] => none
  | a::l =>
    match key t a with
    | .ask j n data d r =>
      if i = j ∧ k = n ∧ data = input t a then some ⟨a,d,r,l⟩ else findSlot i k l
    | _ => findSlot i k l

structure Recorded (e : Fin orderF ≃ F) (l : List (Fin Q)) : Prop where
  clock : ∃ c, Steps e t c l
  capacity : l.length ≤ 246
  complete : ∀ i k, k < arity i → (findSlot t i k l).isSome

variable {t}
def script (h : Recorded t e l) : Script Q :=
  fun i k => (findSlot t i k l).getD ((findSlot t .copy 0 l).get (h.complete _ _ (by decide)))

#print axioms Recorded
#print axioms script
end Run
end Strict
end Exchange
end V2.Sound.RO
end
