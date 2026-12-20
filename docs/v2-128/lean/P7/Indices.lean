import P6.Squeeze
import P6.Payload

noncomputable section
namespace V2.Sound.RO.Exchange.Strict
open IOP
open scoped Classical V2.Sound.Concrete

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
local notation "X" => Raw (v2 e)
variable {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)

def input (t : Exchange.Trace) (i : Fin Q) := ((entry t i).getD ([],0)).1
def output (t : Exchange.Trace) (i : Fin Q) := ((entry t i).getD ([],0)).2
def key (t : Exchange.Trace) (i : Fin Q) := parse (input t i)

/-- Indices refer to original state producers, including short advances. -/
def producerAt (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q) :=
  (∀ j, j < i → input t j ≠ input t i) ∧
  (beforeRead t i).lookup (input t i) = none ∧ assignment e t i = none

def cellAt (i : Fin Q) : Cell X :=
  ⟨logAt (fun _ j => parse (keyAt u v.offers j)) v.calls i.val,key t i,v.calls i⟩

include v in
theorem requestAt (i : Fin Q) : input t i = keyAt u v.offers i := by
  obtain ⟨y,h,_⟩ := records v i
  rw [input,h]; rfl

theorem record {i : Fin Q} (p : producerAt e t i) :
    At l (cellAt v i).pre (key t i) (v.calls i) ∧ output t i = (v.calls i).1 := by
  constructor
  · have h := first (fun _ j => parse (keyAt u v.offers j)) v.calls i (by
      intro j lt eq
      exact p.1 j lt (by rw [requestAt v,requestAt v]; exact distinct eq))
    unfold key; rw [requestAt v]
    unfold keyAt at h
    rw [v.groupedLog] at h
    exact h
  · obtain ⟨y,h,a⟩ := records v i
    have empty := p.2.1
    have free := p.2.2
    rw [requestAt v] at empty
    rw [assignedAt v,reserved] at free
    rw [output,h]
    change y = _
    rw [a,empty,Option.getD_none,v.link,free]
    rfl

def chain (e : Fin orderF ≃ F) (t : Exchange.Trace) : Key Bytes → List (Fin Q) → Prop
  | k,[] => previousState k = none
  | k,i::is => producerAt e t i ∧ previousState k = some (output t i) ∧
      output t i ∈ refs k ∧ chain e t (key t i) is

theorem linked {k : Key Bytes} {is : List (Fin Q)} (h : chain e t k is) :
    Linked l k (is.map (cellAt v)) := by
  induction is generalizing k with
  | nil => exact .start h
  | cons i is ih =>
    obtain ⟨p,s,m,c⟩ := h
    obtain ⟨a,b⟩ := record v p
    rw [b] at s m
    exact .step s m a (ih c)

structure SlotRecord (Q : ℕ) where
  pos : Fin Q
  prev : Digest
  root : Digest
  path : List (Fin Q)

abbrev Script (Q : ℕ) := Test → ℕ → SlotRecord Q

def framedAt (e : Fin orderF ≃ F) (t : Exchange.Trace) (a : SlotRecord Q) (i : Test) (j : ℕ) :=
  producerAt e t a.pos ∧ key t a.pos = .ask i j (input t a.pos) a.prev a.root ∧
  chain e t (key t a.pos) a.path ∧ a.path.length < 246

def call (a : SlotRecord Q) : Absorption X :=
  ⟨(cellAt v a.pos).pre,a.path.map (cellAt v),input t a.pos,a.prev,a.root,v.calls a.pos⟩

def tree (a : SlotRecord Q) : Root Bytes X :=
  ⟨(cellAt v a.pos).pre,a.prev,a.root,input t a.pos,v.calls a.pos⟩

theorem present {a : SlotRecord Q} {i : Test} {j : ℕ} (h : framedAt e t a i j) :
    Present l (call v a) i j := by
  have c := linked v h.2.2.1
  have g := (record v h.1).1
  rw [h.2.1] at c g
  exact ⟨h.2.1,g,c,by simpa only [call,List.length_map] using h.2.2.2⟩

def select (t : Exchange.Trace) (i : Test) (is : List (Fin Q)) :=
  is.find? fun j => match key t j with
    | .ask k 0 _ _ _ => decide (i = k)
    | _ => false

theorem selected (i : Test) (is : List (Fin Q)) :
    recordedAt i (is.map (cellAt v)) = (select t i is).map (cellAt v) := by
  unfold recordedAt select
  rw [List.find?_map]
  rfl

theorem earlier {i : Test} {a b : SlotRecord Q} (h : framedAt e t b i 0)
    (eq : select t i a.path = some b.pos) :
    recordedAt i (call v a).path = some (rootCell (tree v b) i) := by
  rw [call,selected v,eq,Option.map_some]
  simp only [cellAt,h.2.1,tree,rootCell]

#print axioms record
#print axioms linked
#print axioms present
#print axioms selected
#print axioms earlier
end V2.Sound.RO.Exchange.Strict
