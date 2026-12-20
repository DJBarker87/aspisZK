import Priv.P12.Bound
import Priv.P9.Allocation

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

/-- The only arithmetic data requested from the public reconstruction
are the base-field values at opened positions and the words in each row. -/
structure Fields where
  leaf : Fin 3 → Leaf → ℕ → M
  row : ℕ → ℕ → M

abbrev Reconstruct := Online.Input → Trial.Pool → Base M → V F 600 × V F 270 → Fields

def bundle (z : Trial.Pool) : Observer.Bundle :=
  fun _ => (0,0,z)

def tape (u : Rest) (z : Trial.Pool) := byQuery.symm (bundle z,u)

theorem challenged (u : Rest) (z : Trial.Pool) (i : Fin 8) :
    challenges (fun j => tape u z (hashAt (i,j))) = z := by
  have eq (y : AllWords) : challenges (fun j => y (hashAt (i,j))) = ((byQuery y).1 i).2.2 := rfl
  rw [eq,tape,Equiv.apply_symm_apply]
  rfl

variable (x : AllWords) (v : Fields)
def nodes : Log := fun j => some ([],x (slot j))

def tree (t : Tree) (b : Vertex) : Bytes :=
  match vertex.symm b with
  | .inl j => [0x10,tag t] ++ List.ofFn (fun k : Fin (width t) =>
      octet (v.leaf t.2 j (k.val/4)) k.val) ++ octets (x (treeSlot (t,.inl j)))
  | .inr j => branch (x (slot (.inl (t,left j)))) (x (slot (.inl (t,right j))))

theorem leafLength (t : Tree) (j : Leaf) :
    (tree x v t (vertex (.inl j))).length = 2 + width t + 32 := by
  rw [tree,Equiv.symm_apply_apply]
  simp only [List.length_append,List.length_ofFn,octets,List.length_cons,List.length_nil]

def rowWords (r n : ℕ) := (List.ofFn fun j : Fin n => le32 (v.row r j).val).flatten

def contents (i : Fin 8) (r n : ℕ) :=
  if r = 4 then octets (root (nodes x) i 1)
  else if r = 31 then List.replicate 40 0
  else if r = 33 then octets (root (nodes x) i 2) ++ rowWords v r 60
  else rowWords v r (n/4)

variable (e : Fin orderF ≃ F) (a : Online.Input)

def absorb (i : Fin 8) (j : Fin 245) : Option Bytes :=
  let y := replies (nodes x) i
  let s := stops e y
  let d := if h : j.val = 0 then root (nodes x) i 0 else
    y ⟨parentAt s j.val,(backwards s _ h).trans j.isLt⟩
  match operation s j.val with
  | .start => some (initialKey a.bytes ++ octets d)
  | .reseedAt => some (reseed ++ octets d)
  | .readAt tail => some (octets d ++ tail)
  | .absorb r => (shape r).map fun (tag,n) =>
      octets d ++ [0,(160+r).toUInt8] ++ tag ++ le32 n ++ contents x v i r n
  | .skip => none

def publicLog : Log
  | .inl (t,b) => some (tree x v t b,x (slot (.inl (t,b))))
  | .inr (i,j) => (absorb x v e a i j).map fun k => (k,x (hashAt (i,j)))

def assemble (read : Reconstruct) (a : Online.Input) : Renderer := fun u rs z b y =>
  let i := Fin.ofNat 8 rs.length
  let l := publicLog (tape u z) (read a z b y) e a
  conclude l i

#print axioms challenged
#print axioms leafLength
#print axioms publicLog
#print axioms assemble
end V2.ZK.Campaign.Seeded.Online.Wire
