import P6.Paths
import P6.Prior

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest
open Sound Sound.RO Sound.RO.Exchange
open scoped Classical

abbrev Tree := Fin 8 × Fin 3
abbrev Leaf := Fin N
abbrev Parent := Fin (N-1)
abbrev Vertex := Fin (2*N-1)
abbrev Label := Tree × (Unit ⊕ Leaf ⊕ Vertex)
abbrev Site := Tree × (Leaf ⊕ Leaf ⊕ Parent)

def tag (t : Tree) : UInt8 := if t.2 = 0 then 0x71 else if t.2 = 1 then 0xf1 else 0x72
def width (t : Tree) := if t.2 = 0 then 512 else 160
abbrev Payload := ∀ t : Tree, Leaf → Fin (width t) → UInt8

def left (j : Parent) : Vertex := ⟨2*j.val+1,by unfold N at *; omega⟩
def right (j : Parent) : Vertex := ⟨2*j.val+2,by unfold N at *; omega⟩
def base (j : Leaf) : Vertex := ⟨N-1+j.val,by unfold N at *; omega⟩

def pin (i : Site) : Label :=
  (i.1,match i.2 with
    | .inl _ => .inl ()
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr j) => .inr (.inr (left j)))

def output (i : Site) : Label :=
  (i.1,match i.2 with
    | .inl j => .inr (.inl j)
    | .inr (.inl j) => .inr (.inr (base j))
    | .inr (.inr j) => .inr (.inr ⟨j.val,by unfold N at *; omega⟩))

def key (x : Label → Digest) (p : Payload) (i : Site) : Bytes :=
  let d := x (pin i)
  match i.2 with
  | .inl j => octets d ++ le32 j
  | .inr (.inl j) => [0x10,tag i.1] ++ List.ofFn (p i.1 j) ++ octets d
  | .inr (.inr j) => branch d (x (i.1,.inr (.inr (right j))))

def field (k : Bytes) :=
  if k.length = 36 then digest k 0 else if k.length = 66 then digest k 2
  else digest k (k.length-32)

theorem recover (a b : Bytes) (d : Digest) :
    digest (a ++ octets d ++ b) a.length = d := by
  unfold digest
  apply (Equiv.eq_symm_apply _).mp
  funext i
  apply Fin.ext
  rw [List.append_assoc]
  have eq : (a ++ (octets d ++ b))[a.length+i.val]? = (octets d)[i.val]? := by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [octets])]
  simp only [eq,List.getElem?_eq_getElem (show i.val < (octets d).length by simp [octets]),Option.getD_some]
  simp only [octets,List.getElem_ofFn]
  exact UInt8.toNat_ofNat_of_lt' (Fin.isLt _)

theorem protects (x : Label → Digest) (p : Payload) (i : Site) :
    field (key x p i) = x (pin i) := by
  obtain ⟨t,j|j|j⟩ := i
  · let d := x (pin (t,.inl j))
    change field (octets d ++ le32 j) = d
    rw [field,if_pos (by simp [octets,le32])]
    exact recover [] _ _
  · let d := x (pin (t,.inr (.inl j)))
    let a := [0x10,tag t] ++ List.ofFn (p t j)
    change field (a ++ octets d) = d
    have l : 162 ≤ a.length := by
      have hl : (List.ofFn (p t j)).length = width t := List.length_ofFn
      simp only [a,List.length_append,List.length_cons,List.length_nil]
      rw [hl]
      unfold width
      split_ifs <;> omega
    have h : (a ++ octets d).length = a.length+32 := by simp [octets]
    rw [field,h,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
    simpa only [List.append_nil] using recover a [] d
  · let d := x (pin (t,.inr (.inr j)))
    let b := x (t,.inr (.inr (right j)))
    change field (branch d b) = d
    rw [field,show (branch d b).length = 66 by simp [branch,octets]]
    exact (pieces d b).1

theorem address {i j : Leaf} (h : le32 i = le32 j) : i = j := by
  simp [le32] at h
  have a := congrArg UInt8.toNat h.1
  have b := congrArg UInt8.toNat h.2.1
  have c := congrArg UInt8.toNat h.2.2.1
  change i.val % 256 = j.val % 256 at a
  change i.val/256 % 256 = j.val/256 % 256 at b
  change i.val/65536 % 256 = j.val/65536 % 256 at c
  apply Fin.ext
  unfold N at *
  omega

#print axioms recover
#print axioms protects
#print axioms address
end V2.ZK.Hybrid.Lazy.Forest
