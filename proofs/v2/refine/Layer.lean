import Missing
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

abbrev Layer := ℕ → Digest

def slotBytes (nodes : Slots) (b : Bool) := bytes (if b then nodes.2.val else nodes.1.val)

def FitsLayer (xs : List Cell) (b : Bool) (f : Layer) :=
  ∀ x ∈ xs, f x.key.val = lane x b

def gapsAt (xs : List Cell) (f : Layer) := (gaps xs).flatMap fun i => octets (f i)

def joins (f : Layer) (i : ℕ) := branch (f (2*i)) (f (2*i+1))

def patchLayer (f : Layer) (i : ℕ) (a b : Digest) : Layer :=
  fun j => if j / 2 = i / 2 then if j = i then a else b else f j

theorem patch_tail {i : ℕ} {xs : List Cell} (lt : Later i xs) (f : Layer) (a b : Digest) :
    gapsAt xs (patchLayer f i a b) = gapsAt xs f ∧
      ∀ z ∈ xs, patchLayer f i a b z.key.val = f z.key.val := by
  constructor
  · unfold gapsAt
    rw [List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro j h
    rw [patchLayer,ite_eq_right (later_gap lt h).ne']
  · intro z h
    rw [patchLayer,ite_eq_right (lt z h).ne']

theorem patch_eq (f : Layer) (i : ℕ) (a b : Digest) :
    patchLayer f i a b i = a ∧ patchLayer f i a b (sibling i) = b := by
  have ne : sibling i ≠ i := by unfold sibling; split <;> omega
  simp [patchLayer,sib_half,ne]

theorem patch_join (f : Layer) (i : U32) (a b : Digest) :
    joins (patchLayer f i.val a b) (parent i).val = sideKey i a b := by
  obtain ⟨l,r⟩ := patch_eq f i.val a b
  rw [joins,parent_val,sideKey]
  split
  · rename_i h
    rw [show 2*(i.val/2)+1 = sibling i.val by rw [sibling,ite_eq_left h]; omega,
      show 2*(i.val/2) = i.val by omega,l,r]
  · rename_i h
    rw [show 2*(i.val/2)+1 = i.val by omega,
      show 2*(i.val/2) = sibling i.val by rw [sibling,ite_eq_right h]; omega,l,r]

theorem slot_chunk {nodes : Slots} {k : ℕ} {a c : Digest}
    (l : bytes ((nodes.1.val.drop k).take 32) = octets a)
    (r : bytes ((nodes.2.val.drop k).take 32) = octets c) (b : Bool) :
    (slotBytes nodes b).drop k = octets (if b then c else a) ++ (slotBytes nodes b).drop (k+32) := by
  have splitAt (x : List U8) :
      (bytes x).drop k = bytes ((x.drop k).take 32) ++ (bytes x).drop (k+32) := by
    simp only [bytes,List.map_take,List.map_drop]
    rw [← List.drop_drop,List.take_append_drop]
  cases b
  · exact (splitAt nodes.1.val).trans (by rw [l]; rfl)
  · exact (splitAt nodes.2.val).trans (by rw [r]; rfl)

#print axioms patch_tail
#print axioms patch_eq
#print axioms patch_join
#print axioms slot_chunk
end
end V2.Refine
