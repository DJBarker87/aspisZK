import Mathlib.Data.List.Sort
import P6.Payment

noncomputable section
namespace V2.Sound.IOP.Payment
open V2.ZK.Concrete
open scoped Classical V2.Sound.Concrete

def occupied (e : Endpoint) := e.r < 1024 ∧ e.slot < 2 ∧ inactive (row e.r) = false
def address (e : Endpoint) := 2*e.r+e.slot

set_option maxRecDepth 2048 in
theorem used (i : Link) : occupied (edge i).src ∧ occupied (edge i).dst := by
  have h : ∀ a ∈ edges, occupied a.src ∧ occupied a.dst := by
    unfold occupied
    decide
  exact h _ (List.getElem_mem _)

def sorted (l : List ℕ) := List.insertionSort (· ≤ ·) l

theorem distinctSlots (l : List ℕ) (h : (sorted l).IsChain (· < ·)) : l.Nodup := by
  have d := h.sortedLT.pairwise.imp (fun lt => ne_of_lt lt)
  exact (List.perm_insertionSort (· ≤ ·) l).nodup_iff.mp d

set_option maxRecDepth 2048 in
theorem srcSlots : (edges.map (address ∘ Edge.src)).Nodup := by
  apply distinctSlots
  decide

set_option maxRecDepth 2048 in
theorem dstSlots : (edges.map (address ∘ Edge.dst)).Nodup := by
  apply distinctSlots
  decide

def Side (f : Edge → Endpoint) := f = Edge.src ∨ f = Edge.dst

theorem usedSide {f} (side : Side f) (i : Link) : occupied (f (edge i)) := by
  rcases side with rfl|rfl
  · exact (used i).1
  · exact (used i).2

theorem unique {f} (side : Side f) {i j : Link}
    (h : (f (edge i)).r = (f (edge j)).r) (e : (f (edge i)).slot = (f (edge j)).slot) :
    i = j := by
  have d : (edges.map (address ∘ f)).Nodup := by
    rcases side with rfl|rfl
    · exact srcSlots
    · exact dstSlots
  have eq : address (f (edge i)) = address (f (edge j)) := by rw [address,address,h,e]
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff d
    (hi := by rw [List.length_map,length_edges]; exact i.isLt)
    (hj := by rw [List.length_map,length_edges]; exact j.isLt)).mp
    (by rw [List.getElem_map,List.getElem_map]; exact eq)

#print axioms used
#print axioms distinctSlots
#print axioms srcSlots
#print axioms dstSlots
#print axioms usedSide
#print axioms unique
end V2.Sound.IOP.Payment
