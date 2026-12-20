import P6.Slots

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (inactive)
variable (s : Statement) (a : BaseTrace) (z : F × F) {f : Edge → Endpoint}

def readRow (i : Row) := (number (perm.symm i)).val
def cut (h : Row → F) (i : Row) := if inactive (number i) then (0:F) else h i
def pair (s : Statement) (a : BaseTrace) (z : F × F) (f : Edge → Endpoint) (i : Row) :=
  share s a z (readRow i) f 0 + share s a z (readRow i) f 1

attribute [local irreducible] edge inactive term perm
theorem sumSlots (side : Side f) (j : ℕ) :
    (∑ i : Row, cut (fun r => share s a z (readRow r) f j) i) =
      ∑ k : Link, if (f (edge k)).slot = j then term s a z k f else 0 := by
  have dist (b : Bool) (g : Link → F) : (if b then 0 else ∑ k, g k) =
      ∑ k, if b then 0 else g k := by cases b <;> simp
  simp only [cut,share,dist]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  obtain ⟨lt,_,active⟩ := usedSide side k
  let r : Fin 1024 := ⟨_,lt⟩
  let i := perm (number.symm r)
  have b : readRow i = (f (edge k)).r := by
    simp only [i,readRow,Equiv.symm_apply_apply,Equiv.apply_symm_apply,r]
  have c : inactive (number i) = false := by
    unfold i; rw [index,Equiv.apply_symm_apply]
    exact active
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [c,Bool.false_eq_true,if_false,b,true_and]
  · intro l _ ne
    have x : (f (edge k)).r ≠ readRow l := by
      intro h
      have e := number.injective (Fin.ext (b.trans h) :
        number (perm.symm i) = number (perm.symm l))
      exact ne (perm.symm.injective e).symm
    simp [x]

theorem sumPair (side : Side f) :
    (∑ i : Row, cut (pair s a z f) i) = ∑ k : Link, term s a z k f := by
  have add (u v : Row → F) (i : Row) :
      cut (fun r => u r + v r) i = cut u i + cut v i := by
    unfold cut
    split <;> simp
  unfold pair
  simp only [add]
  rw [Finset.sum_add_distrib,sumSlots s a z side,sumSlots s a z side,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have := (usedSide side k).2.1
  rcases (show (f (edge k)).slot = 0 ∨ (f (edge k)).slot = 1 by omega) with h|h <;> simp [h]

attribute [local irreducible] slots share
theorem summed (h : ((links s a).guard z.1).eval z.2 ≠ 0) (u : Row → F)
    (zero : ∀ i, inactive (number i) = false → copyLane s a (readRow i) z (u i) = 0) :
    (∑ i, cut u i) = reciprocal (links s a) z (links s a).src -
      reciprocal (links s a) z (links s a).dst := by
  have eq (i : Row) : cut u i =
      cut (pair s a z Edge.src) i - cut (pair s a z Edge.dst) i := by
    unfold cut
    split
    · simp
    · rename_i act
      exact cleared (slotLaw s a z h (.inl rfl) (readRow i) 0)
        (slotLaw s a z h (.inl rfl) (readRow i) 1)
        (slotLaw s a z h (.inr rfl) (readRow i) 0)
        (slotLaw s a z h (.inr rfl) (readRow i) 1) (zero i (by simpa using act))
  rw [sum_congr rfl (fun i _ => eq i),sum_sub_distrib,
    sumPair s a z (f := Edge.src) (.inl rfl),sumPair s a z (f := Edge.dst) (.inr rfl)]
  simp only [reciprocal,links,sum_filter,term]

#print axioms sumSlots
#print axioms sumPair
#print axioms summed
end V2.Sound.IOP.Payment
