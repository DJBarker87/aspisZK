import Layer
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

theorem hop_layer {nodes : Slots} {x : Cell} {xs ys : List Cell} {k l : ℕ} {a c : Bytes}
    (h : Hop nodes x k xs ys l a c) (ord : Sorted (x::xs))
    (b : Bool) (f : Layer) (fit : FitsLayer ys b f) :
    ∃ g, FitsLayer (x::xs) b g ∧ joins g (parent x.key).val = (if b then c else a) ∧
      (∀ j, x.key.val/2 < j → joins g j = joins f j) ∧
      ∀ tail, (slotBytes nodes b).drop l = gapsAt ys f ++ tail →
        (slotBytes nodes b).drop k = gapsAt (x::xs) g ++ tail := by
  have lt : Later x.key.val ys := (hop_order h ord).2.1
  have later (s : Digest) (j) (hj : x.key.val/2 < j) :
      joins (patchLayer f x.key.val (lane x b) s) j = joins f j := by
    have hl : 2*j/2 ≠ x.key.val/2 := by omega
    have hr : (2*j+1)/2 ≠ x.key.val/2 := by omega
    simp only [joins,patchLayer,hl,hr,↓reduceIte]
  cases h with
  | @both y ys eq =>
    obtain ⟨ev,_,e⟩ := paired_keys _ _ ((List.pairwise_cons.mp ord).1 y (by simp)) eq
    have pair : y.key.val = sibling x.key.val := by rw [sibling,ite_eq_left ev,e]
    obtain ⟨keep,rest⟩ := patch_tail lt f (lane x b) (lane y b)
    obtain ⟨left,right⟩ := patch_eq f x.key.val (lane x b) (lane y b)
    refine ⟨patchLayer f x.key.val (lane x b) (lane y b),?_,?_,later _,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact left
      rcases List.mem_cons.mp hz with rfl|hz
      · rw [pair]; exact right
      exact (rest z hz).trans (fit z hz)
    · rw [patch_join,sideKey,ite_eq_left ev]
      cases b <;> rfl
    · intro t ht
      rw [gapsAt,gaps_two x y ys lt pair,← gapsAt,keep]
      exact ht
  | @single xs u v _ _ l r =>
    let w := if b then v else u
    obtain ⟨keep,rest⟩ := patch_tail lt f (lane x b) w
    obtain ⟨left,right⟩ := patch_eq f x.key.val (lane x b) w
    refine ⟨patchLayer f x.key.val (lane x b) w,?_,?_,later _,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact left
      exact (rest z hz).trans (fit z hz)
    · rw [patch_join]
      cases b <;> rfl
    · intro t ht
      rw [slot_chunk (nodes := nodes) l r b,ht]
      unfold gapsAt at keep ⊢
      rw [gaps_one x xs lt,List.flatMap_cons,right,keep,List.append_assoc]

#print axioms hop_layer
end
end V2.Refine
