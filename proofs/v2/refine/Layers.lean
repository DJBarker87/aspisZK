import LevelLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

def required (u : Locations) (a : Layers) (n : ℕ) :=
  ((absent (active u n)).sort (· ≤ ·)).flatMap fun i => octets (a n i)

def extendLayer (a : Layers) (n : ℕ) (f : Layer) : Layers :=
  fun j => if j = n then f else a j

theorem required_step (u : Locations) (n m : ℕ) (a : Layers) (f : Layer) (xs : List Cell)
    (p : positions xs = active u n) :
    (List.range' n (m+1)).flatMap (required u (extendLayer a n f)) =
      gapsAt xs f ++ (List.range' (n+1) m).flatMap (required u a) := by
  rw [List.range'_succ,List.flatMap_cons]
  congr 1
  · simp [required,extendLayer,gapsAt,gaps,p]
  · rw [List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro j hj
    obtain ⟨i,_,e⟩ := List.mem_range'.mp hj
    simp [required,extendLayer,show j ≠ n by omega]

theorem tree_layers {H : Bytes → Block} {d : Bool} {nodes : Slots} {m k l : ℕ} {xs : List Cell}
    {ks : List Bytes} {z : Cell} (h : Traverse H d nodes m xs k ks (some ([z],l)))
    (ord : Sorted xs) (b : Bool) (hb : b → d) (u : Locations) (n : ℕ)
    (p : positions xs = active u n) :
    ∃ a : Layers, FitsLayer xs b (a n) ∧ a (n+m) 0 = lane z b ∧
      (∀ j, n ≤ j → j < n+m → ∀ i ∈ active u (j+1),
        joins (a j) i ∈ ks ∧ a (j+1) i = value (H (joins (a j) i))) ∧
      (slotBytes nodes b).drop k = (List.range' n m).flatMap (required u a) ++
        (slotBytes nodes b).drop l := by
  induction m generalizing xs k ks n with
  | zero =>
    cases h
    exact ⟨fun _ _ => lane z b,by simp [FitsLayer],rfl,by intro j hj hj'; omega,by simp⟩
  | succ m ih =>
    cases h with
    | @next _ _ _ keys ys mid tail _ step tr =>
      obtain ⟨f,fit,parents,bytesEq⟩ := sweep_layer step ord b hb ys mid rfl
      have next := active_next step ord u n p
      obtain ⟨a,good,top,rest,used⟩ :=
        ih tr (sweep_order step ord ys mid rfl).1 (n+1) next
      refine ⟨extendLayer a n f,by simpa [extendLayer] using fit,?_,?_,?_⟩
      · rw [extendLayer,ite_eq_right (by omega),show n+(m+1) = n+1+m by omega,top]
      · intro j lo hi i mem
        have gt : j+1 ≠ n := by omega
        rw [extendLayer,extendLayer,ite_eq_right gt]
        by_cases e : j = n
        · subst j
          rw [ite_eq_left rfl,← next,member_key] at *
          obtain ⟨y,hy,rfl⟩ := mem
          exact ⟨List.mem_append_left _ (parents y hy).1,(good y hy).trans (parents y hy).2⟩
        rw [ite_eq_right e]
        obtain ⟨hit,r⟩ := rest j (by omega) (by omega) i mem
        exact ⟨List.mem_append_right _ hit,r⟩
      · rw [bytesEq,used,required_step u n m a f xs p,List.append_assoc]

#print axioms required_step
#print axioms tree_layers
end
end V2.Refine
