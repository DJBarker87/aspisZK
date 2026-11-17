import AspisHonestSparseLevel

/-! Symbolic frontier shape facts for the frozen node counter. No concrete
query vector, height-18 recurrence or field term is normalized. -/
set_option autoImplicit false
namespace AspisRefine.HonestSparseIndices
open AspisR1.OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem count_shape (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).1.length ≤ is.length ∧
    ((countLevel fuel is).1 = [] ↔ is = []) ∧
    (∀ p ∈ (countLevel fuel is).1, ∃ i ∈ is, p = i/2) := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is
    simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      cases rest with
      | nil =>
        have h := ih [] (by simp)
        have hn := h.2.1.mpr rfl
        simp only [countLevel, Bool.false_eq_true, ite_false, hn]
        refine ⟨by simp, by simp, ?_⟩
        intro p hp
        have he : p = i/2 := List.mem_singleton.mp hp
        exact ⟨i, by simp, he⟩
      | cons j rest =>
        by_cases hp : paired i j
        · have h := ih rest (by simp only [List.length_cons] at enough; omega)
          simp only [countLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero]
          refine ⟨by simp only [List.length_cons]; omega, by simp, ?_⟩
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨i, by simp, rfl⟩
          · obtain ⟨k,hk,he⟩ := h.2.2 p hm
            exact ⟨k, by simp [hk], he⟩
        · have h := ih (j::rest) (by simp only [List.length_cons] at enough ⊢; omega)
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false]
          refine ⟨by simp only [List.length_cons] at h ⊢; omega, by simp, ?_⟩
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨i, by simp, rfl⟩
          · obtain ⟨k,hk,he⟩ := h.2.2 p hm
            exact ⟨k, List.mem_cons_of_mem i hk, he⟩

theorem count_sorted (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel)
    (sorted : is.Pairwise (· < ·)) :
    (countLevel fuel is).1.Pairwise (· < ·) := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is
    simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      have hi := (List.pairwise_cons.mp sorted).1
      have hs := (List.pairwise_cons.mp sorted).2
      cases rest with
      | nil =>
        have hn := (count_shape fuel [] (by simp)).2.1.mpr rfl
        simp only [countLevel, Bool.false_eq_true, ite_false, hn]
        exact List.pairwise_singleton _ _
      | cons j rest =>
        have hij : i < j := hi j (by simp)
        have hj := (List.pairwise_cons.mp hs).1
        have ht := (List.pairwise_cons.mp hs).2
        by_cases hp : paired i j
        · have enough' : rest.length ≤ fuel := by
            simp only [List.length_cons] at enough
            omega
          have ht' := ih rest enough' ht
          simp only [countLevel, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ht'⟩
          intro p hm
          obtain ⟨k,hk,rfl⟩ := (count_shape fuel rest enough').2.2 p hm
          have hjk := hj k hk
          rcases hp with ⟨even,eq⟩
          omega
        · have enough' : (j::rest).length ≤ fuel := by
            simp only [List.length_cons] at enough ⊢
            omega
          have hs' := ih (j::rest) enough' hs
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false]
          apply List.pairwise_cons.mpr
          refine ⟨?_, hs'⟩
          intro p hm
          obtain ⟨k,hk,rfl⟩ := (count_shape fuel (j::rest) enough').2.2 p hm
          have hik := hi k hk
          have hjk : j ≤ k := by
            rcases List.mem_cons.mp hk with rfl | hk
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (hj k hk)
          unfold paired at hp
          omega

theorem count_conservation (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).2 + is.length = 2*(countLevel fuel is).1.length := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is; rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil =>
        have h := ih [] (by simp)
        simp only [List.length_nil] at h
        simp only [countLevel, Bool.false_eq_true, ite_false, List.length_cons,
          List.length_nil]
        omega
      | cons j rest =>
        by_cases hp : paired i j
        · have h := ih rest (by simp only [List.length_cons] at enough; omega)
          simp only [countLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero, List.length_cons]
          omega
        · have h := ih (j::rest) (by simp only [List.length_cons] at enough ⊢; omega)
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false,
            List.length_cons] at h ⊢
          omega

#print axioms count_shape
#print axioms count_sorted
#print axioms count_conservation
end AspisRefine.HonestSparseIndices
