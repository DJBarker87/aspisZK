import ComposeCheckZeroPadding

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

theorem finRange_map_sum {n : Nat} (f : Fin n → F) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  have h : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h,List.sum_ofFn]

theorem inactive_list_sum (rep : _root_.Equiv Q4 F) (p : Semantic.Padding)
    (active_zero : ∀ i, p.active i = true → rep (p.values i) = 0)
    (xs : List (Fin 1024)) :
    ((xs.filterMap (fun i => if p.active i then none else some (p.values i))).map rep).sum =
      (xs.map (fun i => rep (p.values i))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases ha : p.active i with
    | false => simp only [List.filterMap_cons,ha,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih]
    | true => simp only [List.filterMap_cons,ha,ite_true,List.map_cons,List.sum_cons,ih,active_zero i ha,zero_add]

theorem zip_add_sum (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b)
    (xs ys : List Q4) (hlen : xs.length = ys.length) :
    ((xs.zipWith Semantic.add ys).map rep).sum = (xs.map rep).sum + (ys.map rep).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      simp only [List.zipWith_cons_cons,List.map_cons,List.sum_cons,addLaw_added,ih ys hl]
      ring

/-- Padding validation and preservation of the native helper total use only
the canonical additive interpretation, support, and a zero padding total. -/
theorem padding_from_field_facts (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b)
    (p : Semantic.Padding)
    (active_zero : ∀ i, p.active i = true → rep (p.values i) = 0)
    (total_zero : ∑ i, rep (p.values i) = 0)
    (raw : List Q4) (hlen : raw.length = 1024) :
    ∃ hs, Semantic.applyPadding p raw = .ok hs ∧ hs.length = 1024 ∧
      Semantic.sum hs = Semantic.sum raw := by
  have rz := rep_zero_of_add rep addLaw_added
  have iz : Semantic.sum ((List.finRange 1024).filterMap
      (fun i => if p.active i then none else some (p.values i))) = Semantic.zero := by
    apply rep.injective
    rw [rep_sum rep addLaw_added,inactive_list_sum rep p active_zero,rz]
    simpa only [List.map_map,Function.comp_apply,finRange_map_sum] using total_zero
  have az : ∀ i, p.active i = true → p.values i = Semantic.zero := by
    intro i hi
    apply rep.injective
    rw [active_zero i hi,rz]
  have good : ¬ (raw.length ≠ 1024 ∨
      (∃ i, p.active i = true ∧ p.values i ≠ Semantic.zero) ∨
      Semantic.sum ((List.finRange 1024).filterMap
        (fun i => if p.active i then none else some (p.values i))) ≠ Semantic.zero) := by
    simp only [hlen,ne_eq,not_true_eq_false,iz,or_false,false_or]
    rintro ⟨i,hi,hn⟩
    exact hn (az i hi)
  refine ⟨raw.zipWith Semantic.add ((List.finRange 1024).map p.values),?_,?_,?_⟩
  · exact if_neg good
  · simp only [List.length_zipWith,List.length_map,List.length_finRange,hlen,min_self]
  · apply rep.injective
    rw [rep_sum rep addLaw_added,rep_sum rep addLaw_added,zip_add_sum rep addLaw_added]
    · have hz : (((List.finRange 1024).map p.values).map rep).sum = 0 := by
        simpa only [List.map_map,Function.comp_apply,finRange_map_sum] using total_zero
      rw [hz,add_zero]
    · simp only [List.length_map,List.length_finRange,hlen]

#print axioms inactive_list_sum
#print axioms zip_add_sum
#print axioms padding_from_field_facts
end PTOP.ComposeCheckZero
end
