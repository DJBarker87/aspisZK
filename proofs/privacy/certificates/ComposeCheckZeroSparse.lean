import ComposeCheckZeroCore

/-! Symbolic sparsity cores for the adversarial helper test. No concrete
1024-cell recurrence is reduced by these lemmas. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows ComposeArithmetic23P ComposeStop45P
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F : Type} [Field F]

def replace_row (pre : Columns F 10) (r : (Fin 10 → Bool)) (v : Fin 29 → F) : Columns F 10 :=
  fun l s => if s = r then v l else pre l s

theorem helperR_local (pre pre' : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (lambda chi : F) (r : (Fin 10 → Bool)) (same : ∀ l, pre l r = pre' l r) :
    TraceValidityP.helperR pre index variant lambda chi r =
      TraceValidityP.helperR pre' index variant lambda chi r := by
  have he : (fun l : Fin 16 => pre ⟨l.val, by omega⟩ r) =
      (fun l : Fin 16 => pre' ⟨l.val, by omega⟩ r) := by
    funext l
    exact same _
  unfold TraceValidityP.helperR
  rw [he]

theorem helper_replace_off (pre : Columns F 10) (r : (Fin 10 → Bool)) (v : Fin 29 → F)
    (index : Nat) (variant : R0P.Variant) (lambda chi : F)
    (s : (Fin 10 → Bool)) (different : s ≠ r) :
    TraceValidityP.helperR (replace_row pre r v) index variant lambda chi s =
      TraceValidityP.helperR pre index variant lambda chi s := by
  apply helperR_local
  intro l
  simp only [replace_row, if_neg different]

theorem helper_sum_replace (pre : Columns F 10) (r : (Fin 10 → Bool)) (v : Fin 29 → F)
    (index : Nat) (variant : R0P.Variant) (lambda chi : F) :
    (∑ s, TraceValidityP.helperR (replace_row pre r v) index variant lambda chi s) -
      (∑ s, TraceValidityP.helperR pre index variant lambda chi s) =
    TraceValidityP.helperR (replace_row pre r v) index variant lambda chi r -
      TraceValidityP.helperR pre index variant lambda chi r := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single r
  · intro s _ hs
    rw [helper_replace_off pre r v index variant lambda chi s hs, sub_self]
  · intro h
    exact False.elim (h (Finset.mem_univ r))

/-- ADDED local inequality is a single row obligation, not a global sum assumption. -/
theorem helper_one_total_nonzero (pre : Columns F 10) (r : (Fin 10 → Bool)) (v : Fin 29 → F)
    (index : Nat) (variant : R0P.Variant) (lambda chi : F)
    (row_changed_added :
      TraceValidityP.helperR (replace_row pre r v) index variant lambda chi r ≠
        TraceValidityP.helperR pre index variant lambda chi r) :
    (∑ s, TraceValidityP.helperR pre index variant lambda chi s) ≠ 0 ∨
      (∑ s, TraceValidityP.helperR (replace_row pre r v) index variant lambda chi s) ≠ 0 := by
  by_cases h : (∑ s, TraceValidityP.helperR pre index variant lambda chi s) = 0
  · right
    intro hn
    have hd := helper_sum_replace pre r v index variant lambda chi
    rw [h, hn, sub_self] at hd
    exact row_changed_added (sub_eq_zero.mp hd.symm)
  · exact Or.inl h

/-- Pure finite-set core, isolated before instantiating helperClear23. -/
theorem exists_outside_union {X : Type} [Fintype X] (A B : Finset X)
    (small_added : A.card + B.card < Fintype.card X) :
    ∃ x, x ∉ A ∧ x ∉ B := by
  have hc : (A ∪ B).card < Fintype.card X :=
    (Finset.card_union_le A B).trans_lt small_added
  by_contra hn
  have hall : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · right
      by_contra hb
      exact hn ⟨x, ha, hb⟩
  have he : A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hall x
  rw [he, Finset.card_univ] at hc
  exact (Nat.lt_irrefl _) hc

attribute [local irreducible] helperClear23

/-- The pole bound gives a common non-pole challenge for two witnesses.
ADDED cardinality premise is independent of witnesses. -/
theorem helper_common_clear [Fintype F] (pre pre' : Columns F 10)
    (index : Nat) (variant : R0P.Variant) (lambda : F)
    (field_card_added : 8192 < Fintype.card F) :
    ∃ chi, helperClear23 pre index variant lambda chi ∧ helperClear23 pre' index variant lambda chi := by
  let A := Finset.univ.filter (fun chi => ¬ helperClear23 pre index variant lambda chi)
  let B := Finset.univ.filter (fun chi => ¬ helperClear23 pre' index variant lambda chi)
  have ha : A.card ≤ 4096 := clear_bad_card45 pre index variant lambda
  have hb : B.card ≤ 4096 := clear_bad_card45 pre' index variant lambda
  have small : A.card + B.card < Fintype.card F :=
    lt_of_le_of_lt (Nat.add_le_add ha hb) field_card_added
  obtain ⟨chi, hA, hB⟩ := exists_outside_union A B small
  refine ⟨chi, ?_, ?_⟩
  · by_contra hn
    exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ chi, hn⟩)
  · by_contra hn
    exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ chi, hn⟩)

#print axioms helperR_local
#print axioms helper_replace_off
#print axioms helper_sum_replace
#print axioms helper_one_total_nonzero
#print axioms helper_common_clear
end PTOP.ComposeCheckZero
end
