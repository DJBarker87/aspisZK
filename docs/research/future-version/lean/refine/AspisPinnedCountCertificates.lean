import AspisPinnedMergedCertificates

/-! Index-only certificate equations, separate from the hash runner. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisR1.OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem count_nil (fuel : Nat) : countLevel fuel [] = ([],0) := by
  cases fuel <;> rfl

theorem count_pair (fuel i j : Nat) (rest next : List Nat) (c : Nat)
    (pair : paired i j) (tail : countLevel fuel rest = (next,c)) :
    countLevel (fuel+1) (i::j::rest) = (i/2::next,c) := by
  simp only [countLevel, decide_eq_true_eq, ite_eq_left pair,
    List.drop_succ_cons, List.drop_zero, tail, Nat.add_zero]

theorem count_single (fuel i : Nat) (rest next : List Nat) (c : Nat)
    (unpaired : (match rest with | j::_ => decide (paired i j) | [] => false) = false)
    (tail : countLevel fuel rest = (next,c)) :
    countLevel (fuel+1) (i::rest) = (i/2::next,c+1) := by
  cases rest with
  | nil => simp only [countLevel, Bool.false_eq_true, ite_false, tail]
  | cons j rest =>
    have noPair : ¬ paired i j := by simpa only [decide_eq_false_iff_not] using unpaired
    simp only [countLevel, decide_eq_true_eq, ite_eq_right noPair, tail]

/-- A supplied order is the unchanged model sort when its permutation and
lexicographic order are certified. The Boolean comparator is never evaluated. -/
theorem sorted_all_cert (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat)
    (perm : ps.Perm (List.range 22))
    (ordered : ps.Pairwise (fun a b =>
      AspisR1.OraclePortSelectedDraft.index q kind a < AspisR1.OraclePortSelectedDraft.index q kind b ∨
      AspisR1.OraclePortSelectedDraft.index q kind a = AspisR1.OraclePortSelectedDraft.index q kind b ∧ a ≤ b)) :
    AspisOneTx.sortedAll q kind = ps := by
  let r := fun a b : Nat =>
    AspisR1.OraclePortSelectedDraft.index q kind a < AspisR1.OraclePortSelectedDraft.index q kind b ∨
    AspisR1.OraclePortSelectedDraft.index q kind a = AspisR1.OraclePortSelectedDraft.index q kind b ∧ a ≤ b
  have trans : ∀ a b c, r a b → r b c → r a c := by
    intro a b c hab hbc
    dsimp [r] at *
    omega
  have total : ∀ a b, r a b ∨ r b a := by
    intro a b
    dsimp [r]
    omega
  have sorted : (AspisOneTx.sortedAll q kind).Pairwise r := by
    unfold AspisOneTx.sortedAll
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b => decide (r a b))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact trans a b c hab hbc)
        (by intro a b; simpa only [Bool.or_eq_true, decide_eq_true_eq] using total a b)
        (List.range 22))
  apply List.Perm.eq_of_pairwise (le := r)
    (fun a b _ _ hab hba => by dsimp [r] at *; omega) sorted ordered
  exact (List.mergeSort_perm _ _).trans perm.symm

#print axioms count_nil
#print axioms count_pair
#print axioms count_single
#print axioms sorted_all_cert
end AspisRefine.PinnedCertificates
